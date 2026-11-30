import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_95312__k8_aux
def packedWords (xs : List Nat) : Nat := xs.foldl (fun a b => a * 2^64 + b) 0

namespace Donor.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f0 (x : Fin 6 → Bool) : Bool := (70366596661247 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 5 → Bool) : Bool := (4161407 : ℕ).testBit (tableIndex x)
def f2 (x : Fin 4 → Bool) : Bool := (887 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩], 12⟩

def okOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem okOpSound (g : Gate) (ok : okOp g = true) : g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [okOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => okOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using okOpSound g passed.1, passed.2⟩

theorem upperHalf : HasCircuitSize 6 f0 7 :=
  ⟨witness, witnessFit, by decide, by decide +kernel⟩

abbrev WVal := Bool ⊕ ℕ

def evalWVal (w : List Bool) : WVal → Bool
  | .inl b => b
  | .inr idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .inr idx :: rest => idx :: extractWires rest
  | .inl _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .inl c :: rest => (c == b) || hasConst b rest
  | .inr _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.inl false))
  match g.op with
  | .not =>
    match vs.headD (.inl false) with
    | .inl b => (gs', m ++ [.inl (!b)])
    | .inr idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.inr (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.inl false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl true])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.inr (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.inl true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl false])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.inr (n + gs'.length)])
  | _ => (gs', m ++ [.inl false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .inl c else if k < i then .inr k else .inr (k - 1)

def insertBit {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val = i.val then c
    else if h2 : k.val < i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val - 1, by omega⟩

theorem extractWires_length_le (vs : List WVal) : (extractWires vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [extractWires]
  | cons v rest ih =>
    cases v <;> simp only [extractWires, List.length_cons] <;> omega

theorem extractWires_mem {vs : List WVal} {a : ℕ} (h : a ∈ extractWires vs) :
    .inr a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | inl _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | inr idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .inl b ∈ vs) :
    (extractWires vs).length < vs.length := by
  induction vs with
  | nil => simp at hmem
  | cons v r ih =>
    rcases List.mem_cons.1 hmem with rfl | hr
    · simp only [extractWires, List.length_cons]
      have := extractWires_length_le r; omega
    · cases v <;> simp only [extractWires, List.length_cons] <;> have := ih hr <;> omega

theorem hasConst_false_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = true → (vs.map (evalWVal w)).all id = false := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, id_eq, ih h, Bool.and_false]

theorem extractWires_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = false →
    (vs.map (evalWVal w)).all id = ((extractWires vs).map fun idx => w.getD idx false).all id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, id_eq, ih h, Bool.or_true]

theorem extractWires_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = false →
    (vs.map (evalWVal w)).any id = ((extractWires vs).map fun idx => w.getD idx false).any id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, evalWVal, id_eq, extractWires, ih h]

theorem list_getD_append_right {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_of_lt_append {α : Type} (l : List α) (a d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ [a]).getD k d = l.getD k d := by
  rw [list_getD_append_right]
  simp [hk]

theorem evalWVal_append (w : List Bool) (b : Bool) (v : WVal)
    (h : match v with | .inl _ => True | .inr idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | inl c => rfl
  | inr idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .inl _ => True | .inr idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.inl false)))

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ih]
    omega

theorem wires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem validMap_mono {b1 b2 : ℕ} {m : List WVal} (hle : b1 ≤ b2) (h : ValidMap b1 m) : ValidMap b2 m := by
  intro v hv
  have := h v hv
  cases v with
  | inl _ => trivial
  | inr idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.inl false) ∈ m ∨ m.getD k (.inl false) = .inl false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.inl false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.inl false)).map (evalWVal w') := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact heq u

theorem stepGate_len_le (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    (stepGate n acc g).1.length ≤ acc.1.length + 1 := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · cases List.headD _ _ <;> simp
  · simp
  · simp

theorem foldl_stepGate_len_le (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := stepGate_len_le n acc g
    have h2 := ih (stepGate n acc g)
    omega

theorem stepGate_simInv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (w : List Bool) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (hinv : SimInv n x w gs' m) :
    let res := stepGate n (gs', m) g
    SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) res.1 res.2 := by
  rcases hinv with ⟨hfan, hwlen, hvm, heq⟩
  set w' := Circuit.wires ⟨gs', 0⟩ x
  have hw'len : w'.length = n + gs'.length := by rw [wires_length, hx]
  set vs := g.inputs.map (fun u => m.getD u (.inl false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .inl _ => True | .inr idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .inl _ => True | .inr idx => idx < n + gs'.length) →
      (evalWVal w' vnew = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) gs' (m ++ [vnew]) := by
    intro vnew hvnew heval
    refine ⟨hfan, by simp [hwlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact hvm v hm
      · rw [List.mem_singleton.1 hs]; exact hvnew
    · intro k
      rw [list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · exact heq k
      · exact heval.symm
      · rfl
  have hemit : ∀ (gnew : Gate),
      ValidGateOp gnew →
      (gnew.op.eval (gnew.inputs.map fun u => w'.getD u false) = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)])
        (gs' ++ [gnew]) (m ++ [.inr (n + gs'.length)]) := by
    intro gnew hgnew heval
    refine ⟨?_, by simp [hwlen], ?_, ?_⟩
    · intro g0 hg0
      rcases List.mem_append.1 hg0 with h0 | h0
      · exact hfan g0 h0
      · rw [List.mem_singleton.1 h0]; exact hgnew
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact validMap_mono (by simp) hvm v hm
      · rw [List.mem_singleton.1 hs]; simp
    · intro k
      rw [wires_append_singleton, list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · rw [heq k]
        have hvk : match m.getD k (.inl false) with | .inl _ => True | .inr idx => idx < w'.length := by
          rw [hw'len]
          rcases getD_mem_or_const m k with hm | hc
          · exact hvm _ hm
          · rw [hc]; trivial
        exact (evalWVal_append w' _ _ hvk).symm
      · simp only [evalWVal]
        rw [list_getD_append_right, hw'len]
        have hnot : ¬ (n + gs'.length < n + gs'.length) := by omega
        simp only [hnot, ite_false, ite_true]
        exact heval.symm
      · rfl
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs with hcf
    · simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.inl false) with
    | inl b =>
      simpa [hop] using hsame (.inl (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | inr idx =>
      simpa [hop] using hemit ⟨.not, [idx]⟩ ⟨by simp, by simp⟩ (by
        rw [hop, GateOp.eval, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)

theorem stepGate_map_append (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    ∃ v, (stepGate n acc g).2 = acc.2 ++ [v] := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · cases List.headD _ _ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepGate_drops_of_const_in (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.inl false) = .inl b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]

theorem foldl_stepGate_inv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (w : List Bool) (gs' : List Gate) (m : List WVal)
    (hinv : SimInv n x w gs' m) :
    let res := gs.foldl (stepGate n) (gs', m)
    let wf := gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w
    SimInv n x wf res.1 res.2 := by
  induction gs generalizing w gs' m with
  | nil => exact hinv
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    have h1 := stepGate_simInv n x hx w gs' m g hg hinv
    exact ih hrest _ (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 h1

theorem foldl_stepGate_drops (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (u : ℕ) (b : Bool) (gs' : List Gate) (m : List WVal)
    (hu : u < m.length) (hm : m.getD u (.inl false) = .inl b)
    (hused : ∃ g ∈ gs, u ∈ usedInputs g) :
    (gs.foldl (stepGate n) (gs', m)).1.length + 1 ≤ gs'.length + gs.length := by
  induction gs generalizing gs' m with
  | nil => rcases hused with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    obtain ⟨vnew, hvnew⟩ := stepGate_map_append n (gs', m) g
    have hstep_le : (stepGate n (gs', m) g).1.length ≤ gs'.length + 1 := stepGate_len_le n (gs', m) g
    rcases hused with ⟨g0, hg0, hu0⟩
    rcases List.mem_cons.1 hg0 with rfl | hmem
    · have hdrop := stepGate_drops_of_const_in n gs' m g0 hg u hu0 b hm
      have h2 := foldl_stepGate_len_le n rest (stepGate n (gs', m) g0)
      simp only [List.foldl_cons, List.length_cons]
      omega
    · have hu' : u < (stepGate n (gs', m) g).2.length := by rw [hvnew]; simp; omega
      have hm' : (stepGate n (gs', m) g).2.getD u (.inl false) = .inl b := by
        rw [hvnew, getD_of_lt_append _ _ _ u hu, hm]
      have h2 := ih hrest (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 hu' hm' ⟨g0, hmem, hu0⟩
      simp only [Prod.mk.eta] at h2
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem wires_eq_of_unused (i : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hi : i < w1.length)
    (heq : ∀ k, k ≠ i → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · simp; omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem initMap_simInv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    SimInv n (List.ofFn x) (List.ofFn (insertBit i c x)) [] (initMap n i.val c) := by
  refine ⟨by simp, by simp [initMap], ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
    have hkl : k < n + 1 := List.mem_range.1 hk
    dsimp
    split_ifs with h1 h2
    · trivial
    · simp; omega
    · simp at h1; simp; omega
  · intro k
    have hlen_x : (List.ofFn (insertBit i c x)).length = n + 1 := List.length_ofFn
    have hlen_m : (initMap n i.val c).length = n + 1 := by simp [initMap]
    by_cases hk : k < n + 1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_ofFn, initMap, List.getElem_map, List.getElem_range, insertBit]
      by_cases h1 : k = i.val
      · simp [h1, evalWVal]
      · by_cases h2 : k < i.val
        · simp only [h1, h2, dite_false, dite_true, beq_iff_eq, ite_false, ite_true, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · simp only [h1, h2, dite_false, beq_iff_eq, ite_false, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.inl false) = .inl c →
            (l.foldl (stepGate n) a).2.getD i.val (.inl false) = .inl c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.inl false) = .inl c :=
          hpres C.gates ([], initMap n i.val c) (by simp [initMap]; omega) hmi
        rw [← heq_out] at hfin
        rw [hfin] at hout
        cases hout
      rcases hdep with ⟨x0, hne⟩
      have h01 := wires_eq_of_unused i.val C.gates hno
        (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
        (by simp) (by simp; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
        h01 C.output hout_ne
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hdrop : res.1.length + 1 ≤ C.gates.length := by
      have h := foldl_stepGate_drops n C.gates hgs i.val c [] (initMap n i.val c)
        (by simp [initMap]; omega) hmi hused
      simpa [hres_def] using h
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega

noncomputable section

abbrev Cont2 := Trie → Nat → Bool → Nat → Nat → Bool

def findBit (R : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun lo => lo)
    (fun i ih lo =>
      ih (Bool.rec lo (Nat.add lo (Nat.shiftLeft 1 i))
        (Nat.ble (Nat.shiftLeft 1 (Nat.add lo (Nat.shiftLeft 1 i))) R)))
    12 0

def stepRead2 (k : Cont2) (db : Trie) (id C F x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F) (k db id true C C) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F)
    (Nat.beq id (nat_lit 0))

def stepR2 (k : Cont2) (db : Trie) (id C F R : Nat) : Bool :=
  Bool.rec
    (Bool.rec false (k db id true C (setBit F (neg (findBit R))))
      (Nat.beq R (Nat.shiftLeft (nat_lit 1) (findBit R))))
    (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0) true (Nat.beq C (nat_lit 0)))
    (Nat.beq R (nat_lit 0))

def stepHint2 (k : Cont2) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (fun D => stepR2 k db id C F (Nat.xor D (Nat.land D F))) (db.get x)

def tokenStep2 (k : Cont2) (x : Nat) : Cont2 := fun db id mode C F =>
  Bool.rec (stepRead2 k db id C F x) (stepHint2 k db id C F x) mode

def stop2 : Cont2 := fun _ _ _ _ _ => false

def runWord2 (W M fuel w : Nat) (k : Cont2) : Cont2 :=
  Nat.rec (motive := fun _ => Nat → Cont2) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep2 (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

def runW2 (e : Cont2) (W : Nat) (words : List Nat) : Cont2 :=
  List.rec (motive := fun _ => Cont2) e
    (fun w _ k => runWord2 W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

def checkW2 (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW2 stop2 W words (loadF F fk .nil) 0 false 0 0

end

section Soundness

variable (a : Nat → Bool)

def HintInv2 (C F : Nat) : Prop :=
  (∀ x, bit C x = true → litVal a x = false) → BitsFalse a F

def Good2 (Q : Prop) (k : Cont2) : Prop :=
  ∀ db id mode C F, db.All (MaskSat a) → (mode = true → HintInv2 a C F) →
    k db id mode C F = true → Q

theorem stop2_good (Q : Prop) : Good2 a Q stop2 := by
  intro _ _ _ _ _ _ _ h
  exact absurd h (by simp [stop2])

theorem tokenStep2_good {Q : Prop} {k : Cont2} (hk : Good2 a Q k) (x : Nat) :
    Good2 a Q (tokenStep2 k x) := by
  intro db id mode C F hdb hinv h
  change Bool.rec (stepRead2 k db id C F x) (stepHint2 k db id C F x) mode = true at h
  cases mode with
  | false =>
    change Bool.rec
      (Bool.rec (k db id false (setBit C x) F) (k db id true C C) (Nat.beq x 0))
      (k db (Nat.succ x) false C F) (Nat.beq id 0) = true at h
    cases hi : Nat.beq id 0
    · rw [hi] at h
      cases hx : Nat.beq x 0
      · rw [hx] at h
        exact hk db id false _ F hdb (by simp) h
      · rw [hx] at h
        exact hk db id true C C hdb (fun _ hC => hC) h
    · rw [hi] at h
      exact hk db _ false C F hdb (by simp) h
  | true =>
    have hinv := hinv rfl
    change Option.rec false (fun D => stepR2 k db id C F (Nat.xor D (Nat.land D F)))
      (db.get x) = true at h
    cases hg : db.get x with
    | none => rw [hg] at h; exact absurd h (by simp)
    | some D =>
      rw [hg] at h
      have hD : MaskSat a D := Trie.All.get hdb hg
      change Bool.rec
        (Bool.rec false (k db id true C (setBit F (neg (findBit (Nat.xor D (Nat.land D F))))))
          (Nat.beq (Nat.xor D (Nat.land D F))
            (Nat.shiftLeft 1 (findBit (Nat.xor D (Nat.land D F))))))
        (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0) true (Nat.beq C 0))
        (Nat.beq (Nat.xor D (Nat.land D F)) 0) = true at h
      cases hU : Nat.beq (Nat.xor D (Nat.land D F)) 0
      · rw [hU] at h
        cases hu : Nat.beq (Nat.xor D (Nat.land D F))
            (Nat.shiftLeft 1 (findBit (Nat.xor D (Nat.land D F))))
        · rw [hu] at h; exact absurd h (by simp)
        · rw [hu] at h
          refine hk db id true C _ hdb (fun _ hC => ?_) h
          have hF := hinv hC
          obtain ⟨w, hw, hwv⟩ := witness_U a hF hD
          rw [Nat.eq_of_beq_eq_true hu, bit_pow, decide_eq_true_eq] at hw
          intro l hl
          rw [bit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hl
          rcases hl with hl | hl
          · exact hF l hl
          · rw [← hl, hw, litVal_neg, hwv]; rfl
      · rw [hU] at h
        have hCsat : MaskSat a C := by
          apply Classical.byContradiction
          intro hn
          have hC : ∀ y, bit C y = true → litVal a y = false := by
            intro y hy
            cases hv : litVal a y
            · rfl
            · exact absurd ⟨y, hy, hv⟩ hn
          obtain ⟨w, hw, _⟩ := witness_U a (hinv hC) hD
          rw [Nat.eq_of_beq_eq_true hU, bit_zero] at hw
          exact absurd hw (by simp)
        cases hC0 : Nat.beq C 0
        · rw [hC0] at h
          exact hk _ _ false 0 0
            (Trie.All.set 64 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
        · obtain ⟨w, hw, _⟩ := hCsat
          rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
          exact absurd hw (by simp)

theorem runWord2_good {Q : Prop} (W M : Nat) {k : Cont2} (hk : Good2 a Q k) :
    ∀ fuel w, Good2 a Q (runWord2 W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good2 a Q (Bool.rec (tokenStep2 (runWord2 W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep2_good a (runWord2_good W M hk fuel _) _
    · exact hk

theorem runW2_good {Q : Prop} {e : Cont2} (he : Good2 a Q e) (W : Nat) :
    ∀ words : List Nat, Good2 a Q (runW2 e W words)
  | [] => he
  | w :: ws => by
    have h := runWord2_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW2_good he W ws) fuelW w
    exact h

end Soundness

theorem checkW2_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (h : checkW2 F fk W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runW2_good a (stop2_good a False) W words _ _ false 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

def F : List (List Nat) := LinkN.enc2 4 4 (LinkN.rowFun 4 f2) (List.range (2 ^ 4))

def c_Kw : List Nat := [
(packedWords [1,0,0,2206765917650550784,6558942,9567105759976665088,8374750027344,0,446465374320207748,4323455642288521216,540432469606793216,1062851865709351664,85005571010330624,859663474098176,4212765607684223104,0,3238002695,7493989779944505462,4612530445338464257,3203677847748411392,92413173897034888,2437191372644646919,5792214111987171375,4611687289738916372,9515645554723467008,47287900727360608,8330770016819478528,52687071267637618,0,0,477102080,8186513951086432833,4375528512967147520,0,19997376249867,9223372037046665667,4982169436167,288309936126017280,1961528745132032,18368,0,3201777860083712,0,1288029493429129216,13046377552075835072,501513833129731352,3188548536178313988,6678604720159326208,343379066491989,1441182284380325009,1459166279268040704,7208960,69376,1977414487950491649,13145263246992736272,16141196833257947570,7617416557232134,13835105334282158080,1851130904576,28207936,470590977125376,7674141066483731120,113927563818,5819389592147637909,11826382252741716186,2775343449044691209,4763109080589933014,8186208765687627776,1640,8463908864,439160406016,1319413953331201,17293894312343371776,0,18295873486192640,185773484800999424,4558490552123398,6743592643067904064,11047567382146420844,2965832217710428288,10389809841124188164]),
(packedWords [1,0,83712,0,3087007744,0,0,53,9223372036854775808,20864,0,2399141888,153813516288,2576058986855923712,0,0,0,0,2452426326016,40110222403436544,17293822569103285248,5326144,0,1459167194356121600,22743687072222592,636164839872397312,10133970808804999176,13415379014402320896,0,0,0,9964460466161844232,11529215046212911104,2201,4755801206539223040,602532372021248,8962048,150083337191424,2396935350779904,21541945344,320,0,149258703470592,2440950998035059254,2127669348991172608,606324587959943168,9655717610066903044,18020455861578629131,6998594719456499776,36215198745440,14423903706560856064,0,0,2295780278796288,33376,9223942683389591552,9112752371007488,0,0,33882112,528384,0,85148435328,11535970447653658624,22236523180805760,561297997950157,3680449013691195303,16571133092496932864,2056192,20870856704,501,3388997632,137438953472000,1,17509995351216501312,0,3523762968330247,14551496808284079996,1387108686061843657,17221764988294397960,12682680239290559488]),
(packedWords [1,11770052073016535232,0,1658063534686208,43703861248,156742,527765581922593,12393906193045651550,444874892,16698832846854,10408966628992862208,1530132441248,178496594937693,9223372036854775808,42377536,0,2738199648068714498,6671519897995968512,2757369004992,45150345483017550,17712657334448161006,11511200658262851584,104528921185317120,2868792962635005953,8115205053544923175,13396653082473922560,10863844900864,177329235327807133,4611686018427658242,8364877866746062158,13835058308268275313,11245105244360677056,171346405419065,13835511261752124836,4637061441126439702,8767382574583513706,0,173670060630474752,2646127673344,41287063974,5764607523034234880,3934190052928,168011764334592,2681021665378305,7349874591868672320,0,9945088,162765209600,2660818139220337,7133701809778065408,379030863872,6345063196224114208,169825678713576023,2708189498189021778,6341109478457999360,246358876966912,6214973405634347008,39486488576,0,0,653110528704512,4027635595055464457,4097712711108132864,2648116580893853016,41306452832288777,2965620354624071240,6142909897447161856,163818436445601792,0,0,654785562619674624,9956847042560,95138542128201872,4611686019841773638,4611689248257233933,13059553330754372608,5861925984408768,40532485555093510,387683401907306496,1369109061408129024,631474354462720]),
(packedWords [1,0,0,0,0,0,0,0,0,0,0,0,0,3170763800576,0,0,11794,9799832789158199296,3087007744,51721026970583040,131941395333120,4,66846720,1143914305407292404,18158520225908145881,3639039441806295040,13235476166258720768,196148985856,3054477312,0,7754252770005,13055150577682492715,5102578377999437491,4614838093625690918,14411567667133546496,163065,7230817543400096288,9520624012935742640,15626093828995029760,5,15120964516431782591,12653068721982707866,17202061726695030784,1767132366784373104,8150400286759069528,3893785207749214904,706908386855060906,15759692686564701100,12329378036115501208,8025414535977501184,6943424725550545581,0,192529067411505152,3002392593301504,46729244180480,746568395954176,11630771437568,181462368256,2831155200,44171264,673,10,9223372036854775808,3021915349965602816,47147058599034880,735573278982144,11207180288,175020544,2858940987994,10736607831210856897,6917529027641082516,0,172921508,4611686018515468288,7934022373559238697,400556032,429496735697,12866502660430495744,1557996,11240984713805955072,174683810383790080]),
(packedWords [288230376151711744,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])]

noncomputable def c_K : List Nat := unpack 10 c_Kw

def c_Sw : List Nat := [
(packedWords [1,1479024586695968830,10128770447680217984,242257687015347658,12201951596703122656,3388149810994897288,6887428824636923904,6336812508434270983,14130427013644426380,5875323121332466724,9115989788745377841,405499890774928744,3476780484692883548,5260353981740301713,17403043195927288901,2305872639830261762,15794126578517135742,4383340466043717644,3017425737071198261,16558698990472013956,16243382154202065249,3031911113593978905,8148278365116926493,53111814242864,13916858549677076737,9600550253988675590,13598515110633428408,18023129886022202116,6918955656888195441,1477181416738028603,9142079756611724,6539323300605069060,16600479332922787273,1191344173170260511,1747530029193348178,474229452046336,13922978651076238954,6969921034871248112,458317265827984622,6917529079508485387,9822501031772301068,6940416463392231936,121402174940981552,7545102411180436297,8155300471630041416,6207407244488904364,740842342240835476,10376324073847345282,8124635497969980632,8506069462869774476,10598395544300849481,10967114327987385641,368484457860161994,5188516766886178021,10860573266525012340,11782670592452544582,2966333169470879744,4339969383507247625,14240579205082930240,12396767106170830866,7568515920680289392,11961568888126512316,2125701914713837401,10026529737503188544,1326601207930751364,7973060222641301748,13837913651812241981,2964811816386030080,4340854630133081600,545683864015339535,1535914890676411930,11553080152111715646,12182905497118734673,11871489644596732489,9223896683304358656,268337369703645191,7829108804967993041,5524197759434723992,6028402353761496743,1324058796352949668,13835316529276209536,132057142197256194,13065622916731765602,11607353910070775092,12309960661592591444,12191270603548305045,6526655163523017445,6096257102086851169,5452000054975781602]),
(packedWords [1,8014933781517926,9230367158833783937,2320479813817532620,5513687424807862696,1154541222824673281,14382424696474049688,18920837613683968,304582381799473924,16154136438474410179,12685821084218436112,3466892269750335622,264125087022918702,13912346026352419888,17386779467160113827,17294007570429233272,3099191776431457594,5477556403204414613,1865067171585500420,16237852196371222721,12918619807602909360,6341931846561336200,14696897743517949,81096127493044748,9232384871148829587,10450179625349818436,17086598712402824808,3610480437270529322,162192254986089474,23081121025227275,16215573297802392192,8647281270640940163,12142619394470013180,15211612805070659888,20728225453947935,1513240291243465347,2310911517182009248,1153642789638882928,3044398421439430668,13297512993329206286,12209912017882447912,4966814684763729164,17294470326075566560,4044536652149484816,5916273306730176639,2027354306145325269,9345315713619624857,16373471413291722833,2082352152751360016,8798767756186579052,3928801655191472181,12240783796941402933,7228277443813983937,17947970474533062402,16304367659838342248,2274652067079118960,3307427750810310688,141863472076957451,9223615975721012741,15729271749895733280,360822714195743388,5477330011151397172,9525529538100988258,5092697618180908311,1245245477640182995,10985063614752769706,6310053330769920503,4521615165443092480,10403493559830125347,315984528236480546,14504838226861967593,5211509194751685984,14198611489321343055,1481684445097361487,12410156784061283009,4202750018829747144,10183371142388745096,15204381358739923059,1026824740251537488,14938448891634275848,155449778619952913,17071738970620383082,11675766035927007560,7660306316692313334,3035763110857146388,9699885533543662927,6530791924424245249,5217788092425773140,17665968267356061696]),
(packedWords [1,369380149914835062,117905073379820042,44510172824818402,17303438216879707304,29393382299218250,3927150437132372132,991014100018429441,16677087381326282690,12119217661082112176,1607301358292943044,3102944962388538184,2901219768156930744,461889715015843885,10499115348989905251,9241104988419262993,4397690786628513838,722819038889169985,9377948134288777472,3031061680398403476,15581050679317594437,4615768653766082561,11652079401014319942,16412274196918549650,4889392970025175563,15032512529769431243,9846009819603226274,936763487037809166,2956349680776430596,9255990681681277445,74672233306563663,4778656892350829760,17453301267528139804,5916234644063263179,1957144768261847719,14060405166244644097,6144036424212748202,6341193491051777371,1304706908380227012,5910659823422200046,2113217931968517891,4736665857864677252,16717476634707432404,9427962779419264036,7385926514053021775,1846776336078617766,13967940992283445802,32661082709563844,16717419199623338715,5091764950068916716,41456059516869646,252204469649072681,247959789230392148,12105793914696020225,5204050185986867529,5765787035499496283,7548755176601945242,4659126838902739204,3513466069478277162,1153816655524184088,3317218094363803692,72103340594681966,1878696311792458810,12056424892750915968,7504438316676459493,8818753442908651521,11638258635306043705,20728038449925188,6129472812297774746,3459504485999716615,3170959513679593680,15565214437141492532,4433478961166907411,11368117304176475929,9238029131156598535,1200305396898104677,3170562828963221784,11497725052817285199,3008936774899597985,14322414665413024,9415358312340260289,2308379052853840256,17742923955731223850,9640763988922759,9962540955288001568,4621823070620508416,512955727527906384,12105887454663213092,254191386453268592]),
(packedWords [1,8197045812520476765,9579167578131561497,224726477005062145,13888133336983339521,1949186622855037152,16018047089816793120,1270824814365604878,1016889425655774542,2354843439012514241,16146396148740607544,4050867937064810505,63926269840983588,121719320019508367,17296706875070747234,1156907586112865009,12118101036261539840,5825591099590985942,9939560934557678392,5029573656259476424,5786587877511211267,15175456988239667236,255740529622223457,4316112341478581289,962182879577197699,2356509348851962916,580266733949634464,5912280976893760796,2469979260826762287,747920936310838611,14204353311439242125,7538855094697885858,10243305142895109688,11860602378893638542,3373842874534728785,15078757550624933920,17351243485293787847,1495627665405877179,6589274408665704740,4706589810528251935,9565667949894211344,4648858315867443776,220235394259039607,1467549024689184980,7964545607685636102,2431980671355723842,11040854863612222221,15058348304872530508,11278297559380118585,9669410987621605392,4848098624678300839,9772812038579423330,14135808571163413828,9820661937837715718,5062546293353422916,1524873661479428096,7110119836997497856,10612751236273359748,2359396127364698240,1833269070862421673,15294685478831636664,234513138819648569,221998703387558761,364126425949683015,15614297965193431856,9376567475522871733,5767828946968896158,2035688680079862801,9410683914460149256,12694143767715317857,9604770658320957931,5049809191728873962,4523155138711689305,10025155722089240376,14561442892309742919,4628889296603185154,9660024837507003072,7926478188052957370,4127308145656925696,351993375367130624,470293678575087468,12986145056465473890,3117978186239104228,11469789607995102287,1482093697456740125,4921531706291781636,16316333642293032038,17934771719240550900,7926335447905695788]),
(packedWords [1,4026842920886898787,1107982266591873157,373346047715463819,9820569660436922371,4857456230770618688,146272137947302944,11439530334088652800,775421468389334748,4286409254832506064,16431749590418408624,2497672157673400705,2080781964088044144,5291897942225209097,11905314551946415426,13868137072296298761,8298064752074326424,36196336487998472,9585117959900842293,12417630921045062592,4680681911551819938,10270183222344867840,5623078910730479782,739663559039991976,871749111570508841,4619596465614301440,118389713710433152,14700034869890401048,5926737591423844539,2842138601836271367,9392334538561216259,9479913706014058272,8647626208047276160,1122683861101502528,1621297672822860316,844600856351636882,4775577572454396353,13886593277339599049,5260561830771766308,6524616383305870423,779349235396538413,14249738894439744197,6441578230343633522,13690971769189002572,11602346811482071243,2811614393736138947,12274686178208043904,15008840884457508416,118489034485973416,149755288612983100,396361886308144240,1018370010450618891,13938648003484720387,10984849181396860934,9659546377849397772,1236610136375828627,513543731349041319,9320221779868258857,15068481515355136672,1767381954774468705,735637566052679992,847063934172811382,631541943030010115,12275686908558846285,8688288286785089058,10391650290800166964,13886953913393295,11839554123580498,322152557234885918,60419876857664356,11859104909251054107,1515369226222150782,3584944498525957176,13559537161208035,14723397551517096592,12108535492355588608,4490735444406010112,6487963415813144718,5883030090496117372,13855332218775837204,15016127901660217475,17908157378413122802,11249643805534527752,2649577828007285886,9628903001467408909,9980340166608725450,4611730464160264483,6496521973315732436,9048367470355678042]),
(packedWords [1,2954363149586147421,15836914687423808302,2490621498798391712,60264925016883225,1454346296394924336,128352610886494218,12258802614987298637,2424426437884341645,6354029186141881381,2885540793528369261,1841849866955907611,6602572333373736451,9369799549479068052,4669717973727466208,117573622303677387,8866145588542969096,114579953095758086,12200255856274129413,16190779869131183553,16143760758479553024,4490735444406011169,5440355525987122613,6107348971389239296,6061890188791040265,17412637473059445281,2017642094032164211,8580660194250866960,6651256200197467470,716536461470489882,2544572908874236051,5198000341094466272,9661841743580553316,1189513518081787904,2090356823014217216,13871245210971278592,4614613798063441089,6931199668039768651,1454361300674531424,23679108257646756,2099700470399538468,11603887278813405005,5809368367127301219,16018400419646914848,1801844814841391515,432622823794540741,1768522719132427648,3579869398636629536,6646193407323275264,459978733215019404,5962793218874549251,9732329501179277312,9229227498915502082,13852791031722455344,13979385140301439160,2633887972719108881,7044795505694486026,191453600439876736,443820997184260864,1153653449514420608,3459327470387402278,14105828203975568589,972813005727748877,3051355883521445824,15589248325086250629,3026424311172268072,11781856988429064225,288366825460210714,9227896578915775617,1198139788964659213,983080839065698345,11183356381955531312,5476799428503378078,10858561331718536981,9234810850645392641,7538466582226700917,9678869196907176576,8866324353714522850,792902039285842448,14022073243984743721,13842968491957881866,5851443724275796544,10592480675822752492,2305878215922968684,1432659552563128658,14177358019563638603,6389771837085745314,10236403467569414972,3677189327676563824]),
(packedWords [1,694570349593894565,592291524055740958,5979275908436265537,12776714843684176000,5765217048762692924,11136293772688811332,10187296640949324546,12288072848419195905,9799855336731377840,6372110310670730300,14312102458048757,4010293550104207943,15267830908140142724,16225918891642066659,13576830900038140128,165824272072852204,757994713598558411,1238549529934599169,13874829128173103179,12713665600787294528,11189287940833476,21093159933061135,2343363390553274408,14594243383688954150,10385875324533016837,4615641649585553409,12323581582970478592,10358604757397930276,9435283158070281477,9278549928628849362,11530903899888682433,13694393890830770988,11246457576382947743,5350905370309461505,9232384741788920210,15074294543103894881,1534601731168813394,10883266398658871732,342326416958623140,9417046619660562954,9226761836038462404,16718488420883762128,2163064840517938236,288725147886561359,615401599563482277,4908940221879159338,216935990362720,3232066539849204912,7149014472821204226,8760761999346236646,495512513745528151,87035691207756737,7050392413001777461,2882875133817619968,5846187085342711865,273149601392180234,13880832954517769859,37717759006160192,4647011952910746081,9229081203930305800,1027087462698082639,193699486026966099,11583295087584530650,5409949882329174336,433476482335178780,9223460127212874402,18142350575718919,126107741507914266,12708033134773408256,15578093086385963049,11183357891241672704,14199105328754666497,9295750795741890336,5705371562022977,13903175276476442996,15139435809918706020,1374090942373554182,2954363149586147421,13970217744837384750,2328929268567900546,8091285247786074122,9513608443207069744,12070025320661589016,1836644962697263,763594345164218633,4044886273157597025,11823996900171268241,5657366132626200663]),
(packedWords [1,54214753724137485,9948462706735450240,9361297575772308392,6629483645697278320,3244070093811097714,379931115323919371,378306774271266560,11572204354063040512,6917899016056898272,6488140187906049444,2774675179614900281,3377743720527062092,5724075411271057667,8144761059569762784,1446500043462083208,1369140535272607836,811017523452604442,9269127140697197574,37172297440055872,90642801712628129,17154082063016878132,1702436226121934859,398204291854430279,10529700703972376204,1168718784366067657,6993147945784672936,1658241691179954224,2396038152708989976,9430636620876349459,9283050317257259394,6931044364157158194,10523082747218961885,9732437143246205272,54232339495154837,5776535301818946176,12707025177387683778,15646498726942903633,7072878855251562824,55318947246926930,10778288854675284234,11555132812035889281,1812417650006033040,7064882724842274816,5621424808089667814,684758320493379084,14575900366872034224,16288962676160992613,10453161640873919825,6936605229567791960,6397928944047255764,10818348470994213632,3030945102368082753,5774740643806750672,15712285422406428048,17186265405393385493,1136429833079835222,5273717362758524058,15011061661588521792,11529233635324708818,3603100500326618376,738722490834007061,162166970445738000,16162293276816974208,10952812433468424416,29626687545163776,15096702553825511424,11060928689406484992,2751725773662980224,685682668869583392,171279865002524808,42749527738396706,10660990662895624,9226035084279322882,2306507671272334848,9799998679385287024,2449999566733871704,612499883072492181,153124966460557414,14758493925349527977,8346893335773722723,13841398755229745328,10523929778146246666,686184823429077329,343434452272641,4979869044212631552,17884683764453900533,2882465699285500072,2885264586400008]),
(packedWords [1,13215614369842,4616189902059758592,1153066365302079488,4035316044629311504,1008828873708363778,378305808968111104,94576443653156098,2308095121754839936,6918092055239458816,4622663576879726600,397090962638303776,3305765847396633123,4949492342606045335,4628017067990191456,309209215250826208,288511886251978766,18304669646483638,797869739508503810,6917817650249073088,3462423688786673808,721561721524797440,108315123868766320,1414350200353325186,13857580455761039495,8071016511764960546,11578359367875608680,3393963735191494936,11295203894757551274,905624001819705348,175721764120572352,15570351286922019040,577023772872204292,9341648582619678734,1478667647184985091,35268162755469,12856095510804562024,4326005891113074792,3404976513188140236,666629690886467621,10255007104284287784,3026578439177785993,10953881293320718064,1008877681707844208,5370582800783157281,180253936261011971,14404764511414290048,2318796905724772640,2043672570703691824,6053365974191001648,282145748759576,94576432915677696,11529931381922464256,293581441546321928,6918021849385273420,180231954615531528,198162781658156041,9270660811658101775,5765178998231007424,52637272176590849,8719012171868098560,11457334215746540544,4125350141542536448,1024587083479909696,255020327649575248,63332835070804052,15815496070885397,3918700328527365,4612666797346001153,5764856289834304352,6052899540959428776,1224981040240001066,3281076181029888,1670902013357457454,2335410531789200320,3473502643966454544,144207684592607416,1622035046905770005,99272740385673303,5282743293951931265,9294929143053615904,60376796902015024,2146418580062208,972999397614829568,4931487774729573898,9225627689792962882,15062297475361407184,6781650970293395604,5682413792288812]),
0x202402801]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW2_sound F c_K 11 c_Sw (by decide +kernel)

theorem f1_eq : (fun x : Fin 5 → Bool => f0 (insertBit ⟨1, by omega⟩ true x)) = f1 := by
  funext x
  revert x
  decide +kernel
theorem f2_eq : (fun x : Fin 4 → Bool => f1 (insertBit ⟨1, by omega⟩ true x)) = f2 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f2 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f2 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f1 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f1 ⟨1, by omega⟩ true
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f0 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f0 ⟨1, by omega⟩ true
    ⟨(fun k : Fin 5 => (7 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (7 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f1_eq]; exact lower_1)

end Donor.Helpers

theorem Donor : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70366596661247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70366596661247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨Donor.Helpers.upperHalf, Donor.Helpers.lower_0⟩
end PEqualNP.Outside.V_meta_95312__k8_aux
namespace PEqualNP.Outside.V_meta_95312__k8_aux.TransferDual
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def legal (g : Gate) : Prop := (g.op=.and ∨ g.op=.or ∨ g.op=.not) ∧ g.inputs.length ≤ 2
def flipGate (n : ℕ) (g : Gate) : Gate :=
  match g.op with
  | .and => if g.inputs.all (· < n) then ⟨.or,g.inputs⟩ else ⟨.and,[]⟩
  | .or => ⟨.and,g.inputs.filter (· < n)⟩
  | .not => match g.inputs with
    | [] => ⟨.or,[]⟩
    | i::_ => if i<n then ⟨.not,[i]⟩ else ⟨.or,[]⟩
  | _ => ⟨.or,[]⟩
theorem flip_legal (n : ℕ) (g : Gate) (hg : legal g) : legal (flipGate n g) := by
  obtain ⟨op,ws⟩ := g
  obtain ⟨h,sz⟩ := hg
  change op=.and ∨ op=.or ∨ op=.not at h
  change ws.length ≤ 2 at sz
  rcases h with rfl|rfl|rfl
  · by_cases h : ws.all (fun i => decide (i<n)) = true <;> simp only [flipGate,h,if_true,if_false] <;> simp [legal,sz]
  · exact ⟨Or.inl rfl,(List.length_filter_le ..).trans sz⟩
  · cases ws with
    | nil => simp [flipGate,legal]
    | cons a tl => by_cases h : a<n <;> simp [flipGate,h,legal]
def scalar (w : List Bool) (g : Gate) := g.op.eval (g.inputs.map fun i => w.getD i false)
def next (w : List Bool) (g : Gate) := w ++ [scalar w g]
lemma flip_wire (w : List Bool) (i : ℕ) :
    (w.map Bool.not).getD i false = if i<w.length then !(w.getD i false) else false := by
  by_cases h : i<w.length
  · simp [h,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  · have hh : (w.map Bool.not).length ≤ i := by simpa using (Nat.le_of_not_gt h)
    rw [if_neg h,List.getD_eq_default _ _ hh]
lemma bad_wire (w : List Bool) (i : ℕ) (h : ¬ i<w.length) : w.getD i false=false :=
  List.getD_eq_default _ _ (Nat.le_of_not_gt h)
set_option maxHeartbeats 600000 in
lemma scalar_flip (w : List Bool) (g : Gate) (hg : legal g) :
    scalar (w.map Bool.not) (flipGate w.length g) = !(scalar w g) := by
  obtain ⟨op,ws⟩ := g
  obtain ⟨h,sz⟩ := hg
  change op=.and ∨ op=.or ∨ op=.not at h
  change ws.length ≤ 2 at sz
  rcases ws with _ | ⟨a,_ | ⟨b,_ | ⟨c,tl⟩⟩⟩
  · rcases h with rfl|rfl|rfl <;> simp [flipGate,scalar,GateOp.eval]
  · rcases h with rfl|rfl|rfl <;> by_cases va : a<w.length <;>
      simp [flipGate,scalar,GateOp.eval,va,flip_wire,bad_wire]
  · rcases h with rfl|rfl|rfl <;> by_cases va : a<w.length <;> by_cases vb : b<w.length <;>
      simp [flipGate,scalar,GateOp.eval,va,vb,flip_wire,bad_wire,Bool.not_or,Bool.not_and]
  · simp at sz

def flipList : ℕ → List Gate → List Gate
  | _, [] => []
  | n, g::gs => flipGate n g :: flipList (n+1) gs
lemma flip_length (n : ℕ) (gs : List Gate) : (flipList n gs).length = gs.length := by
  induction gs generalizing n <;> simp_all [flipList]
lemma flip_all (gs : List Gate) (n : ℕ) (legalIn : ∀ g ∈ gs, legal g) :
    ∀ g ∈ flipList n gs, legal g := by
  induction gs generalizing n with
  | nil => simp [flipList]
  | cons g gs ih =>
    intro h mem
    rcases List.mem_cons.mp mem with rfl|lt
    · exact flip_legal n _ (legalIn _ List.mem_cons_self)
    · exact ih (n+1) (fun v hv => legalIn v (List.mem_cons_of_mem _ hv)) _ lt
lemma scan_length (gs : List Gate) (w : List Bool) : (gs.foldl next w).length = w.length+gs.length := by
  induction gs generalizing w <;> simp_all [next,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
lemma flip_scan (gs : List Gate) (w : List Bool) (ok : ∀ g ∈ gs, legal g) :
    (flipList w.length gs).foldl next (w.map Bool.not) = (gs.foldl next w).map Bool.not := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [flipList,List.foldl_cons]
    have e : next (w.map Bool.not) (flipGate w.length g) = (next w g).map Bool.not := by
      simp [next,scalar_flip _ _ (ok _ List.mem_cons_self)]
    rw [e]
    have n : (next w g).length = w.length+1 := by simp [next]
    rw [←n,ih _ (fun v hv => ok _ (List.mem_cons_of_mem _ hv))]
lemma dual_size {n t : ℕ} (f : (Fin n → Bool) → Bool) (pos : ∃ y, f y = true)
    (haveC : HasCircuitSize n f t) : HasCircuitSize n (fun x => !(f (fun i => !(x i)))) t := by
  obtain ⟨C,ok,hsize,eval⟩ := haveC
  have legalIn : ∀ g ∈ C.gates, legal g := by
    intro g hg
    exact ok g hg
  let D : Circuit := ⟨flipList n C.gates,C.output⟩
  have fan : FanInTwo D := by
    intro g hg
    exact flip_all C.gates n legalIn g hg
  refine ⟨D,fan,?_,?_⟩
  · simpa only [D,Circuit.size,flip_length] using hsize
  · intro x
    let y (i : Fin n) := !(x i)
    have e : (List.ofFn y).map Bool.not = List.ofFn x := by
      rw [List.map_ofFn];simp [y,Function.comp_def]
    have he := flip_scan C.gates (List.ofFn y) legalIn
    rw [e,List.length_ofFn] at he
    show ((flipList n C.gates).foldl next (List.ofFn x)).getD C.output false = !(f y)
    rw [he,flip_wire]
    have valid : C.output < n+C.gates.length := by
      by_contra! bad
      obtain ⟨z,hz⟩ := pos
      have zz := (eval z).trans hz
      change (C.gates.foldl next (List.ofFn z)).getD C.output false = true at zz
      rw [List.getD_eq_default _ _ (by simpa only [scan_length,List.length_ofFn] using bad)] at zz
      contradiction
    rw [if_pos (by simpa only [scan_length,List.length_ofFn] using valid)]
    exact congrArg Bool.not (eval y)
end PEqualNP.Outside.V_meta_95312__k8_aux.TransferDual
namespace PEqualNP.Outside.V_meta_95312__k8_aux

namespace ValueRestriction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

end CircuitProof

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

end CircuitProof

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

abbrev Stat := Sum Bool ℕ

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def Stat.Valid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, Stat.Valid w.length s) :
    Stat.Valid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    Stat.val (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, Stat.Valid m s → Stat.Valid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, Stat.Valid w.length s →
    Stat.val (w ++ t) s = Stat.val w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    Stat.Valid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    Stat.val (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show Stat.Valid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      Stat.val (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def isNotGate (op : GateOp) : Bool :=
  match op with
  | .not => true
  | _ => false

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def opCount (test : GateOp → Bool) (gs : List Gate) : ℕ :=
  gs.countP (fun g => test g.op)

lemma simplify_same_op (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, g.op = op := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; rfl)
  · simp at hg
  · simp at hg

lemma opCount_append (test : GateOp → Bool) (gs hs : List Gate) :
    opCount test (gs ++ hs) = opCount test gs + opCount test hs := by
  simp [opCount]

lemma opCount_cons (test : GateOp → Bool) (g : Gate) (gs : List Gate) :
    opCount test (g :: gs) = opCount test gs + (if test g.op then 1 else 0) := by
  by_cases h : test g.op <;> simp [opCount, h]

lemma simplify_opCount_le (test : GateOp → Bool) (op : GateOp) (m : ℕ) (ins : List Stat) :
    opCount test (simplify op m ins).1.toList ≤ (if test op then 1 else 0) := by
  cases h : (simplify op m ins).1 with
  | none => simp [opCount]
  | some g =>
    have hg : g ∈ (simplify op m ins).1 := by simp [h]
    have he := simplify_same_op op m ins g hg
    simp [h, opCount_cons, opCount, he]

lemma elim_opCount_le (test : GateOp → Bool) (n : ℕ) (gs : List Gate) :
    ∀ acc : List Stat × List Gate,
      opCount test (elim n gs acc).2 ≤ opCount test acc.2 + opCount test gs := by
  induction gs with
  | nil => intro acc; simp [elim, opCount]
  | cons g gs ih =>
    intro acc
    change opCount test (elim n gs (elimStep n acc g)).2 ≤ _
    apply (ih (elimStep n acc g)).trans
    simp only [elimStep, opCount_append, opCount_cons]
    have hb := simplify_opCount_le test g.op (n + acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
    omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def nonNotCount (gs : List Gate) : ℕ :=
  gs.countP (fun g => !(isNotGate g.op))

lemma elim_nonNotCount (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) :
    nonNotCount (elim n gs acc).2 ≤ nonNotCount acc.2 + nonNotCount gs :=
  elim_opCount_le (fun op => !(isNotGate op)) n gs acc

end CircuitProof

namespace CircuitProof

open PEqualNP.CircuitLowerBounds

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def CleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def CleanL (m : ℕ) (gs : List Gate) : Prop :=
  ∀ (p : ℕ) (g : Gate), gs[p]? = some g → CleanGate (m + p) g

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem CleanGate.nok {m : ℕ} {g : Gate} (h : CleanGate m g) : NOk g := by
  rcases h with ⟨h1, j, _, h2⟩ | ⟨h1 | h1, j, k, _, _, h2⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inr rfl)
    · rw [h2]; simp
    · intro _; rw [h2]; simp
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inl rfl
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inl rfl)
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem CleanGate.lt {m : ℕ} {g : Gate} (h : CleanGate m g) : ∀ a ∈ g.inputs, a < m := by
  intro a ha
  rcases h with ⟨_, j, hj, h2⟩ | ⟨_, j, k, hj, hk, h2⟩
  · rw [h2] at ha
    simp at ha
    subst ha; exact hj
  · rw [h2] at ha
    simp at ha
    rcases ha with rfl | rfl
    · exact hj
    · exact hk

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem clean_nok (m : ℕ) (gs : List Gate) (h : CleanL m gs) : ∀ g ∈ gs, NOk g := by
  intro g hg
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hg
  exact (h p g hp).nok

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat) (hv : ∀ s ∈ ins, Stat.Valid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanGate m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    refine Or.inr ⟨Or.inl rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    refine Or.inr ⟨Or.inr rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    refine Or.inl ⟨rfl, _, ?_, rfl⟩
    exact hv _ List.mem_cons_self
  · simp at hg
  · simp at hg

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem toList_getElem? {α : Type} (o : Option α) (k : ℕ) (a : α)
    (h : o.toList[k]? = some a) : k = 0 ∧ a ∈ o := by
  cases o with
  | none => simp at h
  | some b =>
    cases k with
    | zero => simp at h; simp [h]
    | succ k => simp at h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem clean_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro w acc _ _ h; exact h
  | cons g gs ih =>
    intro w acc hok hinv hcl
    have hinv' : Inv n y (wiresFrom [g] w) (elimStep n acc g) :=
      inv_elim n y hy [g] w acc (fun g' hg' => hok g' (by simp at hg'; simp [hg'])) hinv
    refine ih _ (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')) hinv' ?_
    intro p g' hp
    have hp' : (acc.2 ++ (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)[p]? = some g' := hp
    by_cases hlt : p < acc.2.length
    · rw [List.getElem?_append_left hlt] at hp'
      exact hcl p g' hp'
    · rw [List.getElem?_append_right (by omega)] at hp'
      obtain ⟨h0, hmem⟩ := toList_getElem? _ _ _ hp'
      have hpl : p = acc.2.length := by omega
      rw [hpl]
      exact simplify_clean _ _ _ (fun s hs => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        exact (hinv.2 a).1) g' hmem

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def idStats (n : ℕ) : List Stat := List.ofFn (fun i : Fin n => Sum.inr i)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem inv_id (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (idStats n, []) := by
  refine ⟨by simp [idStats], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [idStats, hlt, Stat.Valid, Stat.val, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [idStats]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem getD_ofFn {α : Type} (m : ℕ) (F : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn F).getD j d = F j := by
  simp

end CircuitProof
namespace Restrict

open CircuitProof

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem elim_snoc (n : ℕ) (A : List Gate) (g : Gate) (acc : List Stat × List Gate) :
    elim n (A ++ [g]) acc = elimStep n (elim n A acc) g := by
  simp [elim, List.foldl_append]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem elim_stats_length (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih]
    simp [elimStep]
    omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem inv_start {n n' : ℕ} (s0 : Fin n → Stat) (hv : ∀ i, Stat.Valid n' (s0 i))
    (y : Fin n' → Bool) :
    Inv n' (List.ofFn y) (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i)) (List.ofFn s0, []) := by
  refine ⟨by simp, ?_⟩
  intro i
  by_cases hlt : i < n
  · have h1 : (List.ofFn s0).getD i (Sum.inl false) = s0 ⟨i, hlt⟩ :=
      getD_ofFn n s0 _ ⟨i, hlt⟩
    have h2 : (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i)).getD i false
        = Stat.val (List.ofFn y) (s0 ⟨i, hlt⟩) :=
      getD_ofFn n (fun i => Stat.val (List.ofFn y) (s0 i)) _ ⟨i, hlt⟩
    show Stat.Valid (n' + ([] : List Gate).length) ((List.ofFn s0).getD i (Sum.inl false)) ∧
      Stat.val (wiresFrom [] (List.ofFn y)) ((List.ofFn s0).getD i (Sum.inl false)) = _
    rw [h1, h2]
    exact ⟨by simpa using hv ⟨i, hlt⟩, rfl⟩
  · show Stat.Valid (n' + ([] : List Gate).length) ((List.ofFn s0).getD i (Sum.inl false)) ∧
      Stat.val (wiresFrom [] (List.ofFn y)) ((List.ofFn s0).getD i (Sum.inl false)) = _
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem restrict_sem {n n' : ℕ} (gs : List Gate) (hok : ∀ g ∈ gs, Ok g) (s0 : Fin n → Stat)
    (hv : ∀ i, Stat.Valid n' (s0 i)) :
    CleanL n' (elim n' gs (List.ofFn s0, [])).2 ∧
    ∀ (y : Fin n' → Bool) (o : ℕ),
      Stat.val (wiresFrom (elim n' gs (List.ofFn s0, [])).2 (List.ofFn y))
        ((elim n' gs (List.ofFn s0, [])).1.getD o (Sum.inl false)) =
      (wiresFrom gs (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i))).getD o false := by
  constructor
  · exact clean_elim n' (List.ofFn fun _ : Fin n' => false) (by simp) gs _ _ hok
      (inv_start s0 hv _) (by intro p g hp; simp at hp)
  · intro y o
    exact ((inv_elim n' (List.ofFn y) (by simp) gs _ _ hok (inv_start s0 hv y)).2 o).2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem clean_fan (n : ℕ) (gs : List Gate) (o : ℕ) (h : CleanL n gs) : FanInTwo ⟨gs, o⟩ := by
  intro g hg
  exact (clean_nok n gs h g hg).1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem restrict_core {n n' : ℕ} (C : Circuit) (hfan : FanInTwo C) (s0 : Fin n → Stat)
    (hv : ∀ i, Stat.Valid n' (s0 i)) (f' : (Fin n' → Bool) → Bool)
    (he : ∀ y : Fin n' → Bool,
      C.eval (List.ofFn fun i => Stat.val (List.ofFn y) (s0 i)) = f' y)
    (hnc : ∃ y y', f' y ≠ f' y') :
    ∃ C' : Circuit, FanInTwo C' ∧ opCount isNotGate C'.gates ≤ opCount isNotGate C.gates ∧
      nonNotCount C'.gates ≤ nonNotCount C.gates ∧
      ∀ y : Fin n' → Bool, C'.eval (List.ofFn y) = f' y := by
  have hok : ∀ g ∈ C.gates, Ok g := hfan
  obtain ⟨hclean, hsem⟩ := restrict_sem C.gates hok s0 hv
  have hval : ∀ y : Fin n' → Bool,
      Stat.val (wiresFrom (elim n' C.gates (List.ofFn s0, [])).2 (List.ofFn y))
        ((elim n' C.gates (List.ofFn s0, [])).1.getD C.output (Sum.inl false)) = f' y := by
    intro y
    rw [hsem y C.output, ← he y]
    rfl
  cases hst : (elim n' C.gates (List.ofFn s0, [])).1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]
    rfl
  | inr j =>
    refine ⟨⟨(elim n' C.gates (List.ofFn s0, [])).2, j⟩, clean_fan n' _ j hclean, ?_, ?_, ?_⟩
    · simpa [opCount] using elim_opCount_le isNotGate n' C.gates (List.ofFn s0, [])
    · simpa [nonNotCount] using elim_nonNotCount n' C.gates (List.ofFn s0, [])
    · intro y
      have h := hval y
      rw [hst] at h
      exact h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem elim_count_marked (n : ℕ) (A B : List Gate) (g : Gate) (acc : List Stat × List Gate)
    (hg : isNotGate g.op = false)
    (hnone : (simplify g.op (n + (elim n A acc).2.length)
      (g.inputs.map fun i => (elim n A acc).1.getD i (Sum.inl false))).1 = none) :
    nonNotCount (elim n (A ++ g :: B) acc).2 + 1 ≤ nonNotCount acc.2 + nonNotCount (A ++ g :: B) := by
  have h1 : elim n (A ++ g :: B) acc = elim n B (elimStep n (elim n A acc) g) := by
    simp [elim, List.foldl_append]
  have h2 := elim_nonNotCount n B (elimStep n (elim n A acc) g)
  have h3 := elim_nonNotCount n A acc
  have h4 : nonNotCount (elimStep n (elim n A acc) g).2 = nonNotCount (elim n A acc).2 := by
    show nonNotCount ((elim n A acc).2 ++ (simplify g.op (n + (elim n A acc).2.length)
      (g.inputs.map fun i => (elim n A acc).1.getD i (Sum.inl false))).1.toList) = _
    rw [hnone]
    simp
  have h5 : nonNotCount (A ++ g :: B) = nonNotCount A + nonNotCount B + 1 := by
    simp [nonNotCount, List.countP_append, List.countP_cons, hg]
    omega
  rw [h1, h5]
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem simplify_binary_some (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (m : ℕ)
    (ins : List Stat) (h : (simplify op m ins).1 ≠ none) :
    ∃ a b, ins = [Sum.inr a, Sum.inr b] := by
  rcases hop with rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simplify, simpAnd] at h ⊢
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simplify, simpOr] at h ⊢

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem simplify_not_inr (m : ℕ) (ins : List Stat) (k : ℕ)
    (h : (simplify GateOp.not m ins).2 = Sum.inr k) : ∃ a rest, ins = Sum.inr a :: rest := by
  rcases ins with _ | ⟨a, l⟩
  · simp [simplify, simpNot] at h
  · cases a with
    | inl c => simp [simplify, simpNot] at h
    | inr a => exact ⟨a, l, rfl⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem restrict_drop {n : ℕ} (C : Circuit) (hfan : FanInTwo C) (p : Fin n) (b : Bool)
    (f : (Fin n → Bool) → Bool) (he : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x)
    (hdep : ∃ x : Fin n → Bool, f (Function.update x p true) ≠ f (Function.update x p false))
    (hnc : ∃ x y : Fin n → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b)) :
    ∃ C' : Circuit, FanInTwo C' ∧ opCount isNotGate C'.gates ≤ opCount isNotGate C.gates ∧
      nonNotCount C'.gates + 1 ≤ nonNotCount C.gates ∧
      ∀ x : Fin n → Bool, C'.eval (List.ofFn x) = f (Function.update x p b) := by
  classical
  have hok : ∀ g ∈ C.gates, Ok g := hfan
  let s0 : Fin n → Stat := fun i => if i = p then Sum.inl b else Sum.inr i.val
  have s0p : ∀ i : Fin n, i = p → s0 i = Sum.inl b := fun i h => if_pos h
  have s0n : ∀ i : Fin n, i ≠ p → s0 i = Sum.inr i.val := fun i h => if_neg h
  have hv : ∀ i, Stat.Valid n (s0 i) := by
    intro i
    by_cases h : i = p
    · rw [s0p i h]; trivial
    · rw [s0n i h]; exact i.isLt
  have hold : ∀ y : Fin n → Bool,
      (fun i => Stat.val (List.ofFn y) (s0 i)) = Function.update y p b := by
    intro y
    funext i
    by_cases h : i = p
    · rw [s0p i h, h, Function.update_self]; rfl
    · rw [s0n i h, Function.update_of_ne h]
      exact getD_ofFn n y false i
  obtain ⟨hclean, hsem⟩ := restrict_sem C.gates hok s0 hv
  have hval : ∀ y : Fin n → Bool,
      Stat.val (wiresFrom (elim n C.gates (List.ofFn s0, [])).2 (List.ofFn y))
        ((elim n C.gates (List.ofFn s0, [])).1.getD C.output (Sum.inl false))
        = f (Function.update y p b) := by
    intro y
    rw [hsem y C.output, hold y, ← he]
    rfl
  cases hst : (elim n C.gates (List.ofFn s0, [])).1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]
    rfl
  | inr jo =>
    refine ⟨⟨(elim n C.gates (List.ofFn s0, [])).2, jo⟩, clean_fan n _ jo hclean, ?_, ?_, ?_⟩
    · simpa [opCount] using elim_opCount_le isNotGate n C.gates (List.ofFn s0, [])
    swap
    · intro y
      have h := hval y
      rw [hst] at h
      exact h
    · by_cases hstrict : ∃ A g B, C.gates = A ++ g :: B ∧ isNotGate g.op = false ∧
          (simplify g.op (n + (elim n A (List.ofFn s0, [])).2.length)
            (g.inputs.map fun i => (elim n A (List.ofFn s0, [])).1.getD i (Sum.inl false))).1
              = none
      · obtain ⟨A, g, B, hsplit, hg, hnone⟩ := hstrict
        have hc := elim_count_marked n A B g (List.ofFn s0, []) hg hnone
        rw [← hsplit] at hc
        have hz : nonNotCount (([] : List Gate)) = 0 := rfl
        show nonNotCount (elim n C.gates (List.ofFn s0, [])).2 + 1 ≤ nonNotCount C.gates
        have hc' : nonNotCount (elim n C.gates (List.ofFn s0, [])).2 + 1
            ≤ nonNotCount ([] : List Gate) + nonNotCount C.gates := hc
        omega
      · exfalso
        push_neg at hstrict
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have key : ∀ A B, C.gates = A ++ B → ∀ i k,
            (elim n A (List.ofFn s0, [])).1.getD i (Sum.inl false) = Sum.inr k →
            (wiresFrom A (List.ofFn (Function.update x p true))).getD i false
              = (wiresFrom A (List.ofFn (Function.update x p false))).getD i false := by
          intro A
          induction A using List.reverseRecOn with
          | nil =>
            intro B _ i k hik
            have hik0 : (List.ofFn s0).getD i (Sum.inl false) = Sum.inr k := hik
            show (List.ofFn (Function.update x p true)).getD i false
              = (List.ofFn (Function.update x p false)).getD i false
            by_cases hlt : i < n
            · have h1 : (List.ofFn s0).getD i (Sum.inl false) = s0 ⟨i, hlt⟩ :=
                getD_ofFn n s0 _ ⟨i, hlt⟩
              have hne : (⟨i, hlt⟩ : Fin n) ≠ p := by
                intro h
                rw [h1, s0p _ h] at hik0
                cases hik0
              have e1 : (List.ofFn (Function.update x p true)).getD i false
                  = Function.update x p true ⟨i, hlt⟩ := getD_ofFn n _ false ⟨i, hlt⟩
              have e2 : (List.ofFn (Function.update x p false)).getD i false
                  = Function.update x p false ⟨i, hlt⟩ := getD_ofFn n _ false ⟨i, hlt⟩
              rw [e1, e2, Function.update_of_ne hne, Function.update_of_ne hne]
            · exfalso
              rw [List.getD_eq_default _ _ (by simp; omega)] at hik0
              cases hik0
          | append_singleton A g ih =>
            intro B hsplit i k hik
            have hsplit' : C.gates = A ++ g :: B := by rw [hsplit]; simp
            have ihA := ih (g :: B) hsplit'
            have hgok : Ok g := hok g (by rw [hsplit']; simp)
            have hlen : (elim n A (List.ofFn s0, [])).1.length = n + A.length := by
              rw [elim_stats_length]; simp
            have hw : ∀ X : List Bool, wiresFrom (A ++ [g]) X = wiresFrom A X ++
                [g.op.eval (g.inputs.map fun i => (wiresFrom A X).getD i false)] := by
              intro X; rw [wiresFrom_append]; rfl
            have hwl : ∀ X : List Bool, X.length = n →
                (wiresFrom A X).length = n + A.length := by
              intro X hX; rw [length_wiresFrom, hX]
            rw [elim_snoc] at hik
            have hik1 : ((elim n A (List.ofFn s0, [])).1 ++
                [(simplify g.op (n + (elim n A (List.ofFn s0, [])).2.length)
                  (g.inputs.map fun i =>
                    (elim n A (List.ofFn s0, [])).1.getD i (Sum.inl false))).2]).getD i
                  (Sum.inl false) = Sum.inr k := hik
            rw [hw, hw]
            by_cases hi : i = n + A.length
            · have hik2 : (simplify g.op (n + (elim n A (List.ofFn s0, [])).2.length)
                  (g.inputs.map fun i =>
                    (elim n A (List.ofFn s0, [])).1.getD i (Sum.inl false))).2 = Sum.inr k := by
                rw [hi, ← hlen, getD_snoc_eq] at hik1
                exact hik1
              have e1 : ∀ X : List Bool, X.length = n →
                  (wiresFrom A X ++ [g.op.eval (g.inputs.map fun i =>
                    (wiresFrom A X).getD i false)]).getD i false
                  = g.op.eval (g.inputs.map fun i => (wiresFrom A X).getD i false) := by
                intro X hX
                rw [hi, ← hwl X hX, getD_snoc_eq]
              rw [e1 _ (by simp), e1 _ (by simp)]
              have hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := hgok.1
              have binary : (g.op = GateOp.and ∨ g.op = GateOp.or) →
                  g.op.eval (g.inputs.map fun i =>
                    (wiresFrom A (List.ofFn (Function.update x p true))).getD i false)
                  = g.op.eval (g.inputs.map fun i =>
                    (wiresFrom A (List.ofFn (Function.update x p false))).getD i false) := by
                intro hb
                have hnn : isNotGate g.op = false := by
                  rcases hb with h | h <;> rw [h] <;> rfl
                have hemit := hstrict A g B hsplit' hnn
                obtain ⟨a, b, hins⟩ := simplify_binary_some g.op hb _ _ hemit
                rcases hgi : g.inputs with _ | ⟨u, _ | ⟨v, _ | ⟨c, l⟩⟩⟩
                · rw [hgi] at hins; simp at hins
                · rw [hgi] at hins; simp at hins
                · rw [hgi] at hins
                  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hins
                  have hu := ihA u a hins.1
                  have hv' := ihA v b hins.2
                  simp only [List.map_cons, List.map_nil, hu, hv']
                · rw [hgi] at hins; simp at hins
              rcases hop with hop | hop | hop
              · exact binary (Or.inl hop)
              · exact binary (Or.inr hop)
              · rw [hop] at hik2
                obtain ⟨a, rest, hins⟩ := simplify_not_inr _ _ _ hik2
                rcases hgi : g.inputs with _ | ⟨u, l⟩
                · rw [hgi] at hins; simp at hins
                · rw [hgi] at hins
                  simp only [List.map_cons, List.cons.injEq] at hins
                  have hu := ihA u a hins.1
                  rw [hop]
                  simp only [GateOp.eval, List.map_cons, List.headD_cons, hu]
            · rw [getD_snoc_ne _ _ _ _ (by rw [hlen]; exact hi)] at hik1
              rw [getD_snoc_ne _ _ _ _ (by rw [hwl _ (by simp)]; exact hi),
                getD_snoc_ne _ _ _ _ (by rw [hwl _ (by simp)]; exact hi)]
              exact ihA i k hik1
        have hfin := key C.gates [] (by simp) C.output jo hst
        rw [← he, ← he]
        exact hfin

end Restrict

open CircuitProof Restrict

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partition_count (gs : List Gate) :
    opCount isNotGate gs + nonNotCount gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases h : isNotGate g.op <;>
      simp [opCount, nonNotCount, List.countP_cons, h] at ih ⊢ <;> omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem hasCircuitSize_restrict {n m t : ℕ} {f : (Fin n → Bool) → Bool}
    (has : HasCircuitSize n f t) (p : Fin n) (b : Bool)
    (hdep : ∃ x : Fin n → Bool, f (Function.update x p true) ≠ f (Function.update x p false))
    (pin : Fin n → Stat) (valid : ∀ i, Stat.Valid m (pin i))
    (sub : (Fin m → Bool) → Bool)
    (map : ∀ y, f (Function.update (fun i => Stat.val (List.ofFn y) (pin i)) p b) = sub y)
    (nonconst : ∃ y y', sub y ≠ sub y') :
    ∃ u, u + 1 ≤ t ∧ HasCircuitSize m sub u := by
  obtain ⟨C, fan, size, correct⟩ := has
  obtain ⟨y, y', different⟩ := nonconst
  have nc : ∃ x x' : Fin n → Bool,
      f (Function.update x p b) ≠ f (Function.update x' p b) := by
    refine ⟨(fun i => Stat.val (List.ofFn y) (pin i)), (fun i => Stat.val (List.ofFn y') (pin i)), ?_⟩
    rw [map y, map y']
    exact different
  obtain ⟨D, fd, nd, bd, correctD⟩ := restrict_drop C fan p b f correct hdep nc
  have evalD : ∀ z : Fin m → Bool, D.eval (List.ofFn fun i =>
      Stat.val (List.ofFn z) (pin i)) = sub z := by
    intro z
    rw [correctD, map]
  obtain ⟨E, fe, ne, be, evalE⟩ :=
    restrict_core D fd pin valid sub evalD ⟨y, y', different⟩
  refine ⟨E.size, ?_, ⟨E, fe, le_rfl, evalE⟩⟩
  have he := partition_count E.gates
  have hc := partition_count C.gates
  change E.gates.length + 1 ≤ t
  change C.gates.length ≤ t at size
  omega

end ValueRestriction
end PEqualNP.Outside.V_meta_95312__k8_aux

namespace PEqualNP.Outside.V_meta_95312__k8_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open ValueRestriction.CircuitProof
def f7 (x : Fin 7 → Bool) := (1229782938247303487 * 2^64 + 1519143629599610175 : ℕ).testBit (tableIndex x)
def f6 (x : Fin 6 → Bool) := (70366596661247 : ℕ).testBit (tableIndex x)
def face (x : Fin 6 → Bool) := !(f6 (fun i => !(x i)))
def pin : Fin 7 → Stat := ![Sum.inr 4, Sum.inr 5, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inl true]
theorem lower (t : ℕ) (h : HasCircuitSize 7 f7 t) : 8 ≤ t := by
  have dep : ∃ x : Fin 7 → Bool, f7 (Function.update x 6 true) ≠ f7 (Function.update x 6 false) :=
    ⟨(fun j => (10 : ℕ).testBit j.val), by decide⟩
  have valid : ∀ j, Stat.Valid 6 (pin j) := by
    intro j
    fin_cases j <;> norm_num [pin,Stat.Valid]
  have cofactor : ∀ y : Fin 6 → Bool,
      f7 (Function.update (fun j => Stat.val (List.ofFn y) (pin j)) 6 true) = face y := by decide +kernel
  have nc : ∃ x y : Fin 6 → Bool, face x ≠ face y :=
    ⟨(fun j => (0 : ℕ).testBit j.val), (fun j => (18 : ℕ).testBit j.val), by decide⟩
  obtain ⟨u,hu,hs⟩ := ValueRestriction.hasCircuitSize_restrict h 6 true dep pin valid _ cofactor nc
  have restored := TransferDual.dual_size face ⟨(fun j => (0 : ℕ).testBit j.val), by decide⟩ hs
  have restore : (fun x : Fin 6 → Bool => !(face (fun j => !(x j)))) = f6 := by
    funext x
    exact (by decide +kernel : ∀ y : Fin 6 → Bool, (!(face (fun j => !(y j)))) = f6 y) x
  rw [restore] at restored
  have floor := Donor.2 u restored
  omega

def upperCircuit : Circuit := ⟨[
  ⟨.and,[1,2]⟩,
  ⟨.or,[4,5]⟩,
  ⟨.or,[3,8]⟩,
  ⟨.and,[1,6]⟩,
  ⟨.or,[0,10]⟩,
  ⟨.and,[9,11]⟩,
  ⟨.or,[7,12]⟩,
  ⟨.not,[13]⟩],14⟩
theorem upper : HasCircuitSize 7 f7 8 := by
  refine ⟨upperCircuit, ?_, by decide, by decide +kernel⟩
  simp [upperCircuit,FanInTwo]

end PEqualNP.Outside.V_meta_95312__k8_aux
theorem PEqualNP.Outside.V_meta_95312__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1229782938247303487 * 2^64 + 1519143629599610175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1229782938247303487 * 2^64 + 1519143629599610175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_95312__k8_aux.upper, PEqualNP.Outside.V_meta_95312__k8_aux.lower⟩
