import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53446

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.and, [0, 13]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.and, [1, 15]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [17, 10]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [19, 18]⟩], 20⟩

theorem monotone : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

end PEqualNP.Outside.L_meta_53446

theorem PEqualNP.Outside.L_meta_53446 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (800559 : ℕ).testBit (6 * u.val + v.val)) 11) := by
  exact ⟨PEqualNP.Outside.L_meta_53446.circuit, PEqualNP.Outside.L_meta_53446.monotone, by decide +kernel, by decide +kernel⟩
