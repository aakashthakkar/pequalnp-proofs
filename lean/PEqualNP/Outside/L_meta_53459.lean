import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53459

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [2, 16]⟩,
    ⟨.or, [0, 17]⟩,
    ⟨.and, [18, 15]⟩,
    ⟨.or, [4, 19]⟩], 20⟩

theorem monotone : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

end PEqualNP.Outside.L_meta_53459

theorem PEqualNP.Outside.L_meta_53459 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (807671 : ℕ).testBit (6 * u.val + v.val)) 11) := by
  exact ⟨PEqualNP.Outside.L_meta_53459.circuit, PEqualNP.Outside.L_meta_53459.monotone, by decide +kernel, by decide +kernel⟩
