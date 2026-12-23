/-
Irreducibility of the standard representation of `sl₂`.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The standard representation of `sl₂` is irreducible

Only zero and the whole plane are stable under the matrices of trace zero, the complexified Lie
algebra of `SU(2)`.
-/

open Matrix

namespace LieAlgebra.IsKilling

/-- Only zero and the whole plane are stable under the standard representation of `sl₂`. -/
theorem eq_bot_or_eq_top_standard (W : Submodule ℂ (Fin 2 → ℂ))
    (hW : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, A.trace = 0 → ∀ w ∈ W, A.mulVec w ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  refine or_iff_not_imp_left.2 fun hne => ?_
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have he : (![w 1, 0] : Fin 2 → ℂ) ∈ W := by
    convert hW !![0, 1; 0, 0] (by simp [Matrix.trace_fin_two]) w hw using 1
    funext i
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_two]
  have hf : (![0, w 0] : Fin 2 → ℂ) ∈ W := by
    convert hW !![0, 0; 1, 0] (by simp [Matrix.trace_fin_two]) w hw using 1
    funext i
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_two]
  have key : ∀ a : ℂ, a ≠ 0 → (![a, 0] : Fin 2 → ℂ) ∈ W → W = ⊤ := fun a ha h1 => by
    have h2 : (![0, a] : Fin 2 → ℂ) ∈ W := by
      convert hW !![0, 0; 1, 0] (by simp [Matrix.trace_fin_two]) _ h1 using 1
      funext i
      fin_cases i <;> simp [dotProduct, Fin.sum_univ_two]
    refine Submodule.eq_top_iff'.2 fun v => ?_
    convert W.add_mem (W.smul_mem (v 0 / a) h1) (W.smul_mem (v 1 / a) h2) using 1
    funext i
    fin_cases i <;> simp [ha]
  by_cases hw1 : w 1 = 0
  · have hw0' : w 0 ≠ 0 := fun h => hw0 (funext fun i => by fin_cases i <;> simp [h, hw1])
    refine key (w 0) hw0' ?_
    convert hw using 1
    funext i
    fin_cases i <;> simp [hw1]
  · exact key (w 1) hw1 he

end LieAlgebra.IsKilling
