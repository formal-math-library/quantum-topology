import Canon.Lemmas.Links.CompactQuantumGroup.CompactMatrix
import Canon.QuantumGroup.SUq

/-!
# Characters of `SU_q(2)`

A pair `(a, c)` whose matrix `!![a, -q c*; c, a*]` is unitary gives a `*`-homomorphism from the
algebra of `SU_q(2)`. For numbers with `c = 0` these are the points of a circle, and for `q = 1`
all points of `SU(2)`.
-/

noncomputable section

open Matrix CompactMatrixQuantumGroup CompactMatrixQuantumGroup.SUq

namespace Published.CompactQuantumGroup

variable (q : ℝ) (hq : q ≠ 0)

/-- The universal property of `SU_q(2)`, on the fundamental matrix. -/
theorem exists_hom_SUq {B : Type} [CStarAlgebra B] {a c : B}
    (h : twoByTwo q a c ∈ unitary (Matrix (Fin 2) (Fin 2) B)) :
    ∃ φ : (SUq q hq).carrier →⋆ₐ[ℂ] B, (SUq q hq).fund.map φ = twoByTwo q a c := by
  have h' := (eval_relations_iff q ![a, c]).2 h
  exact ⟨UniversalCStarAlgebra.lift _ _ h', (map_twoByTwo q _ _ _).trans (congrArg₂ (twoByTwo q)
    (UniversalCStarAlgebra.lift_gen _ _ h' 0) (UniversalCStarAlgebra.lift_gen _ _ h' 1))⟩

/-- The circle of characters of `SU_q(2)`. -/
theorem exists_character_SUq {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ χ : (SUq q hq).carrier →⋆ₐ[ℂ] ℂ, (SUq q hq).fund.map χ = !![z, 0; 0, star z] := by
  have h : twoByTwo q z 0 = !![z, 0; 0, star z] := by simp [twoByTwo]
  have h₁ : star z * z = 1 := by simp [Complex.conj_mul', hz]
  have h₂ : z * star z = 1 := by rw [mul_comm, h₁]
  rw [← h]
  refine exists_hom_SUq q hq (Unitary.mem_iff.2 ⟨?_, ?_⟩) <;> rw [h] <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.mul_apply, Fin.sum_univ_two, star_apply]

/-- The points of `SU(2)` are characters of `SU_1(2)`. -/
theorem exists_character_SUq_one {a c : ℂ} (h : star a * a + star c * c = 1) :
    ∃ χ : (SUq 1 one_ne_zero).carrier →⋆ₐ[ℂ] ℂ,
      (SUq 1 one_ne_zero).fund.map χ = !![a, -star c; c, star a] := by
  have h₀ : twoByTwo 1 a c = !![a, -star c; c, star a] := by simp [twoByTwo]
  rw [← h₀]
  refine exists_hom_SUq 1 one_ne_zero (Unitary.mem_iff.2 ⟨?_, ?_⟩) <;> rw [h₀] <;> ext i j <;>
    fin_cases i <;> fin_cases j <;>
      simp_all [Matrix.mul_apply, Fin.sum_univ_two, star_apply, mul_comm, add_comm]

end Published.CompactQuantumGroup

end
