/-
The expectation of an element of a λ-lattice times an ascending word.
-/
import Canon.Lemmas.LambdaLattice.Shift

/-!
# Towards the one-click rotation of a λ-lattice

For `y` in `A (i + 1) (i + k + 1)` and the word `w = e (i + 1) ⋯ e (i + k)` the product `y w` is a
multiple of `η e (i + k)`, where `η` is its expectation onto `A i (i + k)`.  So `y` can be recovered
from `η`.
-/

namespace Published2.LambdaLattice

open _root_.LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
  {i k : ℕ} {y : 𝔄}

/-- The expectation of `y w`, multiplied by the last letter of `w`, is `d ^ (-2) y w`. -/
theorem cond_mul_asc_mul_e (hk : 1 ≤ k) (hy : y ∈ L.alg (i + 1) (i + k + 1)) :
    L.cond i (i + k) (y * L.asc i k) * L.e (i + k) =
      ((L.modulus : ℂ)⁻¹ ^ 2) • (y * L.asc i k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hz : y * L.asc i m ∈ L.alg i (i + (m + 1) + 1) :=
    mul_mem (L.alg_mono _ _ _ _ (by omega) le_rfl hy)
      (L.alg_mono _ _ _ _ le_rfl (by omega) (L.asc_mem i m))
  obtain ⟨η, hη, h⟩ := L.exists_mem_mul_e_eq (by omega) hz
  rw [show L.asc i (m + 1) = L.asc i m * L.e (i + (m + 1)) from rfl, ← mul_assoc, ← h,
    L.cond_mul_of_mem_left hη, L.cond_e i (i + (m + 1)) (by omega), mul_smul_comm, mul_one,
    smul_mul_assoc]

/-- An element of `A (i + 1) (i + k + 1)` vanishes if the expectation of `y w` does. -/
theorem eq_zero_of_cond_mul_asc (hk : 1 ≤ k) (hy : y ∈ L.alg (i + 1) (i + k + 1))
    (h : L.cond i (i + k) (y * L.asc i k) = 0) : y = 0 := by
  have h' := cond_mul_asc_mul_e hk hy
  rw [h, zero_mul, eq_comm, smul_eq_zero_iff_right L.inv_modulus_sq_ne_zero] at h'
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact eq_of_mul_asc_eq hy (zero_mem _) (h'.trans (zero_mul _).symm)

end Published2.LambdaLattice
