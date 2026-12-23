/-
The weight of the highest root vector of a simple Lie algebra.
-/
import Canon.Lemmas.FurtherProofs.AffineModules.Casimir
import Canon.Lemmas.RootSystem.Comark
import Canon.Lemmas.RootSystem.HighestExists

/-!
# The weight of the highest root vector

If the Chevalley generators and the comarks of the data of an affine algebra are those of a Cartan
datum `C`, the values of the highest root at the simple coroots are the weight of the highest root
of `C` (`LieAlgebra.AffineDatum.mark_eq_toWeight`).
-/

open QuantumGroup

namespace LieAlgebra.AffineDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {D : AffineDatum ι g} {C : CartanDatum ι}

/-- The product of the ratio of a simple root and its symmetrizer is half the square length of the
highest root. -/
theorem two_mul_ratio_mul_d (hC : C.IsFiniteType) (hI : C.IsIndecomposable)
    (hA : ∀ i j, D.gen.A i j = C.cartan j i) (hcm : D.comark = C.comark) (j : ι) :
    2 * ((D.ratio j : ℤ) * C.d j) = C.rootNorm C.highestRoot := by
  have hθ := (hC.isGreatest_highestRoot hI).1
  -- the products of the ratios and the symmetrizers are equal
  have hr (i : ι) : (D.ratio i : ℂ) * C.d i = D.ratio j * C.d j := by
    have h := hI.2 {i | (D.ratio i : ℂ) * C.d i = D.ratio j * C.d j} ⟨j, by simp⟩
      fun i hi k hk => by
        by_contra h0
        refine hk (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
        rw [← (Finset.mem_filter.1 hi).2]
        refine mul_right_cancel₀ (Int.cast_ne_zero.2 h0 : (C.cartan i k : ℂ) ≠ 0) ?_
        have h1 := D.form_symm.eq (D.gen.h i) (D.gen.h k)
        have h2 : (C.d i : ℂ) * C.cartan i k = C.d k * C.cartan k i := by exact_mod_cast C.symm i k
        simp only [form_h_h, hA] at h1
        linear_combination (C.d k : ℂ) * h1 - (D.ratio i : ℂ) * h2
    simpa using h.ge (Finset.mem_univ i)
  have h1 (i : ι) : (C.rootNorm C.highestRoot : ℂ) * D.mark i =
      2 * (D.ratio j * C.d j) * C.toWeight C.highestRoot i := by
    rw [D.mark_eq, C.toWeight_apply, hcm, Finset.mul_sum, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : (C.comark k : ℂ) * C.rootNorm C.highestRoot = C.highestRoot k * (2 * C.d k) := by
      exact_mod_cast C.comark_mul_rootNorm k
    rw [hA, ← hr k]
    push_cast
    linear_combination (D.ratio k * C.cartan i k : ℂ) * h2
  have h3 : ∑ i, (C.comark i : ℤ) * D.mark i = 2 := hcm ▸ D.sum_comark_mul_mark
  have h4 : ∑ i, (C.comark i : ℤ) * C.toWeight C.highestRoot i = 2 := by
    rw [← C.corootPairing_highestRoot_eq_sum_comark]
    exact mul_right_cancel₀ (C.rootNorm_pos_of_mem_roots hθ).ne'
      (C.corootPairing_mul_rootNorm hθ _)
  have h5 : (C.rootNorm C.highestRoot : ℂ) * (∑ i, (C.comark i : ℤ) * D.mark i : ℤ) =
      2 * (D.ratio j * C.d j) * (∑ i, (C.comark i : ℤ) * C.toWeight C.highestRoot i : ℤ) := by
    rw [Int.cast_sum, Int.cast_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    linear_combination (C.comark i : ℂ) * h1 i
  rw [h3, h4] at h5
  exact_mod_cast (mul_right_cancel₀ (Int.cast_ne_zero.2 two_ne_zero) h5).symm

/-- The vector of the highest root has the weight of the highest root. -/
theorem mark_eq_toWeight (hC : C.IsFiniteType) (hI : C.IsIndecomposable)
    (hA : ∀ i j, D.gen.A i j = C.cartan j i) (hcm : D.comark = C.comark) :
    D.mark = C.toWeight C.highestRoot := by
  have hN := (C.rootNorm_pos_of_mem_roots (hC.isGreatest_highestRoot hI).1).ne'
  refine funext fun i => Int.cast_injective (α := ℂ) (mul_left_cancel₀ (Int.cast_ne_zero.2 hN) ?_)
  rw [D.mark_eq, C.toWeight_apply, hcm, Finset.mul_sum, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (C.comark j : ℂ) * C.rootNorm C.highestRoot = C.highestRoot j * (2 * C.d j) := by
    exact_mod_cast C.comark_mul_rootNorm j
  have h2 : 2 * ((D.ratio j : ℂ) * C.d j) = C.rootNorm C.highestRoot := by
    exact_mod_cast two_mul_ratio_mul_d hC hI hA hcm j
  rw [hA]
  push_cast
  linear_combination (D.ratio j * C.cartan i j : ℂ) * h1 + (C.highestRoot j * C.cartan i j : ℂ) * h2

end LieAlgebra.AffineDatum
