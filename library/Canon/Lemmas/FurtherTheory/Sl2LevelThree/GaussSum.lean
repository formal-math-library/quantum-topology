/-
Gauss sums of integer symmetric matrices modulo two.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.Cast.Field
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Gauss sums over vectors modulo two

For an element `J` with `J ^ 4 = 1` and a symmetric integer matrix `A` the power `J ^ (u A u)`
depends only on `u` modulo `2`.  Its sum over the vectors modulo `2`
(`FurtherTheory.Sl2LevelThree.gaussSum`) is unchanged by a renaming of the indices and by a
congruence `A ↦ M A Mᵀ` with `det M` a unit, as isotopies and handle slides do to linking
matrices.
-/

namespace FurtherTheory.Sl2LevelThree

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {K : Type*} [Field K]

/-- The sum of `J ^ (x A x)` over the vectors `x` of zeros and ones. -/
def gaussSum (J : K) (A : Matrix ι ι ℤ) [DecidableEq ι] : K :=
  ∑ x : ι → ZMod 2, J ^ ((fun c => ((x c).val : ℤ)) ⬝ᵥ A.mulVec fun c => ((x c).val : ℤ))

/-- The quadratic form of a symmetric matrix modulo `4` depends only on the vector modulo `2`. -/
theorem four_dvd_quadForm_sub {A : Matrix ι ι ℤ} (hA : A.IsSymm) {u v : ι → ℤ}
    (h : ∀ c, (2 : ℤ) ∣ u c - v c) : (4 : ℤ) ∣ u ⬝ᵥ A.mulVec u - v ⬝ᵥ A.mulVec v := by
  choose t ht using h
  have hu : u = v + (2 : ℤ) • t := funext fun c => by
    have := ht c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hs : t ⬝ᵥ A.mulVec v = v ⬝ᵥ A.mulVec t := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]
  refine ⟨v ⬝ᵥ A.mulVec t + t ⬝ᵥ A.mulVec t, ?_⟩
  rw [hu]
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, hs, smul_eq_mul]
  ring

/-- Powers of an element of order dividing four agree at exponents congruent modulo four. -/
theorem zpow_eq_zpow_of_four_dvd {J : K} (hJ : J ^ 4 = 1) {a b : ℤ} (h : (4 : ℤ) ∣ a - b) :
    J ^ a = J ^ b := by
  obtain ⟨k, hk⟩ := h
  have h0 : J ≠ 0 := fun h0 => by rw [h0] at hJ; norm_num at hJ
  rw [show a = b + 4 * k by omega, zpow_add₀ h0, zpow_mul,
    show J ^ (4 : ℤ) = 1 from (zpow_natCast J 4).trans hJ, _root_.one_zpow, mul_one]

variable [DecidableEq ι] [DecidableEq κ] {J : K}

/-- The Gauss sum does not see the names of the indices. -/
theorem gaussSum_submatrix (A : Matrix ι ι ℤ) (e : κ ≃ ι) :
    gaussSum J (A.submatrix e e) = gaussSum J A := by
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl (ZMod 2))) _ _ fun x => ?_
  congr 1
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Fintype.sum_equiv e _ _ fun c => Fintype.sum_equiv e _ _ fun d => ?_
  simp [Equiv.arrowCongr]

/-- **Congruence.**  The Gauss sum of `M A Mᵀ` is that of `A` when `det M` is a unit. -/
theorem gaussSum_mul_mul_transpose (hJ : J ^ 4 = 1) {A : Matrix ι ι ℤ} (hA : A.IsSymm)
    {M : Matrix ι ι ℤ} (hM : IsUnit M.det) : gaussSum J (M * A * Mᵀ) = gaussSum J A := by
  set N : Matrix ι ι (ZMod 2) := (M.map (Int.castRingHom (ZMod 2)))ᵀ with hN
  have hdet : IsUnit N.det := by
    rw [hN, det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hM.map _
  have hbij : Function.Bijective N.mulVec :=
    ⟨mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hdet),
      mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hdet)⟩
  refine Fintype.sum_bijective N.mulVec hbij _ _ fun x => zpow_eq_zpow_of_four_dvd hJ ?_
  set u : ι → ℤ := fun c => ((x c).val : ℤ)
  have hq : u ⬝ᵥ (M * A * Mᵀ).mulVec u = Mᵀ.mulVec u ⬝ᵥ A.mulVec (Mᵀ.mulVec u) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  rw [hq]
  refine four_dvd_quadForm_sub hA fun c => ?_
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  simp [u, hN, mulVec, dotProduct]

/-- The Gauss sum of a matrix with one row. -/
theorem gaussSum_of_unique [Unique ι] (A : Matrix ι ι ℤ) :
    gaussSum J A = 1 + J ^ A default default := by
  rw [gaussSum, ← (Equiv.funUnique ι (ZMod 2)).symm.sum_comp,
    show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl,
    Finset.sum_pair (show (0 : ZMod 2) ≠ 1 by decide)]
  simp [dotProduct, mulVec, ZMod.val_one]

end FurtherTheory.Sl2LevelThree
