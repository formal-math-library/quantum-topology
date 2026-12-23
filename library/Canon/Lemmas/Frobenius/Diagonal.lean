/-
The diagonal Frobenius structure on a finite product of copies of the ground ring.
-/
import Canon.Frobenius.Basic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The diagonal Frobenius algebra with prescribed projector traces

Let `ι` be a finite type, `R` a commutative semiring and `u : ι → Rˣ` a family of units.  The
algebra `ι → R` of functions has the orthogonal idempotents `P_i = Pi.single i 1`.  This file
gives it the coalgebra structure with counit `f ↦ ∑ i, u i * f i`, so that `P_i` has trace `u i`,
and comultiplication `P_i ↦ (u i)⁻¹ • P_i ⊗ P_i`, and proves the Frobenius law for it.

Nothing here is a global instance: `Frobenius.Diagonal.coalgebra u` is a definition, to be
installed on a type of one's own.
-/

open scoped TensorProduct

namespace Frobenius

namespace Diagonal

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]

/-- The linear form `f ↦ ∑ i, u i * f i` on `ι → R`. -/
def counit (u : ι → Rˣ) : (ι → R) →ₗ[R] R :=
  ∑ i, (u i : R) • LinearMap.proj i

/-- The linear map sending the `i`-th idempotent `P_i` of `ι → R` to `(u i)⁻¹ • P_i ⊗ P_i`. -/
noncomputable def comul (u : ι → Rˣ) : (ι → R) →ₗ[R] (ι → R) ⊗[R] (ι → R) :=
  ∑ i, (LinearMap.proj i).smulRight
    ((((u i)⁻¹ : Rˣ) : R) • (Pi.single i (1 : R) ⊗ₜ[R] Pi.single i (1 : R)))

omit [DecidableEq ι] in
/-- The diagonal counit is `f ↦ ∑ i, u i * f i`. -/
theorem counit_apply (u : ι → Rˣ) (f : ι → R) : counit u f = ∑ i, (u i : R) * f i := by
  simp [counit]

/-- The diagonal coproduct is `f ↦ ∑ i, (f i * (u i)⁻¹) • P_i ⊗ P_i`. -/
theorem comul_apply (u : ι → Rˣ) (f : ι → R) :
    comul u f = ∑ i, (f i * (((u i)⁻¹ : Rˣ) : R)) •
      (Pi.single i (1 : R) ⊗ₜ[R] Pi.single i (1 : R)) := by
  simp [comul, mul_smul]

/-- The diagonal counit of `r • P_i` is `u i * r`. -/
theorem counit_single (u : ι → Rˣ) (i : ι) (r : R) :
    counit u (Pi.single i r) = (u i : R) * r := by
  rw [counit_apply, Finset.sum_eq_single i] <;> simp +contextual

/-- The diagonal coproduct of `r • P_i` is `(r * (u i)⁻¹) • P_i ⊗ P_i`. -/
theorem comul_single (u : ι → Rˣ) (i : ι) (r : R) :
    comul u (Pi.single i r) = (r * (((u i)⁻¹ : Rˣ) : R)) •
      (Pi.single i (1 : R) ⊗ₜ[R] Pi.single i (1 : R)) := by
  rw [comul_apply, Finset.sum_eq_single i] <;> simp +contextual

/-- The diagonal coproduct is coassociative. -/
theorem coassoc (u : ι → Rˣ) :
    TensorProduct.assoc R (ι → R) (ι → R) (ι → R) ∘ₗ (comul u).rTensor (ι → R) ∘ₗ
      comul u = (comul u).lTensor (ι → R) ∘ₗ comul u := by
  refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
  simp [comul_single, TensorProduct.smul_tmul', smul_smul]
  simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]

/-- The diagonal counit is a left counit of the diagonal coproduct. -/
theorem rTensor_counit_comp_comul (u : ι → Rˣ) :
    (counit u).rTensor (ι → R) ∘ₗ comul u = TensorProduct.mk R _ _ 1 := by
  refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
  simp [comul_single, counit_single, TensorProduct.smul_tmul']

/-- The diagonal counit is a right counit of the diagonal coproduct. -/
theorem lTensor_counit_comp_comul (u : ι → Rˣ) :
    (counit u).lTensor (ι → R) ∘ₗ comul u = (TensorProduct.mk R _ _).flip 1 := by
  refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
  simp [comul_single, counit_single, TensorProduct.smul_tmul']
  rw [TensorProduct.smul_tmul]
  simp

/-- The coalgebra structure on `ι → R` with counit `f ↦ ∑ i, u i * f i` and comultiplication
`P_i ↦ (u i)⁻¹ • P_i ⊗ P_i`. -/
@[reducible] noncomputable def coalgebra (u : ι → Rˣ) : Coalgebra R (ι → R) where
  comul := comul u
  counit := counit u
  coassoc := coassoc u
  rTensor_counit_comp_comul := rTensor_counit_comp_comul u
  lTensor_counit_comp_comul := lTensor_counit_comp_comul u

omit [Fintype ι] in
/-- The idempotents `P_i` of `ι → R` are orthogonal. -/
theorem single_one_mul_single_one (i j : ι) :
    (Pi.single i (1 : R) : ι → R) * Pi.single j 1 = if i = j then Pi.single i 1 else 0 := by
  ext l
  by_cases h : i = j
  · subst h
    by_cases hl : l = i <;> simp [hl]
  · by_cases hl : l = i
    · subst hl
      simp [h]
    · simp [hl, h]

/-- The diagonal coalgebra structure satisfies the Frobenius law with the pointwise product. -/
theorem frobeniusAlgebra (u : ι → Rˣ) : @FrobeniusAlgebra R (ι → R) _ _ _ (coalgebra u) := by
  have h1 : @Coalgebra.comul R (ι → R) _ _ _ (coalgebra u).toCoalgebraStruct = comul u := rfl
  refine @FrobeniusAlgebra.mk R (ι → R) _ _ _ (coalgebra u) ?_ ?_
  · refine TensorProduct.ext (LinearMap.pi_ext' fun i => LinearMap.ext_ring
      (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_))
    rw [h1]
    simp only [LinearMap.coe_comp, LinearMap.coe_single, Function.comp_apply,
      LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.mul'_apply,
      single_one_mul_single_one, LinearEquiv.coe_coe, LinearMap.lTensor_tmul, comul_single,
      one_mul, TensorProduct.tmul_smul, map_smul, TensorProduct.assoc_symm_tmul,
      LinearMap.rTensor_tmul]
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte, comul_single, one_mul]
    · simp only [h, ↓reduceIte, map_zero, TensorProduct.zero_tmul, smul_zero]
  · refine TensorProduct.ext (LinearMap.pi_ext' fun i => LinearMap.ext_ring
      (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_))
    rw [h1]
    simp only [LinearMap.coe_comp, LinearMap.coe_single, Function.comp_apply,
      LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.mul'_apply,
      single_one_mul_single_one, LinearEquiv.coe_coe, LinearMap.rTensor_tmul, comul_single,
      one_mul, TensorProduct.smul_tmul', TensorProduct.assoc_tmul, LinearMap.lTensor_tmul]
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte, comul_single, one_mul, TensorProduct.smul_tmul']
    · simp only [h, ↓reduceIte, map_zero, TensorProduct.tmul_zero]

/-- In the diagonal coalgebra the product of the two legs of `Δ(1)` is the function
`i ↦ (u i)⁻¹`. -/
theorem mul'_comul_one (u : ι → Rˣ) :
    LinearMap.mul' R (ι → R) (comul u 1) = fun i => (((u i)⁻¹ : Rˣ) : R) := by
  rw [comul_apply]
  simp only [Pi.one_apply, one_mul, map_sum, map_smul, LinearMap.mul'_apply,
    single_one_mul_single_one, ↓reduceIte]
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

end Diagonal

end Frobenius
