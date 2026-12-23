/-
Gradings of `ℤ[X]/(X²)` and of its tensor powers given by degrees of the two basis vectors.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.LabelTensor
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Gradings by degrees of basis vectors

If the two basis vectors of `ℤ[X]/(X²)` are given degrees, the tensor power over a finite set of
circles is graded by the degrees of the labellings.

## Main results

* `FurtherTheory.CircleTheory.isInternal_of_coordinates`: pieces cut out by coordinates form a
  direct sum.
* `FurtherTheory.CircleTheory.mem_span_vec_iff`: the pieces of the algebra in coordinates.
* `FurtherTheory.CircleTheory.labelEquiv`: the tensor power in coordinates.
* `FurtherTheory.CircleTheory.mem_span_homogeneous_iff`: the pieces of the tensor power in
  coordinates.
-/

open scoped TensorProduct

noncomputable section

namespace FurtherTheory.CircleTheory

/-- If membership in each piece says that the nonzero coordinates have that degree, the module is
the direct sum of the pieces. -/
theorem isInternal_of_coordinates {ι M : Type*} [Finite ι] [AddCommGroup M] [Module ℤ M]
    (e : M ≃ₗ[ℤ] (ι → ℤ)) (deg : ι → ℤ) {P : ℤ → Submodule ℤ M}
    (hP : ∀ d x, x ∈ P d ↔ ∀ i, e x i ≠ 0 → deg i = d) : DirectSum.IsInternal P := by
  classical
  have := Fintype.ofFinite ι
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_def.2 fun d => Submodule.disjoint_def.2 fun x hx hx' => ?_,
    eq_top_iff.2 fun x _ => ?_⟩
  · refine e.injective (funext fun i => ?_)
    rw [map_zero]
    by_contra hi
    have hle : (⨆ (d' : ℤ) (_ : d' ≠ d), P d') ≤
        LinearMap.ker ((LinearMap.proj i).comp e.toLinearMap) :=
      iSup₂_le fun d' hd' y hy => by
        simpa using not_not.1 fun h => hd' (((hP d' y).1 hy i h).symm.trans ((hP d x).1 hx i hi))
    exact hi (hle hx')
  · rw [show x = ∑ i, e.symm (Pi.single i (e x i)) by
      rw [← map_sum, Finset.univ_sum_single, e.symm_apply_apply]]
    refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem (deg i) ((hP _ _).2 ?_)
    intro j hj
    rw [e.apply_symm_apply, Pi.single_apply] at hj
    split_ifs at hj with h
    · rw [h]
    · exact absurd rfl hj

/-- The two coordinates of a dual number. -/
def coeffEquiv : DualNumber ℤ ≃ₗ[ℤ] (Bool → ℤ) :=
  LinearEquiv.ofBijective (LinearMap.pi LabelTensor.coeff)
    ⟨fun x y h => by
        rw [← LabelTensor.sum_coeff_smul_vec x, ← LabelTensor.sum_coeff_smul_vec y]
        exact Finset.sum_congr rfl fun b _ => congrArg (· • LabelTensor.vec b) (congrFun h b),
      fun κ => ⟨∑ b, κ b • LabelTensor.vec b, funext fun c => by
        cases c <;> simp [LinearMap.pi_apply, LabelTensor.coeff_vec, -zsmul_eq_mul]⟩⟩

/-- The span of the basis vectors of one degree consists of the dual numbers whose nonzero
coefficients have that degree. -/
theorem mem_span_vec_iff (deg : Bool → ℤ) (d : ℤ) (z : DualNumber ℤ) :
    z ∈ Submodule.span ℤ (LabelTensor.vec '' {b | deg b = d}) ↔
      ∀ b, coeffEquiv z b ≠ 0 → deg b = d := by
  constructor
  · intro hz b hb
    by_contra hd
    refine hb ?_
    have hle : Submodule.span ℤ (LabelTensor.vec '' {b | deg b = d}) ≤
        LinearMap.ker (LabelTensor.coeff b) := Submodule.span_le.2 <| by
      rintro _ ⟨c, hc, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LabelTensor.coeff_vec, if_neg]
      rintro rfl
      exact hd hc
    exact hle hz
  · intro h
    rw [← LabelTensor.sum_coeff_smul_vec z]
    refine Submodule.sum_mem _ fun b _ => ?_
    by_cases hb : LabelTensor.coeff b z = 0
    · simp [hb]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, h b hb, rfl⟩)

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The tensor power in the coordinates of the labellings. -/
def labelEquiv (C : Type*) [Fintype C] [DecidableEq C] :
    (⨂[ℤ] _ : C, DualNumber ℤ) ≃ₗ[ℤ] ((C → Bool) → ℤ) :=
  LinearEquiv.ofBijective (LinearMap.pi LabelTensor.evalAt)
    ⟨fun x y h => LabelTensor.ext_evalAt fun ℓ => congrFun h ℓ,
      fun κ => ⟨∑ ℓ, κ ℓ • LabelTensor.pure ℓ, funext fun ℓ => by
        simp [LinearMap.pi_apply, map_sum, LabelTensor.evalAt_pure, -zsmul_eq_mul]⟩⟩

/-- The span of the pure tensors of homogeneous vectors of total degree `d` consists of the
tensors whose nonzero coordinates belong to labellings of degree `d`. -/
theorem mem_span_homogeneous_iff (deg : Bool → ℤ) (d : ℤ) (x : ⨂[ℤ] _ : C, DualNumber ℤ) :
    x ∈ Submodule.span ℤ {t | ∃ (p : C → ℤ) (z : C → DualNumber ℤ),
        (∀ i, z i ∈ Submodule.span ℤ (LabelTensor.vec '' {b | deg b = p i})) ∧
          ∑ᶠ i, p i = d ∧ PiTensorProduct.tprod ℤ z = t} ↔
      ∀ ℓ, labelEquiv C x ℓ ≠ 0 → ∑ i, deg (ℓ i) = d := by
  constructor
  · intro hx ℓ hℓ
    by_contra hd
    refine hℓ ?_
    have hle : Submodule.span ℤ {t | ∃ (p : C → ℤ) (z : C → DualNumber ℤ),
        (∀ i, z i ∈ Submodule.span ℤ (LabelTensor.vec '' {b | deg b = p i})) ∧
          ∑ᶠ i, p i = d ∧ PiTensorProduct.tprod ℤ z = t} ≤
        LinearMap.ker (LabelTensor.evalAt ℓ) := Submodule.span_le.2 <| by
      rintro _ ⟨p, z, hz, hp, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LabelTensor.evalAt_tprod]
      by_contra h
      refine hd ?_
      rw [← hp, finsum_eq_sum_of_fintype]
      exact Finset.sum_congr rfl fun i hi =>
        (mem_span_vec_iff deg (p i) (z i)).1 (hz i) (ℓ i) (Finset.prod_ne_zero_iff.1 h i hi)
    exact hle hx
  · intro h
    rw [← LabelTensor.sum_evalAt_smul_pure x]
    refine Submodule.sum_mem _ fun ℓ _ => ?_
    by_cases hℓ : LabelTensor.evalAt ℓ x = 0
    · simp [hℓ]
    · refine Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨fun i => deg (ℓ i), fun i => LabelTensor.vec (ℓ i), fun i => ?_, ?_, rfl⟩)
      · exact Submodule.subset_span ⟨ℓ i, rfl, rfl⟩
      · rw [finsum_eq_sum_of_fintype]
        exact h ℓ hℓ

end FurtherTheory.CircleTheory
