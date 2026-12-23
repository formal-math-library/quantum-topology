import Canon.Lemmas.StandardForms.AnnularFiltration.Signed
import Canon.StandardForms.AnnularFiltration

/-!
# The graded map of the Khovanov differential on the annulus

Passing to the associated graded module of the annular filtration respects composition, and the
Khovanov differential has the same graded map as its part that preserves the annular grading.

## Main results

* `FurtherNotions.associatedGradedMap_comp`
* `FurtherNotions.associatedGradedMap_signedDifferential`
-/

open Diagram KhovanovB StandardForms.AnnularFiltration

namespace FurtherNotions

universe u

variable {R : Type u} [CommRing R] {A : AnnularPD}

/-- The graded map of a composite is the composite of the graded maps. -/
theorem associatedGradedMap_comp
    {d e : (EnhancedState A.toPD → R) →ₗ[R] (EnhancedState A.toPD → R)}
    (hd : ∀ m, ∀ f ∈ annularFiltration R A m, d f ∈ annularFiltration R A m)
    (he : ∀ m, ∀ f ∈ annularFiltration R A m, e f ∈ annularFiltration R A m) :
    associatedGradedMap R A (d ∘ₗ e) (fun m f hf => hd m _ (he m f hf)) =
      associatedGradedMap R A d hd ∘ₗ associatedGradedMap R A e he := by
  refine DirectSum.linearMap_ext R fun m => LinearMap.ext fun q => ?_
  induction q using Submodule.Quotient.induction_on with
  | H f =>
    simp only [associatedGradedMap, LinearMap.comp_apply, DirectSum.lmap_lof]
    rfl

/-- Maps that differ by a map lowering the filtration have the same graded map. -/
theorem associatedGradedMap_congr
    {d e : (EnhancedState A.toPD → R) →ₗ[R] (EnhancedState A.toPD → R)}
    (hd : ∀ m, ∀ f ∈ annularFiltration R A m, d f ∈ annularFiltration R A m)
    (he : ∀ m, ∀ f ∈ annularFiltration R A m, e f ∈ annularFiltration R A m)
    (h : ∀ m, ∀ f ∈ annularFiltration R A m, d f - e f ∈ annularFiltration R A (m - 1)) :
    associatedGradedMap R A d hd = associatedGradedMap R A e he := by
  refine DirectSum.linearMap_ext R fun m => LinearMap.ext fun q => ?_
  induction q using Submodule.Quotient.induction_on with
  | H f =>
    simp only [associatedGradedMap, LinearMap.comp_apply, DirectSum.lmap_lof]
    exact congrArg _ ((Submodule.Quotient.eq _).2 (h m f.1 f.2))

/-- What the Khovanov differential does beyond its part that preserves the annular grading lowers
the filtration. -/
theorem signedDifferential_sub_mem (σ : A.toPD.State → A.toPD.Crossing → ℤ) (m : ℤ)
    (f : EnhancedState A.toPD → R) (hf : f ∈ annularFiltration R A m) :
    signedDifferential R A.toPD σ f - signedAnnularDifferential R A σ f ∈
      annularFiltration R A (m - 1) := by
  have hd : ∀ y, signedDifferential R A.toPD σ f y =
      ∑ x, f x * signedDifferential R A.toPD σ (Pi.single x 1) y := fun y => by
    simp only [signedDifferential, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
    rfl
  refine (mem_annularFiltration_iff A).2 fun y hy => ?_
  rw [Pi.sub_apply, hd, signedAnnularDifferential, Matrix.vecMulLinear_apply, Matrix.vecMul,
    dotProduct, ← Finset.sum_sub_distrib] at hy
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  rw [← mul_sub, Matrix.of_apply] at hx
  have hfx := (mem_annularFiltration_iff A).1 hf x (left_ne_zero_of_mul hx)
  have hxy := right_ne_zero_of_mul hx
  split_ifs at hxy with h
  · exact absurd (sub_self _) hxy
  · rw [sub_zero] at hxy
    have := (mem_annularFiltration_iff A).1 (signedDifferential_mem R A σ (kDegree A x)
      (Pi.single x 1) ((mem_annularFiltration_iff A).2 fun z hz => by
        rw [Pi.single_apply] at hz
        split_ifs at hz with hzx
        · rw [hzx]
        · exact absurd rfl hz)) y hxy
    omega

/-- The part of the Khovanov differential that preserves the annular grading keeps the
filtration. -/
theorem signedAnnularDifferential_mem (σ : A.toPD.State → A.toPD.Crossing → ℤ) (m : ℤ)
    (f : EnhancedState A.toPD → R) (hf : f ∈ annularFiltration R A m) :
    signedAnnularDifferential R A σ f ∈ annularFiltration R A m := by
  have h := sub_mem (signedDifferential_mem R A σ m f hf)
    (monotone_annularFiltration A (sub_le_self m zero_le_one)
      (signedDifferential_sub_mem σ m f hf))
  rwa [sub_sub_cancel] at h

/-- **The graded map of the Khovanov differential** is that of its part that preserves the annular
grading. -/
theorem associatedGradedMap_signedDifferential (σ : A.toPD.State → A.toPD.Crossing → ℤ) :
    associatedGradedMap R A (signedDifferential R A.toPD σ) (signedDifferential_mem R A σ) =
      associatedGradedMap R A (signedAnnularDifferential R A σ)
        (signedAnnularDifferential_mem σ) :=
  associatedGradedMap_congr _ _ (signedDifferential_sub_mem σ)

end FurtherNotions
