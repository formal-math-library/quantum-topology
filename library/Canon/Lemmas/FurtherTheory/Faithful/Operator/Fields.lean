/-
Smooth vector fields that represent one-forms, and horizontal lifts.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.SmoothField
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.FieldDerivative

/-!
# Representing fields and horizontal lifts

A smooth non-degenerate bilinear form on the tangent spaces of a manifold represents every smooth
one-form by a smooth vector field.  A smooth vector field on the base of a submersion with a
connection form has a smooth horizontal lift.

## Main results

* `FurtherTheory.Faithful.exists_representingField`
* `FurtherTheory.Faithful.exists_horizontalField`
-/

open Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth non-degenerate bilinear form represents every smooth one-form by a smooth vector
field. -/
theorem exists_representingField [T2Space M]
    {B : Π m : M, TangentSpace I m →L[ℝ] TangentSpace I m →L[ℝ] ℝ}
    (hB : ∀ Z Z' : Π m : M, TangentSpace I m,
      ContMDiff I I.tangent ∞ (fun m => (⟨m, Z m⟩ : TangentBundle I M)) →
      ContMDiff I I.tangent ∞ (fun m => (⟨m, Z' m⟩ : TangentBundle I M)) →
        ContMDiff I 𝓘(ℝ) ∞ fun m => B m (Z m) (Z' m))
    (hnd : ∀ m v, (∀ w, B m v w = 0) → v = 0) {α : Π m : M, TangentSpace I m →L[ℝ] ℝ}
    (hα : ∀ Z : Π m : M, TangentSpace I m,
      ContMDiff I I.tangent ∞ (fun m => (⟨m, Z m⟩ : TangentBundle I M)) →
        ContMDiff I 𝓘(ℝ) ∞ fun m => α m (Z m)) :
    ∃ X : Π m : M, TangentSpace I m,
      ContMDiff I I.tangent ∞ (fun m => (⟨m, X m⟩ : TangentBundle I M)) ∧
        ∀ m v, B m (X m) v = α m v := by
  have hex : ∀ m, ∃ X : TangentSpace I m, ∀ v, B m X v = α m v := fun m => by
    let L : E →ₗ[ℝ] Dual ℝ E :=
      { toFun := fun v => (show E →L[ℝ] ℝ from B m v).toLinearMap
        map_add' := fun v w => by
          ext u; exact congrArg (fun T : E →L[ℝ] ℝ => T u) (map_add (B m) v w)
        map_smul' := fun a v => by
          ext u; exact congrArg (fun T : E →L[ℝ] ℝ => T u) (map_smul (B m) a v) }
    have hL : Function.Injective L := (injective_iff_map_eq_zero _).2 fun v hv =>
      hnd m v fun w => LinearMap.congr_fun hv w
    obtain ⟨X, hX⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm).1 hL (show E →L[ℝ] ℝ from α m).toLinearMap
    exact ⟨X, fun v => LinearMap.congr_fun hX v⟩
  choose X hX using hex
  refine ⟨X, fun m₀ => ?_, hX⟩
  let b := finBasis ℝ E
  choose Z hZ hZb using fun a => exists_contMDiff_vectorField_eq (I := I) (x := m₀) (b a)
  refine contMDiffAt_field_of_forms
    (α := fun a m => (show E →L[ℝ] E →L[ℝ] ℝ from B m).flip (Z a m))
    (fun a Z' hZ' => hB _ _ hZ' (hZ a)) (fun a => ((hα _ (hZ a)).congr fun m => hX m _).contMDiffAt)
    fun v hv => hnd m₀ v fun w => ?_
  have h : (show E →L[ℝ] ℝ from B m₀ v).toLinearMap = 0 := b.ext fun a => by
    have h1 : (show E →L[ℝ] ℝ from B m₀ v) (Z a m₀) = 0 := hv a
    rwa [hZb] at h1
  exact LinearMap.congr_fun h w

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Type*}
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {P : Type*} [TopologicalSpace P]
  [ChartedSpace K P] [IsManifold J ∞ P]

omit [FiniteDimensional ℝ E] in
/-- A smooth vector field on the base of a submersion with a connection form has a smooth
horizontal lift.  The base has finitely many smooth functions whose differentials have no common
zero vector. -/
theorem exists_horizontalField [T2Space P] {π : P → M} (hπ : ContMDiff J I ∞ π)
    {θ : Π p : P, TangentSpace J p →L[ℝ] ℝ}
    (hθ : ∀ Z : Π p : P, TangentSpace J p,
      ContMDiff J J.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle J P)) →
        ContMDiff J 𝓘(ℝ) ∞ fun p => θ p (Z p))
    (hker : ∀ p v, mfderiv J I π p v = 0 → θ p v = 0 → v = 0)
    (hex : ∀ p X, ∃ v, mfderiv J I π p v = X ∧ θ p v = 0)
    {κ : Type*} [Fintype κ] {h : κ → M → ℝ} (hh : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (h i))
    (hinj : ∀ m (v : TangentSpace I m), (∀ i, mfderiv I 𝓘(ℝ) (h i) m v = 0) → v = 0)
    {Z : Π m : M, TangentSpace I m}
    (hZ : ContMDiff I I.tangent ∞ fun m => (⟨m, Z m⟩ : TangentBundle I M)) :
    ∃ W : Π p : P, TangentSpace J p,
      ContMDiff J J.tangent ∞ (fun p => (⟨p, W p⟩ : TangentBundle J P)) ∧
        ∀ p, mfderiv J I π p (W p) = Z (π p) ∧ θ p (W p) = 0 := by
  choose W hW using fun p => hex p (Z (π p))
  refine ⟨W, fun p₀ => ?_, hW⟩
  have hcomp : ∀ i p v, mfderiv J 𝓘(ℝ) (fun p => h i (π p)) p v =
      mfderiv I 𝓘(ℝ) (h i) (π p) (mfderiv J I π p v) := fun i p v =>
    congrArg (fun T : F →L[ℝ] ℝ => T v) (mfderiv_comp p ((hh i).mdifferentiableAt (by simp))
      (hπ.mdifferentiableAt (by simp)))
  refine contMDiffAt_field_of_forms (ι := Option κ)
    (α := fun o p => o.elim (θ p) fun i => mfderiv J 𝓘(ℝ) (fun p => h i (π p)) p)
    (fun o Z' hZ' => ?_) (fun o => ?_) fun v hv => hker p₀ v (hinj _ _ fun i => ?_) (hv none)
  · cases o with
    | none => exact hθ _ hZ'
    | some i => exact contMDiff_mfderiv_apply ((hh i).comp hπ) hZ'
  · cases o with
    | none => exact contMDiffAt_const.congr_of_eventuallyEq (.of_forall fun p => (hW p).2)
    | some i =>
      refine ((contMDiff_mfderiv_apply (hh i) hZ).comp hπ).contMDiffAt.congr_of_eventuallyEq
        (.of_forall fun p => ?_)
      exact (hcomp i p _).trans (congrArg _ (hW p).1)
  · exact (hcomp i p₀ v).symm.trans (hv (some i))

end FurtherTheory.Faithful

end
