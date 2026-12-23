/-
Maps of bundles over isometries of orbifolds carry the covariant derivatives of one-forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapCurvature

/-!
# Maps of bundles over orbifolds and derivatives of one-forms

An isomorphism of bundles of quaternion algebras over an isometry of orbifolds carries the covariant
derivatives of one-forms along, up to the difference of the reference connections.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.forms_deriv_eq`
-/

open scoped Quaternion
open Set
open FurtherProofs.InstantonKnot (formMap)

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : X' → Matrix (Fin n) (Fin n) ℝ}
  {b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {x : X'}

/-- **The covariant derivatives of one-forms correspond** under maps of bundles. -/
theorem IsBundleMap.forms_deriv_eq (h : F'.IsBundleMap F j U B b)
    (hB : ∀ x ∈ j.source, B x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) (hx : x ∈ j.source)
    (hA : F.forms.IsDiffAt A (j x)) (i m : Fin n) :
    F'.forms.deriv i (fun y => formMap (B y) (U y).symm (A (j y))) x m =
      (U x).symm (∑ l, B x m l • ∑ k, B x i k • F.forms.deriv k A (j x) l) -
        ⁅b x i, formMap (B x) (U x).symm (A (j x)) m⁆ := by
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
  have h1 := h.isFibreMap_forms.eventuallyEq he.isFibreLift_forms hA
  obtain ⟨h3, h4, h5⟩ := he.apply_eq he.lift_mem_source (mem_insert _ _)
  have h6 : F.forms.cover.IsDiffAt (A ∘ proj) (e (lift x)) := by
    rw [he.apply_lift]
    exact hA.lift
  have h7 := he.isBundleMap.forms_deriv_eq (he.mem_specialOrthogonalGroup hB) he.lift_mem_source h6
    i m
  rw [h3, h4, h5, he.apply_lift, proj_lift, Function.comp_apply, proj_lift] at h7
  exact (congrArg (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => a m)
    (InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq h1 i)).trans h7

end FurtherProofs.Orbifold.QuaternionBundle
