/-
Maps of bundles over isometries of orbifolds carry curvatures and divergences.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Curvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Divergence

/-!
# Maps of bundles over isometries of orbifolds

Let an isomorphism of two bundles of quaternion algebras be given over an isometry of orbifolds.  It
carries the connections of one bundle to those of the other one, up to the difference of the
reference connections, and curvatures and divergences correspond.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.curvature_eq`: curvatures.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.divergence_eq`: covariant divergences.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.InstantonKnot (formMap)

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {j : OpenPartialHomeomorph X' X}
  {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {x : X'}

section Forms

variable {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {B : X' → Matrix (Fin n) (Fin n) ℝ}
  {b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} {W : Cover I' X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {C : Cover I' X' → Matrix (Fin n) (Fin n) ℝ} {c : Cover I' X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

omit [I.Boundaryless] in
/-- The matrices over a lift are rotations. -/
theorem IsBundleMapLift.mem_specialOrthogonalGroup
    (he : F'.IsBundleMapLift F j U B b x e W C c)
    (hB : ∀ x ∈ j.source, B x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) (y : Cover I' X')
    (hy : y ∈ e.source) : C y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [← derivMatrix_eq_of_isBundleMap he.isBundleMap hy]
  refine he.toIsLift.derivMatrix_mem (fun z hz hr => ?_) hy
  rw [derivMatrix_eq_of_isBundleMap he.isBundleMap hz, (he.apply_eq hz (.inr hr)).2.1]
  exact hB _ (he.proj_mem_source hz)

namespace IsBundleMap

variable (h : F'.IsBundleMap F j U B b)
  (hB : ∀ x ∈ j.source, B x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) (hx : x ∈ j.source)
include h hB hx

/-- **Divergences correspond.** -/
theorem divergence_eq (hA : F.forms.IsDiffAt A (j x)) :
    F'.divergence (fun y => formMap (B y) (U y).symm (A (j y))) x =
      (U x).symm (F.divergence A (j x)) - ∑ i, ⁅b x i, formMap (B x) (U x).symm (A (j x)) i⁆ := by
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
  have h1 := h.isFibreMap_forms.eventuallyEq he.isFibreLift_forms hA
  obtain ⟨h3, h4, h5⟩ := he.apply_eq he.lift_mem_source (mem_insert _ _)
  have h6 : F.forms.cover.IsDiffAt (A ∘ proj) (e (lift x)) := by
    rw [he.apply_lift]
    exact hA.lift
  have h7 := he.isBundleMap.divergence_eq (he.mem_specialOrthogonalGroup hB) he.lift_mem_source h6
  rw [h3, h4, h5, he.apply_lift, proj_lift, Function.comp_apply, proj_lift] at h7
  refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg
    (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => a i)
      (InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq h1 i)) h7

/-- **Curvatures correspond.** -/
theorem curvature_eq (hA : F.forms.IsDiffAt A (j x)) (i m : Fin n) :
    F'.curvature (fun y => formMap (B y) (U y).symm (A (j y)) + b y) i m x =
      (U x).symm (∑ k, ∑ l, (B x i k * B x m l) • F.curvature A k l (j x)) := by
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
  have h1 := h.isFibreMap_forms.eventuallyEq he.isFibreLift_forms hA
  have h2 := h.shift_eventuallyEq he
  obtain ⟨h3, h4, h5⟩ := he.apply_eq he.lift_mem_source (mem_insert _ _)
  have h6 : F.forms.cover.IsDiffAt (A ∘ proj) (e (lift x)) := by
    rw [he.apply_lift]
    exact hA.lift
  have h7 := he.isBundleMap.curvature_eq (he.mem_specialOrthogonalGroup hB) he.lift_mem_source h6 i m
  rw [h3, h4, he.apply_lift, proj_lift] at h7
  exact (InstantonKnot.QuaternionBundle.curvature_congr (h1.add h2) i m).trans h7

end IsBundleMap

end Forms

namespace IsBundleMap

variable {T : MetricFrame I X 4} {T' : MetricFrame I' X' 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {B : X' → Matrix (Fin 4) (Fin 4) ℝ}
  {b : X' → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (h : F'.IsBundleMap F j U B b)
  (hB : ∀ x ∈ j.source, B x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (hx : x ∈ j.source)
  {A : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hA : F.forms.IsDiffAt A (j x))
include h hB hx hA

/-- **Self-dual parts correspond.** -/
theorem selfDualCurvature_eq (i : Fin 3) :
    F'.selfDualCurvature (fun y => formMap (B y) (U y).symm (A (j y)) + b y) i x =
      (U x).symm (∑ k, PropertyP.selfDualTurn (B x) i k • F.selfDualCurvature A k (j x)) := by
  refine Eq.trans ?_ (congrArg (U x).symm (PropertyP.selfDual_rotated_eq (hB x hx)
    (F := fun p q => F.curvature A p q (j x)) (fun p q => F.curvature_swap A p q (j x)) i))
  simp only [selfDualCurvature, h.curvature_eq hB hx hA, PropertyP.selfDual, PropertyP.rotated,
    map_add]

/-- The densities of the energy correspond. -/
theorem energyDensity_eq :
    F'.energyDensity (fun y => formMap (B y) (U y).symm (A (j y)) + b y) x =
      F.energyDensity A (j x) :=
  InstantonKnot.QuaternionBundle.energyDensity_eq_of_curvature (F := F.onCover) (F' := F'.onCover)
    (hB x hx) (h.curvature_eq hB hx hA)

/-- The densities of the charge correspond. -/
theorem chargeDensity_eq :
    F'.chargeDensity (fun y => formMap (B y) (U y).symm (A (j y)) + b y) x =
      F.chargeDensity A (j x) :=
  InstantonKnot.QuaternionBundle.chargeDensity_eq_of_curvature (F := F.onCover) (F' := F'.onCover)
    (hB x hx) (h.curvature_eq hB hx hA)

end IsBundleMap

end FurtherProofs.Orbifold.QuaternionBundle
