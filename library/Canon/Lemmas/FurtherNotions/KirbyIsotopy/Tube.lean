/-
The tubes of the 1-handles in the front boundary, and the distance from the centre of the foot.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.FrontPages
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Point

/-!
# The tubes of the 1-handles

The tube of a 1-handle in the front boundary is parametrised by the collar of its foot `false`.  The
distance from the centre of the foot is a smooth function on the union of all tubes.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Region.collar R φ`: the collar of the foot `false`.
* `FurtherNotions.RelativeHandlebody.Region.tube R x₀ φ`: the parametrisation of the tube.
* `FurtherNotions.RelativeHandlebody.Region.radius R`: the distance from the centre.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.isLocalDiffeomorphAt_tube`,
  `FurtherNotions.RelativeHandlebody.Region.injOn_tube`.
* `FurtherNotions.RelativeHandlebody.Region.contMDiffAt_radius`.
-/

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Region

variable {R : Region} {x₀ : R.Front} {φ ψ : AttachingMap} {v w : Space}

variable (R φ) in
/-- The collar of the foot `φ false`: the coordinates of the points of the tube of `φ`. -/
def collar : Set Space :=
  {v | v ∈ shell ∧ φ false v ∈ R.outside}

variable (R x₀ φ v) in
/-- The point of the tube of the handle `φ` with the coordinates `v`. -/
def tube : R.Front :=
  R.point x₀ (φ false v)

/-- The collar of a foot is open. -/
theorem isOpen_collar (hφ : φ ∈ R.feet) : IsOpen (R.collar φ) :=
  isOpen_shell.inter (R.outside.isOpen.preimage (R.isFeet.contDiff φ hφ false).continuous)

/-- The parametrisation of the tube of a handle is a local diffeomorphism on the collar. -/
theorem isLocalDiffeomorphAt_tube (hφ : φ ∈ R.feet) (hv : v ∈ R.collar φ) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (R.tube x₀ φ) v := by
  have hc := R.isFeet.contDiff φ hφ false
  have hdet := R.det_ne_zero hφ false (mem_closedBall_of_mem_shell hv.1)
  have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ false) v :=
    Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (Eventually.of_forall fun _ => hc.contDiffAt)
      (hc.differentiable (by simp) v).hasFDerivAt <| by
        rw [← ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hdet]
        exact ((fderiv ℝ (φ false) v).toContinuousLinearEquivOfDetNeZero hdet).bijective
  exact h1.comp (𝓡 3) R.Front (isLocalDiffeomorphAt_point hv.2)

/-- The parametrisation of the tube of a handle is injective on the collar. -/
theorem injOn_tube (hφ : φ ∈ R.feet) : InjOn (R.tube x₀ φ) (R.collar φ) := by
  intro v hv w hw h
  obtain h | ⟨ψ, hψ, b, u, hu, h1, h2⟩ := (point_eq_point_iff hv.2 hw.2).1 h
  · exact (R.isFeet.injective φ hφ φ hφ _ _ v (mem_closedBall_of_mem_shell hv.1) w
      (mem_closedBall_of_mem_shell hw.1) h).2.2
  · have h3 := (R.isFeet.injective φ hφ ψ hψ _ _ v (mem_closedBall_of_mem_shell hv.1) u
      (mem_closedBall_of_mem_shell hu) h1).2.1
    have h4 := (R.isFeet.injective φ hφ ψ hψ _ _ w (mem_closedBall_of_mem_shell hw.1) _
      (mem_closedBall_of_mem_shell (invert_mem_shell hu)) h2).2.1
    simp [← h3] at h4

/-- The tubes of different handles are disjoint. -/
theorem eq_of_tube_eq (hφ : φ ∈ R.feet) (hψ : ψ ∈ R.feet) (hv : v ∈ R.collar φ)
    (hw : w ∈ R.collar ψ) (h : R.tube x₀ φ v = R.tube x₀ ψ w) : φ = ψ := by
  obtain h | ⟨χ, hχ, b, u, hu, h1, h2⟩ := (point_eq_point_iff hv.2 hw.2).1 h
  · exact (R.isFeet.injective φ hφ ψ hψ _ _ v (mem_closedBall_of_mem_shell hv.1) w
      (mem_closedBall_of_mem_shell hw.1) h).1
  · exact (R.isFeet.injective φ hφ χ hχ _ _ v (mem_closedBall_of_mem_shell hv.1) u
      (mem_closedBall_of_mem_shell hu) h1).1.trans (R.isFeet.injective ψ hψ χ hχ _ _ w
        (mem_closedBall_of_mem_shell hw.1) _ (mem_closedBall_of_mem_shell (invert_mem_shell hu))
        h2).1.symm

/-- A point of the foot `false` reads as a point `x` of the front boundary exactly when it lies
outside the small balls and its point of the tube is `x`. -/
theorem mem_trace_singleton_iff {x : R.Front} :
    φ false v ∈ R.trace {x} ↔ φ false v ∈ R.outside ∧ R.tube x₀ φ v = x := by
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h, (point_of_mem h).trans h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, (point_of_mem h).symm.trans h'⟩

/-- The point of a tube with the coordinates `v` lies on the page of radius `‖v‖`. -/
theorem tube_mem_pages (hφ : φ ∈ R.feet) (hv : v ∈ R.collar φ) : R.tube x₀ φ v ∈ R.pages {‖v‖} :=
  ⟨φ, hφ, v, rfl, ⟨_, hv.2⟩, (point_of_mem hv.2).symm, Or.inl rfl⟩

/-! ### The distance from the centre -/

variable (R) in
/-- The distance of a point in the tube of a handle from the centre of the foot `false`. -/
def radius (x : R.Front) : ℝ :=
  sSup {r | r ∈ Ioo (1 / 2 : ℝ) 2 ∧ x ∈ R.pages {r}}

/-- The points of the page of radius `r` have the distance `r` from the centre. -/
theorem radius_eq {x : R.Front} {r : ℝ} (hr : r ∈ Ioo (1 / 2 : ℝ) 2) (hx : x ∈ R.pages {r}) :
    R.radius x = r := by
  have e : {r | r ∈ Ioo (1 / 2 : ℝ) 2 ∧ x ∈ R.pages {r}} = {r} := by
    refine Subset.antisymm (fun r' h => ?_) (singleton_subset_iff.2 ⟨hr, hx⟩)
    by_contra hne
    exact disjoint_left.1 (disjoint_pages (singleton_subset_iff.2 h.1) (singleton_subset_iff.2 hr)
      (disjoint_singleton.2 hne)) h.2 hx
  rw [radius, e, csSup_singleton]

/-- The point of a tube with the coordinates `v` has the distance `‖v‖` from the centre. -/
theorem radius_tube (hφ : φ ∈ R.feet) (hv : v ∈ R.collar φ) : R.radius (R.tube x₀ φ v) = ‖v‖ :=
  radius_eq hv.1 (tube_mem_pages hφ hv)

/-- The distance from the centre is smooth on the tubes. -/
theorem contMDiffAt_radius (hφ : φ ∈ R.feet) (hv : v ∈ R.collar φ) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ R.radius (R.tube x₀ φ v) := by
  have h := isLocalDiffeomorphAt_tube (x₀ := x₀) hφ hv
  have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (R.radius ∘ R.tube x₀ φ) v := by
    refine (contDiffAt_norm ℝ (ne_zero_of_mem_shell hv.1)).contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_collar hφ).mem_nhds hv] with w hw
    exact radius_tube hφ hw
  exact h.contMDiffAt_comp_iff.1 h1

end FurtherNotions.RelativeHandlebody.Region

end
