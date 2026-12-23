/-
Points of the front boundary given by points of space.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Map

/-!
# Maps to the front boundary that are given in space

A smooth map to space whose values are outside the feet gives a smooth map to the front boundary.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Region.point R x₀ p`: the point of the front boundary given by the
  point `p` of space.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.isLocalDiffeomorphAt_point`: it is a local diffeomorphism
  outside the feet.
-/

open Set Function Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Region

variable {R : Region} {x₀ : R.Front} {p q : Space}

open Classical in
variable (R x₀) in
/-- The point of the front boundary given by a point `p` of space outside the feet.  For the other
points of space the value is `x₀`. -/
def point (p : Space) : R.Front :=
  if h : p ∈ R.outside then R.toFront ⟨p, h⟩ else x₀

/-- Outside the feet the point of the front boundary is the class of the point of space. -/
theorem point_of_mem (hp : p ∈ R.outside) : R.point x₀ p = R.toFront ⟨p, hp⟩ :=
  dif_pos hp

/-- For a point given outside the feet the point of the front boundary is its class. -/
theorem point_coe (p : R.outside) : R.point x₀ p = R.toFront p :=
  dif_pos p.2

/-- Two points outside the feet give the same point of the front boundary exactly when they are
identified. -/
theorem point_eq_point_iff (hp : p ∈ R.outside) (hq : q ∈ R.outside) :
    R.point x₀ p = R.point x₀ q ↔ R.Rel p q := by
  rw [point_of_mem hp, point_of_mem hq, toFront_eq_toFront_iff]

/-- A point outside the feet lies in the drawing of `A` exactly when it gives a point of `A`. -/
theorem mem_trace_iff_point {A : Set R.Front} (hp : p ∈ R.outside) :
    p ∈ R.trace A ↔ R.point x₀ p ∈ A := by
  rw [point_of_mem hp]
  exact coe_mem_trace_iff (p := ⟨p, hp⟩)

/-- Outside the feet the map from space to the front boundary is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_point (hp : p ∈ R.outside) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (R.point x₀) p :=
  Manifold.isLocalDiffeomorphAt_of_comp_right (j := Subtype.val) (w := (⟨p, hp⟩ : R.outside))
    (Manifold.isLocalDiffeomorph_subtype_val _ _) <| by
      rw [show R.point x₀ ∘ Subtype.val = R.toFront from funext point_coe]
      exact isLocalDiffeomorph_toFront _

/-- Outside the feet the map from space to the front boundary is smooth. -/
theorem contMDiffAt_point (hp : p ∈ R.outside) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (R.point x₀) p :=
  (isLocalDiffeomorphAt_point hp).contMDiffAt

/-- Outside the feet the map from space to the front boundary has injective differentials. -/
theorem injective_mfderiv_point (hp : p ∈ R.outside) :
    Injective (mfderiv (𝓡 3) (𝓡 3) (R.point x₀) p) :=
  ((isLocalDiffeomorphAt_point hp).mfderivToContinuousLinearEquiv (by simp)).injective

end FurtherNotions.RelativeHandlebody.Region

end
