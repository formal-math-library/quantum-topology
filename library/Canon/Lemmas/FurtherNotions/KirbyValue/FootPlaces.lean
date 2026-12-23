/-
The places of all legs of a coupon in a foot.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Exists
import Canon.Lemmas.FurtherNotions.KirbyValue.ShellStep

/-!
# The legs of a coupon

The coupon in a foot of a 1-handle has the legs of the framed link on one side, and on the other
side at most the leg to the bottom or to the top of the cube.

## Main definitions

* `FurtherNotions.RelativeHandlebody.OneHandlebody.outerPlaces`: the place of the outer leg.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.footPlaces`: the places on both sides.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.outerBoundary`: the boundary with the outer leg.
-/

open Set Function Metric RibbonGraphB

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody

variable {s t : ℕ} (V : OneHandlebody s t) {n : ℕ} (g : Fin n → ℝ × ℝ → V.region.Front)
  (φ : AttachingMap) (e top : Bool)

/-- The place of the outer leg at the coupon of the foot `φ e`, if there is one. -/
def outerPlaces : Set (ℝ × Bool) :=
  {x | x = (1 / 2, true) ∧ ∃ l : OuterLeg s t, ((V.legFoot l).1.1, (V.legFoot l).2) = (φ, e)}

/-- The places of the legs at the upper (`d = true`) and the lower side of the coupon in the foot
`φ e`, when the link crosses the sphere of radius `r` on the side `top` and the outer leg is on the
other side. -/
def footPlaces (r : ℝ) (d : Bool) : Set (ℝ × Bool) :=
  if d = top then V.legPlaces g φ e top r else V.outerPlaces φ e

/-- The boundary with the outer leg at the coupon of the foot `φ e`, if there is one. -/
def outerBoundary {C : Type*} (X : C) : Boundary C where
  pts := (fun x => ((1 / 2, x.1), (1, 0), X, x.2)) '' V.outerPlaces φ e
  finite := ((finite_singleton (1 / 2, true)).subset fun _ hx => hx.1).image _
  mem_openSquare := by
    rintro _ ⟨_, ⟨rfl, -⟩, rfl⟩
    exact ⟨by norm_num, by norm_num⟩
  framing_ne_zero := by
    rintro _ ⟨_, -, rfl⟩
    simp
  position_injective := by
    rintro _ ⟨_, ⟨rfl, -⟩, rfl⟩ _ ⟨_, ⟨rfl, -⟩, rfl⟩ -
    rfl

end FurtherNotions.RelativeHandlebody.OneHandlebody

end
