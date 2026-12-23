/-
The boxes along a component over which another one slides.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.Ends
import Canon.Lemmas.FurtherNotions.KirbyCable.SlidFrames
import Canon.Lemmas.FurtherNotions.KirbySlide.SlidePicture
import Canon.Lemmas.FurtherNotions.KirbyValue.FrameFigure
import Canon.Lemmas.FurtherNotions.KirbyValue.ShellStep

/-!
# Boxes along a component over which another one slides

The component over which another one slides runs through the feet of handles and through the box of
the slide.  Between them long boxes lie along it, which also contain its parallel.

## Main definitions

* `FurtherNotions.KirbyCable.CouponSide`: the sides of the coupons at which there are legs.
* `FurtherNotions.KirbyCable.sideChart`: coordinates at such a side.
* `FurtherNotions.KirbyCable.IsLongBoxes`: the boxes between the coupons.
-/

open Set RibbonGraphB Skein
open FurtherNotions.RelativeHandlebody FurtherNotions.KirbySlide
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide

variable {s t : ℕ} {V : OneHandlebody s t} (S : V.StraightSlide)

/-- The bands before the slide. -/
abbrev before : Fin (S.count + 2) → ℝ × ℝ → V.region.Front :=
  slideBands S slideCurves

/-- The bands after the slide. -/
abbrev after : Fin (S.count + 2) → ℝ × ℝ → V.region.Front :=
  slideBands S slidCurves

/-- The radii of the cut. -/
abbrev radii : AttachingMap → Bool → ℝ :=
  cutRadius fun _ => S.radius

/-- The box of the picture. -/
def box : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  toCube V.height ∘ slidePoint S.centre S.scale

end FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide

namespace FurtherNotions.KirbyCable

variable {s t : ℕ} {V : OneHandlebody s t} (S : V.StraightSlide)

/-- The sides of the coupons of a picture at which there are legs: one side of every coupon in a
foot, and the lower and the upper side of the coupon in the box. -/
abbrev CouponSide : Type :=
  (AttachingMap × Bool) ⊕ Bool

/-- The legs lie above the coupon. -/
def sideUp (V : OneHandlebody s t) : CouponSide → Bool
  | .inl x => V.legSide x.1
  | .inr top => top

/-- The coordinates of the cube at a side of a coupon, in which the legs are vertical.  The foot
`φ e` has the scale `r φ e`, and its coordinates reach from the radius `a φ e` to `b φ e`. -/
def sideChart (r a b : AttachingMap → Bool → ℝ) : CouponSide → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  | .inl x, q => toCube V.height (x.1 x.2 0 +
      r x.1 x.2 • shellBox (V.legSide x.1) (a x.1 x.2) (b x.1 x.2) q)
  | .inr top, q => S.box (q.1, q.2.1, (q.2.2 + 2 * level top) / 3)

/-- **Boxes along the component over which another one slides.**  Every box runs from a coupon to
the next one.  The component runs through it upwards over the place `3 / 4`, and its parallel runs
downwards over the place `1 / 4`. -/
structure IsLongBoxes {κ : Type} (r a b : AttachingMap → Bool → ℝ) (side : κ × Bool → CouponSide)
    (y η : κ × Bool → ℝ) (ε : CouponSide → ℝ) (Ψ : κ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  isCubes : IsCubes Ψ
  mem_cut : ∀ k, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Ψ k q ∈ toCube V.height '' V.cut S.radii
  mem_feet : ∀ x φ e, side x = .inl (φ, e) → φ ∈ V.region.feet
  eq_not : ∀ x top, side x = .inr top → top = !x.2 ∧ y x = 3 / 4 ∧ η x = 1 / 2
  width_pos : ∀ x, 0 < η x
  range_subset : ∀ x φ e, side x = .inl (φ, e) →
    endRange (xor x.2 (V.legSide φ)) (y x) (η x) ⊆ Ioo (1 / 4) (3 / 4)
  thickness_mem : ∀ x, ε x ∈ Ioc (0 : ℝ) 1
  eq_end : ∀ x, ∀ q ∈ endPart x.2, Ψ x.1 =ᶠ[𝓝 q]
    sideChart S r a b (side x) ∘ endMap x.2 (sideUp V (side x)) (y x) (η x) (ε (side x))
  exists_foot : ∀ k, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ φ ∈ V.region.feet, ∀ e v, ‖v‖ ≤ b φ e →
    toCube V.height (φ e v) = Ψ k q → ∃ d, q ∈ endPart d ∧ side (k, d) = .inl (φ, e)
  exists_box : ∀ k, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Ψ k q ∈ S.box '' Icc 0 1 →
    ∃ d, q ∈ endPart d ∧ side (k, d) = .inr (!d)
  core_eq : ∀ k, {z | z ∈ frameFigure V.height () (V.region.IsFrame id (S.parallel 0 1)) ∧
      z.1 ∈ Ψ k '' Icc 0 1} = {z | ∃ x ∈ Icc (0 : ℝ) 1, ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ γ : ℝ,
        z = (Ψ k (1 / 2, 3 / 4, x), fderiv ℝ (Ψ k) (1 / 2, 3 / 4, x) (0, 0, α),
          fderiv ℝ (Ψ k) (1 / 2, 3 / 4, x) (β, 0, γ), ())}
  parallel_eq : ∀ k, {z | z ∈ frameFigure V.height () (V.region.IsFrame id
      (S.parallel (1 / 2) (-1))) ∧ z.1 ∈ Ψ k '' Icc 0 1} = {z | ∃ x ∈ Icc (0 : ℝ) 1,
        ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ γ : ℝ,
        z = (Ψ k (1 / 2, 1 / 4, x), fderiv ℝ (Ψ k) (1 / 2, 1 / 4, x) (0, 0, -α),
          fderiv ℝ (Ψ k) (1 / 2, 1 / 4, x) (β, 0, γ), ())}
  beside_notMem : ∀ k p τ ν, V.region.IsFrame id S.beside p τ ν → toCube V.height p ∉ Ψ k '' Icc 0 1
  exists_mem : ∀ p τ ν, (V.region.IsFrame id (S.parallel 0 1) p τ ν ∨
      V.region.IsFrame id (S.parallel (1 / 2) (-1)) p τ ν) →
    (∀ φ ∈ V.region.feet, ∀ e v, ‖v‖ ≤ b φ e → φ e v ≠ p) → toCube V.height p ∉ S.box '' Icc 0 1 →
      ∃ k, toCube V.height p ∈ Ψ k '' Icc 0 1
  legPlaces_core : ∀ φ ∈ V.region.feet, ∀ e,
    ∀ R ∈ Icc (S.radii φ e) (b φ e),
      V.legPlaces (S.parallel 0 1) φ e (V.legSide φ) R =
        {z | ∃ x, side x = .inl (φ, e) ∧ z = (y x, xor x.2 (V.legSide φ))}
  legPlaces_parallel : ∀ φ ∈ V.region.feet, ∀ e,
    ∀ R ∈ Icc (S.radii φ e) (b φ e),
      V.legPlaces (S.parallel (1 / 2) (-1)) φ e (V.legSide φ) R =
        {z | ∃ x, side x = .inl (φ, e) ∧
          z = (y x - outward (xor x.2 (V.legSide φ)) * (η x / 2), !xor x.2 (V.legSide φ))}
  exists_box_side : ∀ d, ∃ k, side (k, d) = .inr (!d)

end FurtherNotions.KirbyCable

end
