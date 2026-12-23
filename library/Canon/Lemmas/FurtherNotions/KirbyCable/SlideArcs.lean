/-
The arcs of a component between the coupons of a picture.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.LongBoxes
import Canon.Lemmas.FurtherNotions.KirbyCable.SlideCrossings

/-!
# The arcs between the coupons

A component over which another one slides is divided into arcs by the box of the slide and by the
spheres of the cut.  Near its ends the tube round an arc has the coordinates of the coupons there.

## Main definitions

* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings.endChart`: the coordinates
  near the ends of the arcs.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings.IsArcs`: parameters along the
  arcs that fit to these coordinates.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings.IsThin`: thin boxes along the
  arcs.
-/

open Set Function Filter Topology RibbonGraphB FurtherNotions.KirbySlide FurtherNotions.KirbyCable
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyCable

/-- The heights near the end `e` of a box, a little beyond the part in the chart of the coupon. -/
def endHeights (e : Bool) : Set ℝ :=
  if e then Icc (331 / 500) 1 else Icc 0 (169 / 500)

/-- The scale of the depth of the tube at a side of a coupon. -/
def depthScale : CouponSide → ℝ
  | .inl _ => 1 / 4
  | .inr _ => 1

end FurtherNotions.KirbyCable

namespace FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide

variable {s t : ℕ} {V : OneHandlebody s t} {S : V.StraightSlide}

variable (S) in
/-- The radii `a` and `b` are larger than those of the cut by less than `δ`. -/
def IsNear (δ : ℝ) (a b : AttachingMap → Bool → ℝ) : Prop :=
  ∀ φ ∈ V.region.feet, ∀ e, cutRadius (fun _ => S.radius) φ e < a φ e ∧ a φ e < b φ e ∧
    b φ e < cutRadius (fun _ => S.radius) φ e + δ

namespace Crossings

variable (C : S.Crossings)

/-- The sides of the coupons at the ends of the arcs. -/
def side : Fin (C.count + 1) × Bool → CouponSide
  | (k, false) => Fin.cases (.inr true) (fun i => .inl (C.handle i, C.foot i)) k
  | (k, true) => Fin.lastCases (.inr false) (fun i => .inl (C.handle i, !C.foot i)) k

/-- The places of the core at the ends of the arcs. -/
def endPlace : Fin (C.count + 1) × Bool → ℝ
  | (k, false) => Fin.cases (3 / 4) C.place k
  | (k, true) => Fin.lastCases (3 / 4) (fun i => 1 - C.place i) k

/-- The widths of the tube at the ends of the arcs. -/
def endWidth : Fin (C.count + 1) × Bool → ℝ
  | (k, false) => Fin.cases (1 / 2) (fun i => |C.width i|) k
  | (k, true) => Fin.lastCases (1 / 2) (fun i => |C.width i|) k

/-- The parameter at which the parallel at the place `y` crosses the sphere. -/
def crossing (i : Fin C.count) (y : ℝ) : ℝ :=
  invFunOn (fun x => C.dist i (0, y, x)) (Ioo (C.lower i) (C.upper i))
    (cutRadius (fun _ => S.radius) (C.handle i) (C.foot i))

/-- The parameters near the ends of the arcs. -/
def range : Fin (C.count + 1) × Bool → ℝ → Set ℝ
  | (k, false), y => Fin.cases (Ioo 0 (63 / 500)) (fun i => Ioo (C.crossing i y) (C.upper i)) k
  | (k, true), y => Fin.lastCases (Ioo (437 / 500) 1) (fun i => Ioo (C.lower i) (C.crossing i y)) k

/-- The coordinates near the ends of the arcs. -/
def endChart (r a b : AttachingMap → Bool → ℝ) (x : Fin (C.count + 1) × Bool) (q : ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ :=
  sideChart S r a b (C.side x) (endMap x.2 (sideUp V (C.side x)) (C.endPlace x) (C.endWidth x)
    (depthScale (C.side x)) (q.1 + 1 / 2, q.2.1, q.2.2))

/-- **Parameters along the arcs**: the point of the box `k` with the coordinates `q` is the point of
the tube with the parameter `L k q`. -/
structure IsArcs (r a b : AttachingMap → Bool → ℝ) (L : Fin (C.count + 1) → ℝ × ℝ × ℝ → ℝ) :
    Prop where
  contDiff : ∀ k, ContDiff ℝ ∞ (L k)
  deriv_pos : ∀ k, ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1, 0 < fderiv ℝ (L k) (0, y, z) (0, 0, 1)
  mem_free : ∀ k, ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1, (0, y, L k (0, y, z)) ∈ S.free
  mem_range : ∀ x : Fin (C.count + 1) × Bool, ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ endHeights x.2,
    L x.1 (0, y, z) ∈ C.range x y
  eq_end : ∀ x : Fin (C.count + 1) × Bool,
    ∀ᶠ q in 𝓝ˢ ({(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1 ×ˢ endHeights x.2),
      toCube V.height (S.drawn (q.1, q.2.1, L x.1 q)) = C.endChart r a b x q

variable {C} {r a b : AttachingMap → Bool → ℝ} {L : Fin (C.count + 1) → ℝ × ℝ × ℝ → ℝ}

variable (L) in
/-- Thin boxes along the arcs. -/
def thin (k : Fin (C.count + 1)) (ε : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (ε * (q.1 - 1 / 2), q.2.1, L k (ε * (q.1 - 1 / 2), q.2.1, q.2.2))

variable (C L) in
/-- The maps `Ψ` are boxes of thickness `ε` along the arcs. -/
structure IsThin (ε : ℝ) (Ψ : Fin (C.count + 1) → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  pos : 0 < ε
  le : ε ≤ 1
  isCubes : IsCubes Ψ
  mem_free : ∀ k, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, thin L k ε q ∈ S.free
  deriv_pos : ∀ k, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
    0 < fderiv ℝ (L k) (ε * (q.1 - 1 / 2), q.2.1, q.2.2) (0, 0, 1)
  eq : ∀ k, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Ψ k =ᶠ[𝓝 q] toCube V.height ∘ S.drawn ∘ thin L k ε

end Crossings

end FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide

end
