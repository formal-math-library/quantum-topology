/-
Pictures of framed links in the front boundary of a relative handlebody.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Point
import Canon.Lemmas.RibbonGraph.Centred
import Canon.Lemmas.RibbonGraph.Surface.PlaneSquare
import Canon.Lemmas.Skein.BandGerm

/-!
# Pictures of framed links that run over 1-handles

The front boundary of a relative handlebody is cut along one sphere in the tube of every 1-handle.
A framed link that crosses these spheres radially, in the plane of the picture and with its framing
towards the viewer, becomes a ribbon graph in the cube: the ball inside each sphere is replaced by
a coupon, a square in the plane of the picture whose bases are arcs of the sphere.  The coupon of a
handle on the floor or on the ceiling has one more leg, which runs to the bottom or to the top of
the cube.

The sphere of radius `c φ` round the foot `φ false` of a handle is the sphere of radius `(c φ)⁻¹`
round the foot `φ true`.  More generally the pictures are defined for any two spheres round the feet
of a handle between which a part of its tube is hidden.

## Main definitions

* `FurtherNotions.RelativeHandlebody.toCube`: the coordinates of the cube.
* `FurtherNotions.RelativeHandlebody.Region.IsFrame`: points of the cores of a family of bands, with the
  velocity and the framing vector.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsCut`: radii of spheres along which the front
  boundary is cut.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsStraight`: a family of bands crosses these spheres
  radially.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.picture`: its picture.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsDrawn`: a ribbon graph in the cube is the picture.
-/

open Set Function Metric Topology TopologicalSpace Skein RibbonGraphB CategoryTheory
open Real (sin cos)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The coordinates of the cube in which pictures are drawn: the slab of height `h`, enlarged by `1`
below and above, is carried onto the open cube, and the viewer looks in the direction of the second
coordinate of space. -/
def toCube (h : ℝ) (p : Space) : ℝ × ℝ × ℝ :=
  (toUnitInterval (-p 1), toUnitInterval (p 0), (p 2 + 1) / (h + 2))

/-- Read through the map `f` of space, a core of the family of bands `g` passes the point `v` with
velocity `τ` and framing vector `ν`. -/
def Region.IsFrame (R : Region) (f : Space → Space) {n : ℕ} (g : Fin n → ℝ × ℝ → R.Front)
    (v τ ν : Space) : Prop :=
  ∃ (i : Fin n) (s : ℝ) (k : ℝ × ℝ → Space), ContDiffAt ℝ ∞ k (s, 0) ∧
    (∀ᶠ q in 𝓝 (s, 0), f (k q) ∈ R.trace {g i q}) ∧ k (s, 0) = v ∧
    fderiv ℝ k (s, 0) (1, 0) = τ ∧ fderiv ℝ k (s, 0) (0, 1) = ν

/-- The radii of the spheres when every handle `φ` is cut along one sphere, which has the radius
`c φ` round the foot `φ false`. -/
def cutRadius (c : AttachingMap → ℝ) (φ : AttachingMap) (e : Bool) : ℝ :=
  if e then (c φ)⁻¹ else c φ

/-- The radii of both spheres round the feet of a handle lie between `1 / 2` and `2`. -/
theorem cutRadius_mem {c : AttachingMap → ℝ} {φ : AttachingMap} (hc : c φ ∈ Ioo (1 / 2 : ℝ) 2)
    (e : Bool) : cutRadius c φ e ∈ Ioo (1 / 2 : ℝ) 2 := by
  cases e
  · exact hc
  · have h0 : 0 < c φ := by linarith [hc.1]
    exact ⟨by rw [one_div]; exact (inv_lt_inv₀ two_pos h0).2 hc.2,
      by rw [cutRadius, if_pos rfl, inv_lt_comm₀ h0 two_pos, ← one_div]; exact hc.1⟩

/-- The radii of the spheres round the two feet of a handle are inverse to each other. -/
theorem cutRadius_not (c : AttachingMap → ℝ) (φ : AttachingMap) (e : Bool) :
    cutRadius c φ (!e) = (cutRadius c φ e)⁻¹ := by
  cases e <;> simp [cutRadius]

/-- The reflection in the first coordinate for `e = true`, and the identity for `e = false`. -/
def mirror (e : Bool) (v : Space) : Space :=
  !₂[if e then -v 0 else v 0, v 1, v 2]

/-- The handle with attaching map `φ` is upright: its feet are round balls in space which are not
rotated, and the second one is reflected in the first coordinate. -/
def IsUpright (φ : AttachingMap) : Prop :=
  ∃ r > (0 : ℝ), ∀ e, ∀ v ∈ closedBall (0 : Space) 2, φ e v = φ e 0 + r • mirror e v

/-- The square of the coupon inside the sphere of radius `r`, in the coordinates of the ball.  Its
top and bottom base are the upper and the lower quarter of a great circle of this sphere. -/
def couponSquare (r : ℝ) (e : Bool) (q : ℝ × ℝ) : Space :=
  mirror e !₂[r * sin ((2 * q.1 - 1) * (π / 4)), 0,
    (2 * q.2 - 1) * (r * cos ((2 * q.1 - 1) * (π / 4)))]

namespace OneHandlebody

variable {s t : ℕ} (V : OneHandlebody s t) (ρ : AttachingMap → Bool → ℝ) {n : ℕ}
  (g : Fin n → ℝ × ℝ → V.region.Front)

/-- The spheres of radius `ρ φ e` round the feet `φ e` form a **cut** of the front boundary: they
lie in the collars of the feet, and no point lies outside both spheres of a handle. -/
structure IsCut : Prop where
  mem : ∀ φ ∈ V.region.feet, ∀ e, ρ φ e ∈ Ioo (1 / 2 : ℝ) 2
  one_le_mul : ∀ φ ∈ V.region.feet, 1 ≤ ρ φ false * ρ φ true

variable {V} in
/-- Every handle may be cut along one sphere. -/
theorem isCut_cutRadius {c : AttachingMap → ℝ}
    (hc : ∀ φ ∈ V.region.feet, c φ ∈ Ioo (1 / 2 : ℝ) 2) : V.IsCut (cutRadius c) where
  mem φ hφ e := cutRadius_mem (hc φ hφ) e
  one_le_mul φ hφ := by
    rw [← Bool.not_false, cutRadius_not, mul_inv_cancel₀]
    linarith [(cutRadius_mem (hc φ hφ) false).1]

/-- The family of bands `g` is **straight** at the cut `ρ`: near the spheres of the cut its cores
run radially in the plane of the picture, with framing vectors that point to the viewer. -/
structure IsStraight : Prop where
  isBandGerm : IsBandGerm (𝓡 3) g
  isCut : V.IsCut ρ
  exists_radial : ∃ δ > 0, ∀ φ ∈ V.region.feet, ∀ e v τ ν, |‖v‖ - ρ φ e| < δ →
    V.region.IsFrame (φ e) g v τ ν → v 1 = 0 ∧ |v 0| < |v 2| ∧ (∃ a : ℝ, τ = a • v) ∧
      ∃ b > (0 : ℝ), ∃ a : ℝ, ν = a • v - EuclideanSpace.single 1 b

/-- The points of the ribbons of the picture, with velocities and framing vectors, in the
coordinates of space. -/
inductive IsPicturePoint : Space → Space → Space → Prop
  /-- The part of the cores outside the spheres of the cut. -/
  | outside {p τ ν : Space} (h : V.region.IsFrame id g p τ ν)
      (hp : ∀ φ ∈ V.region.feet, ∀ e, p ∉ φ e '' ball 0 (ρ φ e)) : IsPicturePoint p τ ν
  /-- The legs from the bottom of the cube to the coupons of the handles on the floor. -/
  | floor {i : ℕ} (hi : i < s) {e : Bool} {z : ℝ} (hz : -1 ≤ z)
      (hz' : z ≤ -(ρ (standardFoot i 0) e / 8)) :
      IsPicturePoint (raise z (standardFoot i 0 e 0)) (EuclideanSpace.single 2 1)
        (EuclideanSpace.single 1 (-1))
  /-- The legs from the coupons of the handles on the ceiling to the top of the cube. -/
  | ceiling {i : ℕ} (hi : i < t) {e : Bool} {z : ℝ}
      (hz : ρ (standardFoot i V.height) e / 8 ≤ z) (hz' : z ≤ 1) :
      IsPicturePoint (raise z (standardFoot i V.height e 0)) (EuclideanSpace.single 2 1)
        (EuclideanSpace.single 1 (-1))

/-- The points where cores cross the sphere of the cut round the foot `φ e`, in its upper half for
`top = true` and in its lower half for `top = false`. -/
def legs (φ : AttachingMap) (e top : Bool) : Set Space :=
  {v | ‖v‖ = ρ φ e ∧ 0 < outward top * v 2 ∧ ∃ τ ν, V.region.IsFrame (φ e) g v τ ν}

open Classical in
/-- The number of ribbons of the picture at a base of the coupon in the foot `φ e`. -/
def legCount (φ : AttachingMap) (e top : Bool) : ℕ :=
  (V.legs ρ g φ e top).ncard +
    if φ ∈ (if top then standardFeet t V.height else standardFeet s 0) then 1 else 0

variable {C : Type*} [Category C] (X : C) (u : AttachingMap → Bool → Arrow C)

/-- The **picture** of the family of bands `g` at the cut `ρ`, as a figure in the cube.  Its ribbons
have the colour `X`, and the coupon of the foot `φ e` has the colour `u φ e`. -/
def picture : Figure C :=
  ({z | ∃ p τ ν, V.IsPicturePoint ρ g p τ ν ∧ ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ k : ℝ,
    z = (toCube V.height p, a • fderiv ℝ (toCube V.height) p τ,
      b • fderiv ℝ (toCube V.height) p ν + k • fderiv ℝ (toCube V.height) p τ, X)},
    {w | ∃ φ ∈ V.region.feet, ∃ e, w =
      (unitSquare.domRestrict fun q =>
        toCube V.height (φ e (couponSquare (ρ φ e) e q)), u φ e)})

end OneHandlebody

/-- The boundary of the pictures at the feet of `n` handles on the floor or on the ceiling: over
every foot one point of colour `X`, directed upwards. -/
def footBoundary {C : Type*} (X : C) (n : ℕ) : Boundary C where
  pts := {a | ∃ i < n, ∃ e,
    a = ((1 / 2, toUnitInterval (standardFoot i 0 e 0 0)), (1, 0), X, true)}
  finite := by
    refine ((finite_Iio n).prod (finite_univ (α := Bool))).image (fun x : ℕ × Bool =>
      (((1 / 2 : ℝ), toUnitInterval (standardFoot x.1 0 x.2 0 0)), ((1 : ℝ), (0 : ℝ)), X, true))
      |>.subset ?_
    rintro _ ⟨i, hi, e, rfl⟩
    exact ⟨(i, e), ⟨hi, mem_univ _⟩, rfl⟩
  mem_openSquare := by
    rintro _ ⟨i, hi, e, rfl⟩
    exact ⟨by norm_num, range_toUnitInterval.subset (mem_range_self _)⟩
  framing_ne_zero := by
    rintro _ ⟨i, hi, e, rfl⟩
    simp
  position_injective := by
    rintro _ ⟨i, hi, e, rfl⟩ _ ⟨j, hj, e', rfl⟩ h
    simpa using h

/-- The points of this boundary lie on the centre line of the square. -/
theorem isCentred_footBoundary {C : Type*} (X : C) (n : ℕ) : (footBoundary X n).IsCentred := by
  rintro _ ⟨i, hi, e, rfl⟩
  exact ⟨rfl, rfl⟩

namespace OneHandlebody

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : ℕ} (V : OneHandlebody s t) (ρ : AttachingMap → Bool → ℝ) {n : ℕ}
  (g : Fin n → ℝ × ℝ → V.region.Front) (X : C) (u : AttachingMap → Bool → Arrow C)

/-- The ribbon graph `D` in the cube is the picture of the family of bands `g` at the cut `ρ`. -/
def IsDrawn (D : Diagram (footBoundary X s) (footBoundary X t)) : Prop :=
  D.figure = V.picture ρ g X u

/-- The colours `u` of the coupons have the sources and targets which the legs of the coupons
require, when the colour `X` is its own dual. -/
structure IsColouring : Prop where
  left_eq : ∀ φ ∈ V.region.feet, ∀ e,
    (u φ e).left = tensorList (List.replicate (V.legCount ρ g φ e false) X)
  right_eq : ∀ φ ∈ V.region.feet, ∀ e,
    (u φ e).right = tensorList (List.replicate (V.legCount ρ g φ e true) X)

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
