/-
Families of oriented lines near a Reeb chord, and chords that are about to vanish in pairs.
-/
import Canon.KnotContact.LinkDisc
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Basic

/-!
# Lines near a chord

Near a chord of a Legendrian link of `ST*ℝ³` the lines of the Reeb flow have complex coordinates
`ζ = (x + i y, s + i σ)`, in which the contact form is `dz - R(x) y dx - σ ds`, `z` being the position
on the line.  Such coordinates single out a cylindrical structure there: both coordinates are
holomorphic.

When two chords are born together, the coordinates can be chosen such that the link is `ζ` real, `z = 0`
near the beginning of the chords, and near their end `x + i y` lies on an arc of a circle that meets the
real line in the two chords, and `s + i σ` on a line of slope `±1`.  So for this structure the strips
from one chord to the other are maps to the lens between the real line and the arc.

## Main definitions

* `KnotContact.arcHeight`, `KnotContact.lensMap`: the arc, and the map of the strip to the lens.
* `KnotContact.LineFamily`: families of oriented lines, with the points on them and the lifts of
  directions to the contact planes.
* `KnotContact.LineFamily.IsContact`: the coordinates.
* `KnotContact.LineFamily.IsSplit`: the almost complex structures for which they are holomorphic.
* `KnotContact.LineFamily.IsFold`: coordinates near a pair of chords.
-/

open Set
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- The height over `x` of the arc of radius `ϱ` over the segment from `-a` to `a`, prolonged below
the line. -/
def arcHeight (ϱ a x : ℝ) : ℝ :=
  √(ϱ ^ 2 - x ^ 2) - √(ϱ ^ 2 - a ^ 2)

/-- The map of the strip `0 ≤ im w ≤ π` to the lens between the segment from `-a` to `a` and the arc of
radius `ϱ` over it. -/
def lensMap (ϱ a : ℝ) (w : ℂ) : ℂ :=
  a * Complex.tanh (Real.arcsin (a / ϱ) / (2 * Real.pi) * w)

/-- A family of oriented lines, with a point on each, and the density `R` of the contact form
`dz - R(x) y dx - σ ds`. -/
structure LineFamily where
  /-- The points from which positions on the lines are measured. -/
  base : ℂ × ℂ → Space
  /-- The directions of the lines. -/
  direction : ℂ × ℂ → Space
  /-- The density. -/
  density : ℝ → ℝ

namespace LineFamily

variable (F : LineFamily)

/-- The point at the position `z` on the line `ζ`, with the covector of length `t` along it. -/
def point (ζ : ℂ × ℂ) (z t : ℝ) : Phase :=
  (F.base ζ + z • F.direction ζ, t • F.direction ζ)

/-- The form `R(x) y dx + σ ds`. -/
def slope (ζ v : ℂ × ℂ) : ℝ :=
  F.density ζ.1.re * ζ.1.im * v.1.re + ζ.2.im * v.2.re

/-- The lift of the direction `v` to the contact plane at a point. -/
def lift (ζ : ℂ × ℂ) (z t : ℝ) (v : ℂ × ℂ) : Phase :=
  (fderiv ℝ F.base ζ v + z • fderiv ℝ F.direction ζ v + F.slope ζ v • F.direction ζ,
    t • fderiv ℝ F.direction ζ v)

/-- On the parameters of size less than `r` the lines are coordinates for the contact form, up to the
position `b` on the lines. -/
structure IsContact (r b : ℝ) : Prop where
  pos : 0 < r
  contDiffOn : ContDiffOn ℝ ∞ (fun ζ => (F.base ζ, F.direction ζ)) (Metric.ball 0 r)
  contDiffOn_density : ContDiffOn ℝ ∞ F.density (Ioo (-r) r)
  density_pos : ∀ x ∈ Ioo (-r) r, 0 < F.density x
  norm_direction : ∀ ζ ∈ Metric.ball 0 r, ‖F.direction ζ‖ = 1
  inner_fderiv : ∀ ζ ∈ Metric.ball 0 r, ∀ v, ⟪F.direction ζ, fderiv ℝ F.base ζ v⟫ = -F.slope ζ v
  injOn : InjOn (fun x : (ℂ × ℂ) × ℝ => F.point x.1 x.2 1) (Metric.ball 0 r ×ˢ Ioo (-r) (b + r))

/-- The coordinates of the lines are holomorphic for `J`. -/
def IsSplit (J : Phase → Phase →L[ℝ] Phase) (r b : ℝ) : Prop :=
  ∀ ζ ∈ Metric.ball 0 r, ∀ z ∈ Ioo (-r) (b + r), ∀ t : ℝ, 0 < t → ∀ v,
    J (F.point ζ z t) (F.lift ζ z t v) = F.lift ζ z t (Complex.I • v)

/-- The points near a chord of length `b`. -/
def region (r b : ℝ) : Set Phase :=
  {y | ∃ ζ ∈ Metric.ball 0 r, ∃ z ∈ Ioo (-r) (b + r), ∃ t : ℝ, 0 < t ∧ y = F.point ζ z t}

/-- In the coordinates `ζ = (x + i y, s + i σ)` the cone `L` is `y = σ = z = 0` near the beginning of the
chords; near their end it is given by the arc `y = arcHeight ϱ a x`, the line `σ = ε s` and the position
`z = h(x) + ε s² / 2`.  So the chords are at `x = a` and `x = -a`, and have the lengths `h(a)` and
`h(-a)`. -/
structure IsFold (L : Set Phase) (r b ϱ a ε : ℝ) (h : ℝ → ℝ) : Prop extends F.IsContact r b where
  lt_one : r < 1
  lt_length : 2 * r < b
  lt_radius : r < ϱ
  nonneg : 0 ≤ a
  lt : a < r
  abs_eq_one : |ε| = 1
  abs_sub_lt : ∀ x ∈ Ioo (-r) r, |h x - b| < r / 4
  hasDerivAt : ∀ x ∈ Ioo (-r) r, HasDerivAt h (F.density x * arcHeight ϱ a x) x
  mem_iff : ∀ ζ ∈ Metric.ball 0 r, ∀ z ∈ Ioo (-r) (b + r), ∀ t : ℝ, 0 < t →
    (F.point ζ z t ∈ L ↔ ζ.1.im = 0 ∧ ζ.2.im = 0 ∧ z = 0 ∨
      ζ.1.im = arcHeight ϱ a ζ.1.re ∧ ζ.2.im = ε * ζ.2.re ∧ z = h ζ.1.re + ε * ζ.2.re ^ 2 / 2)

end LineFamily

end KnotContact

end
