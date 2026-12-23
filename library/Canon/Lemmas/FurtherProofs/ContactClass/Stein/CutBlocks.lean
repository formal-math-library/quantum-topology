/-
Solid tori, annuli and a turning field from a Lefschetz flow.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Carry
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.CutTrivialisation

/-!
# The cut trivialisation of a Lefschetz flow: definitions

The orbits of a Lefschetz flow near a critical point `p` enter the bidisc about `p` where the shrunk
coordinate `y` is large and leave it where the stretched coordinate `x` is large.  Both kinds of
points are determined by a direction and by the invariant number `conj x * y`.  Followed out of the
domain the latter form a solid torus about a curve in a page, and the former, carried to the page of
angle `π`, an annulus.

## Main definitions

* `FurtherProofs.ContactClass.LefschetzFlow.outPoint`, `LefschetzFlow.inPoint`: the points of the
  bidisc.
* `FurtherProofs.ContactClass.LefschetzFlow.cutTorus`, `LefschetzFlow.cutAnnulus`: the solid tori
  and the annuli.
* `FurtherProofs.ContactClass.LefschetzFlow.slide`: moving an orbit by a turn near the zero fibre.
* `FurtherProofs.ContactClass.LefschetzFlow.cutCoord`: the coordinates of the transport.
* `FurtherProofs.ContactClass.LefschetzFlow.turnField`: the turning field.
* `FurtherProofs.ContactClass.LefschetzFlow.IsCutScale`: how small the constants have to be.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set

noncomputable section

namespace FurtherProofs.ContactClass.LefschetzFlow

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {ρ : V → ℝ} {c : ℝ}
  {F : V → ℂ} {C : Finset V} (f : LefschetzFlow ρ c F C)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Nonempty M]
  (ι : M → V) (k s : ℝ) (p : V)

/-- The point near `p` with `x = r u` and `conj x * y = z`, for a number `u` of modulus one and half
the size `r` of the neighbourhood. -/
def outPoint (u z : ℂ) : V := saddlePoint (f.chart p) (f.size / 2 * u) (z * u / (f.size / 2))

/-- The point near `p` with `y = r u` and `conj x * y = z`, for a number `u` of modulus one and half
the size `r` of the neighbourhood. -/
def inPoint (u z : ℂ) : V := saddlePoint (f.chart p) (conj z * u / (f.size / 2)) (f.size / 2 * u)

/-- The solid torus about the curve of the boundary that comes from `p`. -/
def cutTorus (q : ℝ × ℂ) : M := exitPoint f F ι (f.outPoint p (Circle.exp q.1) (k * q.2))

/-- The annulus of the page of angle `π` about the curve that corresponds to the orbits which end at
`p`. -/
def cutAnnulus (z : ℂ) : M :=
  f.page ι (f.inPoint p (z / ‖z‖) ((k * (3 / 2 - ‖z‖) : ℝ) * Complex.I))

/-- The point at which the orbit of `x` arrives when it is turned by `l` at the time `s`. -/
def slide (l : ℂ) (x : V) : V := f (-s) (f.turn l (f s x))

/-- The coordinate in the annulus of a point near `p` whose value lies on the ray of `F p`. -/
def blockCoord (x : V) : ℂ :=
  (3 / 2 - (conj (saddleCoord (f.chart p) x).1 * (saddleCoord (f.chart p) x).2).im / k : ℝ) *
    ((saddleCoord (f.chart p) x).2 / ‖(saddleCoord (f.chart p) x).2‖)

/-- The coordinate in the annulus to which the transport carries the orbit through the point near
`p` with the given direction and invariant. -/
def cutCoord (q : ℝ × ℂ) : ℂ :=
  f.blockCoord k p (f.slide s (Circle.exp (-(2 * k * q.2.re)))
    (f.inPoint p (Circle.exp q.1) (k * q.2)))

/-- The velocity with which the points of the boundary turn. -/
def turnField (y : M) : TangentSpace (𝓡 3) y :=
  (show EuclideanSpace ℝ (Fin 3) from
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u : ℝ => f.carry ι (Circle.exp u) (ι y)) 0 (1 : ℝ))

/-- The constants `k`, `s`, `δ` are *small enough*: the orbits near the ones that come from a
critical point leave the domain, and the orbits near the ones that end at a critical point are near
the zero fibre at the time `s`, where small turns move them by little. -/
structure IsCutScale (k s δ : ℝ) : Prop where
  /-- The annuli are not empty. -/
  scale_pos : 0 < k
  /-- The time is not positive. -/
  time_nonpos : s ≤ 0
  /-- The solid tori are not empty. -/
  width_pos : 0 < δ
  /-- The solid tori are thin. -/
  width_lt_one : δ < 1
  /-- The points of the annuli lie near the critical points. -/
  lt_sq : 2 * k < (f.size / 2) ^ 2
  /-- The solid tori miss the page of angle `π`. -/
  abs_arg_add_lt : ∀ p ∈ C, |(F p).arg| + 2 * k * δ < Real.pi
  /-- The solid tori lie over disjoint intervals of angles. -/
  le_abs_sub : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → 2 * (2 * k * δ) ≤ |(F p).arg - (F q).arg|
  /-- The orbits near the ones that come from a critical point leave the domain. -/
  exists_level_eq : ∀ p ∈ C, ∀ u z : ℂ, ‖u‖ = 1 → ‖z‖ ≤ 2 * k →
    ∃ t, ρ (f t (f.outPoint p u z)) = c
  /-- The orbits near the ones that end at a critical point come from the zero fibre. -/
  norm_lt_depth : ∀ p ∈ C, ∀ u z : ℂ, ‖u‖ = 1 → ‖z‖ ≤ 2 * k → |z.re| ≤ k * δ →
    ‖F (f s (f.inPoint p u z))‖ < f.depth
  /-- Small turns near the zero fibre move these orbits by little. -/
  exists_slide_eq : ∀ p ∈ C, ∀ u z : ℂ, ‖u‖ = 1 → ‖z‖ ≤ 2 * k → |z.re| ≤ k * δ →
    ∀ α : ℝ, |α| ≤ 2 * k * δ → ∃ x y : ℂ, ‖x‖ < f.size / 2 ∧ f.size / 4 < ‖y‖ ∧ ‖y‖ < f.size ∧
      |(conj x * y).im - z.im| < k / 8 ∧
        f.slide s (Circle.exp α) (f.inPoint p u z) = saddlePoint (f.chart p) x y

end FurtherProofs.ContactClass.LefschetzFlow
