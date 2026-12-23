/-
The layout of a knot diagram for Seifert's algorithm: windows, free arcs and the picture.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.Picture
import Canon.Diagram.Presents
import Canon.Diagram.SeifertResolution
import Canon.Diagram.Circle
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# The layout of a knot diagram

Seifert's algorithm starts from a plane diagram of a knot whose crossings have been made
straight.  This file fixes the data of such a diagram and the Seifert picture that is read off
it.  It contains auxiliary definitions for lemmas only.

A layout consists of a knot diagram `D`, a marking `par` of the darts of an oriented code
`(P, o)` on it, the steps `step d` of the parameter from a crossing to the next one, and a scale
`l`.  Near the parameter of a dart the curve is a straight line run at constant speed.  At every
crossing `c` the two velocities, the over strand first, scaled by `l`, are the images of the
diagonals `(1, 1)` and `(-1, 1)` of the window of `c`.

* `Knot.SeifertAlgorithm.overOut`, `Knot.SeifertAlgorithm.underOut`: the darts along which the
  over strand and the under strand leave a crossing; `Knot.SeifertAlgorithm.outEnd`: the outgoing
  end of an arc.
* `Knot.SeifertAlgorithm.frameOf`: the linear map with `(1, 1) ↦ a`, `(-1, 1) ↦ b`.
* `Knot.SeifertAlgorithm.layoutWindows`: the windows of a layout.
* `Knot.SeifertAlgorithm.IsLayout`: the conditions on a layout.
* `Knot.SeifertAlgorithm.freeArc`, `Knot.SeifertAlgorithm.sideArc`,
  `Knot.SeifertAlgorithm.sidePerm`: the arcs of the Seifert circles and their order: the free arc
  of an outgoing dart `d` runs along the diagram from the window of `d` to the next window, and
  is followed by the arc of the smoothing in that window.
* `Knot.SeifertAlgorithm.layoutPicture`: the Seifert picture of a layout.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Knot.SeifertAlgorithm

open Diagram

variable {P : PD}

/-- The dart along which the over strand leaves the crossing `c`. -/
def overOut (o : P.Orientation) (c : P.Crossing) : P.Dart :=
  if P.oddOver c = true then (if o.out (c, 1) = true then (c, 1) else (c, 3))
  else (if o.out (c, 0) = true then (c, 0) else (c, 2))

/-- The dart along which the under strand leaves the crossing `c`. -/
def underOut (o : P.Orientation) (c : P.Crossing) : P.Dart :=
  if P.oddOver c = true then (if o.out (c, 0) = true then (c, 0) else (c, 2))
  else (if o.out (c, 1) = true then (c, 1) else (c, 3))

/-- The end of the arc through the dart `d` along which the curve leaves a crossing. -/
def outEnd (o : P.Orientation) (d : P.Dart) : P.Dart :=
  if o.out d = true then d else P.edge d

/-- The linear map of the plane which carries `(1, 1)` to `a` and `(-1, 1)` to `b`. -/
def frameMap (a b : E2) : E2 →ₗ[ℝ] E2 where
  toFun p := ((p 0 + p 1) / 2) • a + ((p 1 - p 0) / 2) • b
  map_add' p q := by
    simp only [PiLp.add_apply]
    module
  map_smul' r p := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    module

/-- The linear map with `(1, 1) ↦ a`, `(-1, 1) ↦ b` is injective if `a` and `b` are linearly
independent. -/
theorem frameMap_injective {a b : E2} (h : planeDet a b ≠ 0) :
    Function.Injective (frameMap a b) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h0 := congrArg (fun v : E2 => v 0) hp
  have h1 := congrArg (fun v : E2 => v 1) hp
  simp only [frameMap, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.zero_apply] at h0 h1
  rw [planeDet] at h
  have hs : (p 0 + p 1) / 2 * (a 0 * b 1 - a 1 * b 0) = 0 := by
    linear_combination b 1 * h0 - b 0 * h1
  have ht : (p 1 - p 0) / 2 * (a 0 * b 1 - a 1 * b 0) = 0 := by
    linear_combination a 0 * h1 - a 1 * h0
  have hs' := (mul_eq_zero.1 hs).resolve_right h
  have ht' := (mul_eq_zero.1 ht).resolve_right h
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.zero_apply]
    linarith
  · simp only [Fin.mk_one, PiLp.zero_apply]
    linarith

/-- The linear equivalence of the plane which carries `(1, 1)` to `a` and `(-1, 1)` to `b`, for
linearly independent `a` and `b`; the identity otherwise. -/
def frameOf (a b : E2) : E2 ≃L[ℝ] E2 :=
  if h : planeDet a b ≠ 0 then
    (LinearEquiv.ofInjectiveEndo (frameMap a b) (frameMap_injective h)).toContinuousLinearEquiv
  else ContinuousLinearEquiv.refl ℝ E2

/-- The linear equivalence with `(1, 1) ↦ a`, `(-1, 1) ↦ b`, in coordinates. -/
theorem frameOf_apply {a b : E2} (h : planeDet a b ≠ 0) (p : E2) :
    frameOf a b p = ((p 0 + p 1) / 2) • a + ((p 1 - p 0) / 2) • b := by
  rw [frameOf, dif_pos h]
  rfl

/-- The arc of the curve `γ` between the parameters `a` and `b`. -/
def paramArc (γ : ℝ → E2) (hγ : Continuous γ) (a b : ℝ) : C(unitInterval, E2) where
  toFun s := γ (a + (s : ℝ) * (b - a))
  continuous_toFun := by fun_prop

variable (o : P.Orientation) (D : PlaneDiagram 1) (par step : P.Dart → ℝ) (l : ℝ)
  (M : BandModel)

/-- The windows of a layout, as a picture without circles: the window of the crossing `c` is
centred at the crossing point and carries the diagonals `(1, 1)` and `(-1, 1)` to the velocities
of the over strand and of the under strand, scaled by `l`. -/
def layoutWindows : SeifertPicture (P.Circle (P.seifertResolution o)) P.Crossing where
  center c := D 0 (par (overOut o c))
  frame c := frameOf (l • deriv (D 0) (par (overOut o c))) (l • deriv (D 0) (par (underOut o c)))
  chain _ := []

/-- **A layout**: a knot diagram `D` with a marking `par` of the oriented code `(P, o)`, steps
`step d` of the parameter from the crossing of an outgoing dart `d` to the next crossing, and a
scale `l`, such that the curve is straight for the parameters within `l` of the parameter of a
dart, the window squares are pairwise disjoint, and the curve enters the window square of a
crossing only along the two straight branches through the crossing. -/
structure IsLayout : Prop where
  isMarking : P.IsMarking o D (fun _ => 0) par
  l_pos : 0 < l
  l_lt_one : l < 1
  two_mul_le_step : ∀ d, o.out d = true → 2 * l ≤ step d
  par_edge : ∀ d, o.out d = true → ∃ k : ℤ, par (P.edge d) = par d + step d + k * (2 * Real.pi)
  notMem_crossings : ∀ d, o.out d = true → ∀ θ ∈ Ioo 0 (step d),
    D 0 (par d + θ) ∉ D.crossings
  straight : ∀ (d : P.Dart) (ϑ : ℝ), |ϑ| ≤ l →
    D 0 (par d + ϑ) = D 0 (par d) + ϑ • deriv (D 0) (par d)
  exists_of_mem_square : ∀ (c : P.Crossing) (θ : ℝ),
    D 0 θ ∈ (layoutWindows o D par l).win c '' square →
      ∃ d : P.Dart, d.1 = c ∧ ∃ (ϑ : ℝ) (k : ℤ), |ϑ| ≤ l ∧ θ = par d + ϑ + k * (2 * Real.pi)
  win_disjoint : Pairwise fun c c' : P.Crossing =>
    Disjoint ((layoutWindows o D par l).win c '' square)
      ((layoutWindows o D par l).win c' '' square)

/-- The free arc of the outgoing dart `d`: the part of the curve from the point where it leaves
the middle part of the window of `d` to the point where it enters the middle part of the next
window. -/
def freeArc (d : P.Dart) : C(unitInterval, E2) :=
  paramArc (D 0) (D.contDiff 0).continuous (par d + 3 / 4 * l) (par d + step d - 3 / 4 * l)

/-- The sides of the Seifert circles: the side `(d, false)` is the free arc of the outgoing dart
`d`, and the side `(d, true)` is the arc of the smoothing which continues it in the next window:
the left arc if the free arc of `d` ends on the over strand, the right arc otherwise. -/
def sideArc (x : P.Dart × Bool) : C(unitInterval, E2) :=
  if x.2 = false then freeArc D par step l x.1
  else if P.isOver (P.edge x.1) = true then
    (layoutWindows o D par l).winArc (P.edge x.1).1 (leftArc M.ρ M.contDiff_ρ.continuous)
  else (layoutWindows o D par l).winArc (P.edge x.1).1 (rightArc M.ρ M.contDiff_ρ.continuous)

/-- The order of the sides along the Seifert circles: the free arc of `d` is followed by the arc
of the smoothing in the next window, which is followed by the free arc of the dart along which
the smoothed curve leaves that window. -/
def sidePerm : Equiv.Perm (P.Dart × Bool) where
  toFun x :=
    if x.2 = false then (x.1, true)
    else ((P.smoothPerm (P.seifertResolution o) * P.edgePerm) x.1, false)
  invFun x :=
    if x.2 = true then (x.1, false)
    else ((P.smoothPerm (P.seifertResolution o) * P.edgePerm)⁻¹ x.1, true)
  left_inv := by
    rintro ⟨d, b⟩
    cases b <;> simp
  right_inv := by
    rintro ⟨d, b⟩
    cases b <;> simp

/-- The chain of the sides of the Seifert circle through the free arc of the dart `d`, in their
order along the circle. -/
def cycleChain (d : P.Dart) : List C(unitInterval, E2) :=
  List.ofFn fun k : Fin (Function.minimalPeriod (sidePerm o) (d, false)) =>
    sideArc o D par step l M ((sidePerm o ^ (k : ℕ)) (d, false))

/-- The chain of a Seifert circle: for a circle through a crossing, the chain of the
sides through the free arc of the outgoing end of the arc of the first dart of the circle; for a
component without crossings, the curve cut into two arcs. -/
def layoutChain (j : P.Circle (P.seifertResolution o)) : List C(unitInterval, E2) :=
  Sum.elim
    (fun d : {d : P.Dart // P.IsFirstOnCircle (P.seifertResolution o) d} =>
      cycleChain o D par step l M (outEnd o d.1))
    (fun _ => [paramArc (D 0) (D.contDiff 0).continuous 0 Real.pi,
      paramArc (D 0) (D.contDiff 0).continuous Real.pi (2 * Real.pi)]) j

/-- **The Seifert picture of a layout.** -/
def layoutPicture : SeifertPicture (P.Circle (P.seifertResolution o)) P.Crossing where
  center := (layoutWindows o D par l).center
  frame := (layoutWindows o D par l).frame
  chain := layoutChain o D par step l M

end Knot.SeifertAlgorithm
