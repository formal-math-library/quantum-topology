/-
Explicit knots in `ℝ³` whose vertical projections are the alternating diagrams of twist knots.
-/
import Canon.Diagram.Presents
import Canon.Diagram.Rational
import Canon.Lemmas.Diagram.SlotMarking
import Canon.Lemmas.Knot.FigureEightCurve
import Canon.Lemmas.Knot.FiveTwoOrientation
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.TwistKnotCurves

/-!
# Explicit twist knots

The closed curve of `Knot.FiveTwoCurve`,

`t ↦ (cos 2t, cos t (6 sin t - 1) (3 sin t - 1) (2 sin t - 1) - sin t (19 - 15 cos 2t),
  -2 cos t (4 sin t - 1) (5 sin t - 2) - sin t (25 + 70 cos 2t))`,

is a knot in `ℝ³`, and its vertical projection is the alternating diagram with five crossings of
the knot `5_2`: the 2-bridge diagram of the list `[2, 3]`, a clasp of two crossings joined to a
band of three crossings.  In the same way the closed curve of `Knot.SixOneCurve`,

`t ↦ (cos 2t,
  cos t (8 sin t - 1) (6 sin t - 1) (4 sin t - 1) (2 sin t - 1) + sin t (167 - 166 cos 2t),
  -cos t (7 sin t - 1) (5 sin t - 1) (3 sin t - 1) + sin t (36 + 78 cos 2t))`,

is a knot whose vertical projection is the alternating diagram with six crossings of the knot
`6_1`: the 2-bridge diagram of the list `[2, 4]`, a clasp joined to a band of four crossings.

The figure-eight curve `t ↦ ((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t)` of
`Knot.figureEightCurve` is treated in the same way: the vertical projection of a knot with this
parametrization is the 2-bridge diagram of the list `[2, 2]`, a clasp joined to a band of two
crossings, and also its mirror image, the 2-bridge diagram of the list `[-2, -2]`.  Any other code
of the same projection is recognised by `Knot.isDiagramOf_figureEightCurve_of_slots` from a table
placing its darts at the eight passages of the curve through the double points.

## Main definitions and results

* `Knot.fiveTwoPlat`, `Knot.sixOnePlat`: the two knots.
* `Knot.isDiagramOf_fiveTwoPlat`, `Knot.isDiagramOfSphere_fiveTwoPlat`: the code
  `Diagram.twoBridge [2, 3]`, directed by `Knot.fiveTwoOrientation`, is a diagram of the first
  knot in `ℝ³` and of its image in the 3-sphere.
* `Knot.isDiagramOf_sixOnePlat`, `Knot.isDiagramOfSphere_sixOnePlat`: the code
  `Diagram.twoBridge [2, 4]`, directed by `Knot.sixOneOrientation`, is a diagram of the second
  knot in `ℝ³` and of its image in the 3-sphere.
* `Knot.exists_presents_figureEightCurve_of_slots`, `Knot.isDiagramOf_figureEightCurve_of_slots`:
  a code whose darts are placed compatibly at the eight passages of the figure-eight curve through
  the double points of its projection is the code of the vertical projection of every knot in
  `ℝ³` parametrized by that curve, hence a diagram of it.
* `Knot.isDiagramOf_twoBridge_figureEightCurve`, `Knot.isDiagramOf_twoBridge_neg_figureEightCurve`
  and their versions in the 3-sphere: the codes `Diagram.twoBridge [2, 2]` and
  `Diagram.twoBridge [-2, -2]`, suitably directed, are diagrams of every such knot.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

open FiveTwoCurve

/-! ### The knot `5_2` -/

/-- The curve is smooth. -/
theorem contDiff_fiveTwoCurve : ContDiff ℝ ∞ fiveTwoCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_x
  · exact contDiff_y
  · exact contDiff_z

/-- The curve has period `2π`. -/
theorem periodic_fiveTwoCurve : Function.Periodic fiveTwoCurve (2 * Real.pi) := fun t => by
  simp only [fiveTwoCurve, x_periodic t, y_periodic t, z_periodic t]

/-- The velocity of the curve vanishes nowhere. -/
theorem deriv_fiveTwoCurve_ne_zero (t : ℝ) : deriv fiveTwoCurve t ≠ 0 := by
  intro h0
  have h := (contDiff_fiveTwoCurve.differentiable (by simp) t).hasDerivAt
  rw [h0, hasDerivAt_euclidean_iff] at h
  have h1 : dx t = 0 := (hasDerivAt_x t).unique (h 0)
  have h2 : dy t = 0 := (hasDerivAt_y t).unique (h 1)
  rcases velocity_ne_zero t with h3 | h3
  · exact h3 h1
  · exact h3 h2

/-- The curve is injective modulo its period. -/
theorem fiveTwoCurve_injective {s t : ℝ} (h : fiveTwoCurve s = fiveTwoCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : x s = x t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : y s = y t := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : z s = z t := congrFun (congrArg WithLp.ofLp h) 2
  obtain ⟨hs, hc⟩ := eq_of_xyz_eq h0 h1 h2
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq hc hs

/-- The knot `5_2` as an explicit closed curve in `ℝ³`: the curve `Knot.fiveTwoCurve`. -/
def fiveTwoPlat : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => fiveTwoCurve) (fun _ => contDiff_fiveTwoCurve)
    (fun _ => periodic_fiveTwoCurve) (fun _ => deriv_fiveTwoCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, fiveTwoCurve_injective h⟩)

/-- The index in `Knot.FiveTwoCurve.slotAngle` of the parameter at which a dart of the code
`Diagram.twoBridge [2, 3]` sits: the darts `0`, `2` of the five crossings sit at the indices
`0`, `6`, `2`, `4`, `8`, and the darts `1`, `3` at the indices `7`, `1`, `5`, `9`, `3`. -/
def fiveTwoSlot (d : (Diagram.twoBridge [2, 3]).Dart) : Fin 10 :=
  if d.2 = 0 ∨ d.2 = 2 then ![0, 6, 2, 4, 8] (Fin.cast (by decide) d.1)
  else ![7, 1, 5, 9, 3] (Fin.cast (by decide) d.1)

/-- The 2-bridge diagram of the list `[2, 3]`, directed by `Knot.fiveTwoOrientation`, is a
diagram of the knot `Knot.fiveTwoPlat`: it is the code of its vertical projection. -/
theorem isDiagramOf_fiveTwoPlat :
    (Diagram.twoBridge [2, 3]).IsDiagramOf fiveTwoOrientation fiveTwoPlat :=
  Diagram.PD.isDiagramOf_of_slots fiveTwoPlat (fun _ => rfl) hasDerivAt_x hasDerivAt_y
    velocity_ne_zero slotAngle_strictMono slotAngle_sub_lt partner_partner
    (fun _ _ => double_point) (sgn := fun _ => true) isUpper_partner (fun _ => rfl) upper_xy
    upper_z (fun i hi => ⟨fun _ => upper_det i hi, fun h => absurd h (by decide)⟩)
    (slot := fiveTwoSlot) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- The 2-bridge diagram of the list `[2, 3]`, directed by `Knot.fiveTwoOrientation`, is a
diagram of the image of `Knot.fiveTwoPlat` in the 3-sphere. -/
theorem isDiagramOfSphere_fiveTwoPlat :
    (Diagram.twoBridge [2, 3]).IsDiagramOfSphere fiveTwoOrientation fiveTwoPlat.toSphere :=
  ⟨fiveTwoPlat, Link.IsotopicB.refl _, isDiagramOf_fiveTwoPlat⟩

/-! ### The knot `6_1` -/

/-- The closed curve with the coordinates `x`, `y`, `z` of `Knot.SixOneCurve`. -/
def sixOneCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[SixOneCurve.x t, SixOneCurve.y t, SixOneCurve.z t]

/-- The curve is smooth. -/
theorem contDiff_sixOneCurve : ContDiff ℝ ∞ sixOneCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact SixOneCurve.contDiff_x
  · exact SixOneCurve.contDiff_y
  · exact SixOneCurve.contDiff_z

/-- The curve has period `2π`. -/
theorem periodic_sixOneCurve : Function.Periodic sixOneCurve (2 * Real.pi) := fun t => by
  simp only [sixOneCurve, SixOneCurve.x_periodic t, SixOneCurve.y_periodic t,
    SixOneCurve.z_periodic t]

/-- The velocity of the curve vanishes nowhere. -/
theorem deriv_sixOneCurve_ne_zero (t : ℝ) : deriv sixOneCurve t ≠ 0 := by
  intro h0
  have h := (contDiff_sixOneCurve.differentiable (by simp) t).hasDerivAt
  rw [h0, hasDerivAt_euclidean_iff] at h
  have h1 : SixOneCurve.dx t = 0 := (SixOneCurve.hasDerivAt_x t).unique (h 0)
  have h2 : SixOneCurve.dy t = 0 := (SixOneCurve.hasDerivAt_y t).unique (h 1)
  rcases SixOneCurve.velocity_ne_zero t with h3 | h3
  · exact h3 h1
  · exact h3 h2

/-- The curve is injective modulo its period. -/
theorem sixOneCurve_injective {s t : ℝ} (h : sixOneCurve s = sixOneCurve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : SixOneCurve.x s = SixOneCurve.x t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : SixOneCurve.y s = SixOneCurve.y t := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : SixOneCurve.z s = SixOneCurve.z t := congrFun (congrArg WithLp.ofLp h) 2
  obtain ⟨hs, hc⟩ := SixOneCurve.eq_of_xyz_eq h0 h1 h2
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq hc hs

/-- The knot `6_1` as an explicit closed curve in `ℝ³`: the curve `Knot.sixOneCurve`. -/
def sixOnePlat : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => sixOneCurve) (fun _ => contDiff_sixOneCurve)
    (fun _ => periodic_sixOneCurve) (fun _ => deriv_sixOneCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, sixOneCurve_injective h⟩)

/-- The index in `Knot.SixOneCurve.slotAngle` of the parameter at which a dart of the code
`Diagram.twoBridge [2, 4]` sits: the darts `0`, `2` of the six crossings sit at the indices
`3`, `7`, `1`, `9`, `11`, `5`, and the darts `1`, `3` at the indices `6`, `2`, `8`, `0`, `4`,
`10`. -/
def sixOneSlot (d : (Diagram.twoBridge [2, 4]).Dart) : Fin 12 :=
  if d.2 = 0 ∨ d.2 = 2 then ![3, 7, 1, 9, 11, 5] (Fin.cast (by decide) d.1)
  else ![6, 2, 8, 0, 4, 10] (Fin.cast (by decide) d.1)

/-- The direction of the code `Diagram.twoBridge [2, 4]` given by the curve: the curve leaves the
six crossings at the darts `0, 3`, at `1, 2`, at `0, 3`, at `1, 2`, at `2, 3` and at `0, 1`
respectively. -/
def sixOneOrientation : (Diagram.twoBridge [2, 4]).Orientation where
  out d :=
    (if d.2 = 0 ∨ d.2 = 2 then ![true, false, true, false, false, true] (Fin.cast (by decide) d.1)
      else ![false, true, false, true, false, true] (Fin.cast (by decide) d.1)) !=
      decide (d.2 = 2 ∨ d.2 = 3)
  out_edge := by decide
  out_opp := by decide
  loopDir _ := false

/-- The 2-bridge diagram of the list `[2, 4]`, directed by `Knot.sixOneOrientation`, is a
diagram of the knot `Knot.sixOnePlat`: it is the code of its vertical projection. -/
theorem isDiagramOf_sixOnePlat :
    (Diagram.twoBridge [2, 4]).IsDiagramOf sixOneOrientation sixOnePlat :=
  Diagram.PD.isDiagramOf_of_slots sixOnePlat (fun _ => rfl) SixOneCurve.hasDerivAt_x
    SixOneCurve.hasDerivAt_y SixOneCurve.velocity_ne_zero SixOneCurve.slotAngle_strictMono
    SixOneCurve.slotAngle_sub_lt SixOneCurve.partner_partner (fun _ _ => SixOneCurve.double_point)
    SixOneCurve.isUpper_partner SixOneCurve.isPositive_partner SixOneCurve.upper_xy
    SixOneCurve.upper_z SixOneCurve.upper_det
    (slot := sixOneSlot) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- The 2-bridge diagram of the list `[2, 4]`, directed by `Knot.sixOneOrientation`, is a
diagram of the image of `Knot.sixOnePlat` in the 3-sphere. -/
theorem isDiagramOfSphere_sixOnePlat :
    (Diagram.twoBridge [2, 4]).IsDiagramOfSphere sixOneOrientation sixOnePlat.toSphere :=
  ⟨sixOnePlat, Link.IsotopicB.refl _, isDiagramOf_sixOnePlat⟩

/-! ### The figure-eight knot -/

/-- **The codes of the projection of the figure-eight curve.**  Let `L` be a knot in `ℝ³`
parametrized by the figure-eight curve `t ↦ ((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t)`,
and let `slot` send the darts of a code `P` with orientation `o` to the indices of the eight
passages of the curve through the double points of its projection, compatibly with the pairing
`partner` of the passages, the tables `isUpper` and `isPositive` of
`Knot.FigureEightProjection` and the cyclic order of the indices, as in
`Diagram.PD.isDiagramOf_of_slots`.  Then `(P, o)` is the code of the vertical projection of `L`, a
plane diagram. -/
theorem exists_presents_figureEightCurve_of_slots
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hL : ∀ t, L 0 t = figureEightCurve t) {P : Diagram.PD} {o : P.Orientation}
    {slot : P.Dart → Fin 8} (hopp : ∀ d, slot (P.opp d) = slot d)
    (hpartner : ∀ c, slot (c, 1) = FigureEightProjection.partner (slot (c, 0)))
    (hover : ∀ c, P.oddOver c = FigureEightProjection.isUpper (slot (c, 1)))
    (hsign : ∀ c, (o.out (c, 0) == o.out (c, 1)) =
      (FigureEightProjection.isUpper (slot (c, 0)) ==
        FigureEightProjection.isPositive (slot (c, 0))))
    (hinj : ∀ c c', slot (c, 0) = slot (c', 0) ∨ slot (c, 0) = slot (c', 1) → c = c')
    (hsurj : ∀ i, ∃ c, slot (c, 0) = i ∨ slot (c, 1) = i)
    (hedge : ∀ d, o.out d = true → (slot (P.edge d)).val = (slot d).val + 1 ∨
      ((slot d).val + 1 = 8 ∧ (slot (P.edge d)).val = 0))
    (hloops : P.loops = 0) (hcr : 0 < P.numCrossings) :
    ∃ D : Diagram.PlaneDiagram 1, D.IsProjectionOf L ∧ P.Presents o D :=
  Diagram.PD.exists_isProjectionOf_presents_of_slots L hL FigureEightProjection.hasDerivAt_x
    FigureEightProjection.hasDerivAt_y FigureEightProjection.velocity_ne_zero
    FigureEightProjection.slotAngle_strictMono FigureEightProjection.slotAngle_sub_lt
    FigureEightProjection.partner_partner (fun _ _ => FigureEightProjection.double_point)
    FigureEightProjection.isUpper_partner FigureEightProjection.isPositive_partner
    FigureEightProjection.upper_xy FigureEightProjection.upper_z FigureEightProjection.upper_det
    hopp hpartner hover hsign hinj hsurj hedge hloops hcr

/-- Under the hypotheses of `Knot.exists_presents_figureEightCurve_of_slots`, the code `(P, o)` is
a diagram of `L`. -/
theorem isDiagramOf_figureEightCurve_of_slots
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hL : ∀ t, L 0 t = figureEightCurve t) {P : Diagram.PD} {o : P.Orientation}
    {slot : P.Dart → Fin 8} (hopp : ∀ d, slot (P.opp d) = slot d)
    (hpartner : ∀ c, slot (c, 1) = FigureEightProjection.partner (slot (c, 0)))
    (hover : ∀ c, P.oddOver c = FigureEightProjection.isUpper (slot (c, 1)))
    (hsign : ∀ c, (o.out (c, 0) == o.out (c, 1)) =
      (FigureEightProjection.isUpper (slot (c, 0)) ==
        FigureEightProjection.isPositive (slot (c, 0))))
    (hinj : ∀ c c', slot (c, 0) = slot (c', 0) ∨ slot (c, 0) = slot (c', 1) → c = c')
    (hsurj : ∀ i, ∃ c, slot (c, 0) = i ∨ slot (c, 1) = i)
    (hedge : ∀ d, o.out d = true → (slot (P.edge d)).val = (slot d).val + 1 ∨
      ((slot d).val + 1 = 8 ∧ (slot (P.edge d)).val = 0))
    (hloops : P.loops = 0) (hcr : 0 < P.numCrossings) : P.IsDiagramOf o L := by
  obtain ⟨D, hD, hP⟩ := exists_presents_figureEightCurve_of_slots L hL hopp hpartner hover hsign
    hinj hsurj hedge hloops hcr
  exact ⟨D, hP, L, Link.IsotopicB.refl _, hD⟩

/-- The index in `Knot.FigureEightProjection.slotAngle` of the parameter at which a dart of the
code `Diagram.twoBridge [2, 2]` sits: the darts `0`, `2` of the four crossings sit at the indices
`1`, `5`, `3`, `7`, and the darts `1`, `3` at the indices `6`, `2`, `0`, `4`. -/
def figureEightPlatSlot (d : (Diagram.twoBridge [2, 2]).Dart) : Fin 8 :=
  if d.2 = 0 ∨ d.2 = 2 then ![1, 5, 3, 7] (Fin.cast (by decide) d.1)
  else ![6, 2, 0, 4] (Fin.cast (by decide) d.1)

/-- The direction of the code `Diagram.twoBridge [2, 2]` given by the figure-eight curve: the
curve leaves the four crossings at the darts `1, 2`, at `3, 0`, at `0, 1` and at `2, 3`
respectively. -/
def figureEightPlatOrientation : (Diagram.twoBridge [2, 2]).Orientation where
  out d := decide (d.2 = (![1, 3, 0, 2] : Fin 4 → ZMod 4) (Fin.cast (by decide) d.1) ∨
    d.2 = (![1, 3, 0, 2] : Fin 4 → ZMod 4) (Fin.cast (by decide) d.1) + 1)
  out_edge := by decide
  out_opp := by decide
  loopDir _ := false

/-- The 2-bridge diagram of the list `[2, 2]`, a clasp joined to a band of two crossings, directed
by `Knot.figureEightPlatOrientation`, is a diagram of every knot in `ℝ³` parametrized by the
figure-eight curve. -/
theorem isDiagramOf_twoBridge_figureEightCurve
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hL : ∀ t, L 0 t = figureEightCurve t) :
    (Diagram.twoBridge [2, 2]).IsDiagramOf figureEightPlatOrientation L :=
  isDiagramOf_figureEightCurve_of_slots L hL (slot := figureEightPlatSlot) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The 2-bridge diagram of the list `[2, 2]`, directed by `Knot.figureEightPlatOrientation`, is
a diagram of the image in the 3-sphere of every knot in `ℝ³` parametrized by the figure-eight
curve. -/
theorem isDiagramOfSphere_twoBridge_figureEightCurve
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hL : ∀ t, L 0 t = figureEightCurve t) :
    (Diagram.twoBridge [2, 2]).IsDiagramOfSphere figureEightPlatOrientation L.toSphere :=
  ⟨L, Link.IsotopicB.refl _, isDiagramOf_twoBridge_figureEightCurve L hL⟩

/-- The index in `Knot.FigureEightProjection.slotAngle` of the parameter at which a dart of the
code `Diagram.twoBridge [-2, -2]` sits: the darts `0`, `2` of the four crossings sit at the
indices `0`, `4`, `6`, `2`, and the darts `1`, `3` at the indices `3`, `7`, `1`, `5`. -/
def figureEightMirrorSlot (d : (Diagram.twoBridge [-2, -2]).Dart) : Fin 8 :=
  if d.2 = 0 ∨ d.2 = 2 then ![0, 4, 6, 2] (Fin.cast (by decide) d.1)
  else ![3, 7, 1, 5] (Fin.cast (by decide) d.1)

/-- The direction of the code `Diagram.twoBridge [-2, -2]` given by the figure-eight curve: the
curve leaves the four crossings at the darts `3, 0`, at `1, 2`, at `2, 3` and at `0, 1`
respectively. -/
def figureEightMirrorOrientation : (Diagram.twoBridge [-2, -2]).Orientation where
  out d := decide (d.2 = (![3, 1, 2, 0] : Fin 4 → ZMod 4) (Fin.cast (by decide) d.1) ∨
    d.2 = (![3, 1, 2, 0] : Fin 4 → ZMod 4) (Fin.cast (by decide) d.1) + 1)
  out_edge := by decide
  out_opp := by decide
  loopDir _ := false

/-- The 2-bridge diagram of the list `[-2, -2]`, the mirror image of the diagram of the list
`[2, 2]`, directed by `Knot.figureEightMirrorOrientation`, is also a diagram of every knot in
`ℝ³` parametrized by the figure-eight curve: the projection of the curve is the same as its own
mirror image. -/
theorem isDiagramOf_twoBridge_neg_figureEightCurve
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hL : ∀ t, L 0 t = figureEightCurve t) :
    (Diagram.twoBridge [-2, -2]).IsDiagramOf figureEightMirrorOrientation L :=
  isDiagramOf_figureEightCurve_of_slots L hL (slot := figureEightMirrorSlot) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The 2-bridge diagram of the list `[-2, -2]`, directed by `Knot.figureEightMirrorOrientation`,
is a diagram of the image in the 3-sphere of every knot in `ℝ³` parametrized by the figure-eight
curve. -/
theorem isDiagramOfSphere_twoBridge_neg_figureEightCurve
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hL : ∀ t, L 0 t = figureEightCurve t) :
    (Diagram.twoBridge [-2, -2]).IsDiagramOfSphere figureEightMirrorOrientation L.toSphere :=
  ⟨L, Link.IsotopicB.refl _, isDiagramOf_twoBridge_neg_figureEightCurve L hL⟩

end Knot
