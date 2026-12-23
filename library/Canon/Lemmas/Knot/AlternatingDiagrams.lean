/-
Alternating diagrams of links of `ℝ³`: examples, the signs of the Jones polynomial of a knot with
an alternating diagram, and the torus knot `T(5, 3)`.
-/
import Canon.Knot.FigureEight
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Diagram.DualState
import Canon.Lemmas.Diagram.HopfProjection
import Canon.Lemmas.Diagram.MarkingCrossingChange
import Canon.Lemmas.Diagram.PlaneTwoLoops
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.Knot.TorusKnotDiagram
import Canon.Lemmas.Knot.TwistKnotPlats
import Canon.Lemmas.LinkPoly.JonesAlternating
import Canon.Lemmas.LinkPoly.JonesBraidEval

/-!
# Alternating diagrams of links

Facts about alternating codes (`Diagram.PD.IsAlternating`) that are diagrams of a given link
(`Diagram.PD.IsDiagramOf`, `Diagram.PD.IsDiagramOfSphere`).

## Main results

* `Diagram.PD.exists_isDiagramOf_unlink_isAlternating`,
  `Diagram.PD.exists_isDiagramOf_unknot_isAlternating`,
  `Diagram.PD.exists_isDiagramOf_leftTrefoil_isAlternating`,
  `Diagram.PD.exists_isDiagramOf_rightTrefoil_isAlternating`,
  `Diagram.PD.exists_isDiagramOf_figureEight_isAlternating`,
  `Diagram.PD.exists_isDiagramOf_hopfLink_isAlternating`: the trivial links, the unknot, the two
  trefoils, the figure-eight knot and the Hopf link have alternating diagrams.
* `Diagram.PD.exists_isDiagramOf_unknot_not_isAlternating`: the unknot also has a diagram that is
  not alternating.
* `Diagram.PD.IsAlternating.mirror`: the mirror image of an alternating code is alternating.
* `Diagram.PD.IsDiagramOfSphere.coeff_jones_mul_nonneg_of_isAlternating`: two coefficients of the
  Jones polynomial of an alternating diagram of a knot whose exponents differ by a multiple of `4`
  do not have opposite signs.
* `Diagram.PD.jones_closureDiagram_torus_five_three`: the Jones polynomial
  `t ^ 4 + t ^ 6 - t ^ 10` of the closed braid diagram of the torus knot `T(5, 3)`.
* `Diagram.PD.IsDiagramOfSphere.not_isAlternating_torusKnot_five_three`: no diagram of the torus
  knot `T(5, 3)` is alternating.
-/

open scoped Manifold

open LaurentPolynomial

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation}

/-! ### Examples -/

/-- A link of `ℝ³` with a plane diagram without crossings has an alternating diagram: the code
without crossings. -/
theorem exists_isDiagramOf_isAlternating_of_crossingNumber_eq_zero
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    {D : PlaneDiagram k} (hD : D.IsDiagramOf L) (hc : D.crossingNumber = 0) :
    ∃ (P : PD) (o : P.Orientation), P.IsDiagramOf o L ∧ P.IsAlternating := by
  obtain ⟨P, o, hP, hl⟩ := exists_numCrossings_eq_zero k
  exact ⟨P, o, ⟨D, PD.presents_of_numCrossings_eq_zero P o D hP hl
    (D.crossingNumber_eq_zero_iff.1 hc), hD⟩, fun d => (Fin.cast hP d.1).elim0⟩

/-- The trivial link with `n` components has an alternating diagram: the diagram without
crossings. -/
theorem exists_isDiagramOf_unlink_isAlternating (n : ℕ) :
    ∃ (P : PD) (o : P.Orientation), P.IsDiagramOf o (Knot.unlink n) ∧ P.IsAlternating := by
  obtain ⟨D, hD, hc⟩ := Knot.exists_isDiagramOf_unlink_crossingNumber_eq_zero n
  exact exists_isDiagramOf_isAlternating_of_crossingNumber_eq_zero hD hc

/-- The unknot has an alternating diagram: the diagram without crossings. -/
theorem exists_isDiagramOf_unknot_isAlternating :
    ∃ (P : PD) (o : P.Orientation), P.IsDiagramOf o Knot.unknot ∧ P.IsAlternating := by
  obtain ⟨D, hD, hc⟩ := Knot.exists_isDiagramOf_unknot_crossingNumber_eq_zero
  exact exists_isDiagramOf_isAlternating_of_crossingNumber_eq_zero hD hc

/-- The left-handed trefoil has an alternating diagram: its standard diagram with three
crossings. -/
theorem exists_isDiagramOf_leftTrefoil_isAlternating :
    ∃ (P : PD) (o : P.Orientation), P.IsDiagramOf o Knot.leftTrefoil ∧ P.IsAlternating :=
  ⟨_, _, isDiagramOf_trefoilCode_leftTrefoil, by decide⟩

/-- The right-handed trefoil has an alternating diagram: the mirror image of the standard diagram
of the left-handed trefoil. -/
theorem exists_isDiagramOf_rightTrefoil_isAlternating :
    ∃ (P : PD) (o : P.Orientation), P.IsDiagramOf o Knot.rightTrefoil ∧ P.IsAlternating :=
  ⟨_, _, isDiagramOf_trefoilCode_leftTrefoil.mirror, by decide⟩

/-- The figure-eight knot has an alternating diagram: the 2-bridge diagram of the list `[2, 2]`,
with four crossings. -/
theorem exists_isDiagramOf_figureEight_isAlternating :
    ∃ (P : PD) (o : P.Orientation), P.IsDiagramOf o Knot.figureEight ∧ P.IsAlternating :=
  ⟨_, _, Knot.isDiagramOf_twoBridge_figureEightCurve Knot.figureEight fun _ => rfl, by decide⟩

/-- The Hopf link has an alternating diagram: its standard diagram with two crossings. -/
theorem exists_isDiagramOf_hopfLink_isAlternating :
    ∃ (P : PD) (o : P.Orientation), P.IsDiagramOf o Knot.hopfLink ∧ P.IsAlternating :=
  ⟨_, _, isDiagramOf_hopfCode_hopfLink, by decide⟩

/-- The mirror image of an alternating code is alternating. -/
theorem IsAlternating.mirror {D : PD} (h : D.IsAlternating) : D.mirror.IsAlternating :=
  fun d => congrArg (!·) (h d)

/-- The unknot has a diagram that is not alternating: the circle with two inner loops in which
the curve passes over at its first passage through one crossing and under at its first passage
through the other, so that it passes twice under in succession. -/
theorem exists_isDiagramOf_unknot_not_isAlternating :
    ∃ (P : PD) (o : P.Orientation), P.IsDiagramOf o Knot.unknot ∧ ¬ P.IsAlternating := by
  obtain ⟨comp, par, hm⟩ := Example.presents_twoLoopCode
  obtain ⟨D', -, -, hm'⟩ := hm.exists_crossingChange (0 : Fin 2)
  refine ⟨Example.twoLoopCode.crossingChange (0 : Fin 2),
    Example.twoLoopCodeOrientation.crossingChange (0 : Fin 2),
    ⟨D', ⟨comp, par, hm'⟩, D'.isDiagramOf_unknot_of_crossingNumber_le_two ?_⟩, by decide⟩
  rw [← hm'.numCrossings_eq]
  exact le_of_eq rfl

/-! ### The signs of the Jones polynomial -/

/-- Two coefficients of the Jones polynomial of an alternating diagram of a knot of the 3-sphere
whose exponents, in the variable `T = t ^ (1 / 2)`, differ by a multiple of `4` do not have
opposite signs. -/
theorem IsDiagramOfSphere.coeff_jones_mul_nonneg_of_isAlternating
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : P.IsDiagramOfSphere o K) (ha : P.IsAlternating) {a b : ℤ} (hab : 4 ∣ b - a) :
    0 ≤ (LinkPoly.jones P o).coeff a * (LinkPoly.jones P o).coeff b :=
  LinkPoly.coeff_jones_mul_nonneg_of_isAlternating P o h.isPlanar
    (isConnected_of_numComponents_eq_one P h.numComponents_eq) ha hab

/-! ### The torus knot `T(5, 3)` -/

/-- **The Jones polynomial of the torus knot `T(5, 3)`**, computed from the closure diagram of the
braid word `(σ₁ σ₂) ^ 5` on three strands: `t ^ 4 + t ^ 6 - t ^ 10`, in the variable
`T = t ^ (1 / 2)`. -/
theorem jones_closureDiagram_torus_five_three :
    LinkPoly.jones
        (Braid.closureDiagram
          (List.replicate 5 ((List.finRange (3 - 1)).map fun i => (i, true))).flatten)
        (Braid.closureOrientation _) = T 8 + T 12 - T 20 := by
  have hc : Braid.JonesEval.coeffs (2 + 1) (Braid.JonesEval.letters
      (List.replicate 5 ((List.finRange (3 - 1)).map fun i => (i, true))).flatten) =
      [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1] := by
    decide +kernel
  have hs : Braid.JonesEval.degShift 2 (Braid.JonesEval.letters
      (List.replicate 5 ((List.finRange (3 - 1)).map fun i => (i, true))).flatten) = 8 := by
    decide +kernel
  refine (Braid.jones_closureDiagram_eq 2 _).trans ?_
  rw [hc, hs]
  simp only [Braid.JonesEval.toLaurent_cons, Braid.JonesEval.toLaurent_nil]
  norm_num
  abel

/-- **No diagram of the torus knot `T(5, 3)` is alternating**: two coefficients of the Jones
polynomial of an alternating diagram of a knot whose exponents differ by a multiple of `4` do not
have opposite signs, while the Jones polynomial `t ^ 4 + t ^ 6 - t ^ 10` of the knot, in the
variable `T = t ^ (1 / 2)`, has the coefficient `1` of `T ^ 8` and the coefficient `-1` of
`T ^ 20`. -/
theorem IsDiagramOfSphere.not_isAlternating_torusKnot_five_three {h : Int.gcd 5 3 = 1}
    (hd : P.IsDiagramOfSphere o (Knot.torusKnot 5 3 h)) : ¬ P.IsAlternating := by
  intro ha
  have h1 := hd.coeff_jones_mul_nonneg_of_isAlternating ha (a := 8) (b := 20) (by norm_num)
  have h2 : P.IsDiagramOfSphere o (Knot.torusKnot ((5 : ℕ) : ℤ) ((3 : ℕ) : ℤ) h) := hd
  rw [h2.jones_eq
    (Knot.isDiagramOfSphere_closureDiagram_torusKnot (by norm_num) (by norm_num) h)
    (Knot.Link.IsotopicB.refl _), jones_closureDiagram_torus_five_three] at h1
  simp [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub] at h1

end PD

end Diagram
