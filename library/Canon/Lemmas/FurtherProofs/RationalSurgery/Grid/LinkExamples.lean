/-
The grid diagrams of the unknot and of the Hopf link: their standard links.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Grid.NearGrid
import Canon.Lemmas.Grid.UnknotTwo

/-!
# The links of two small grid diagrams

The standard link of the grid diagram of grid number two, `Grid.Diagram.unknotTwo`, is isotopic to
the standard unknot, and the standard link of the grid diagram `Grid.Diagram.hopfFour` of grid
number four is isotopic to the standard Hopf link `Knot.hopfLink`, the one whose two circles have
linking number `-1`.

Both diagrams have components with two columns only, so that their standard links are isotopic to
their round links (`Grid.Diagram.isotopic_gridLink_roundLink`), made of ellipses through the
centres of the decorated squares at the height `sin 2s`.  The round link of the first diagram is
joined to the plane circle by a segment of curves whose projections are round circles.  The round
link of the second is joined by a vertical motion to a copy of the Hopf link, which is the image
of the standard one under a linear map, a translation and a change of the base points.

## Main results

* `Grid.Diagram.isotopic_gridLink_unknotTwo`: the link of the diagram of grid number two is the
  unknot.
-/

open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Grid

namespace Diagram

open _root_.Grid.Diagram

/-! ### The grid diagram of the unknot -/

theorem unknotTwo_next_zero : unknotTwo.next 0 = 1 := by decide

theorem unknotTwo_X_zero : unknotTwo.X 0 = 1 := by decide

theorem unknotTwo_O_zero : unknotTwo.O 0 = 0 := rfl

theorem unknotTwo_next_next (i : Fin 2) : unknotTwo.next (unknotTwo.next i) = i := by
  revert i
  decide

theorem unknotTwo_injective : Function.Injective (unknotTwo.comp ∘ ![0]) :=
  Function.injective_of_subsingleton _

theorem unknotTwo_bijective : Function.Bijective (unknotTwo.comp ∘ ![0]) := by
  decide

theorem unknotTwo_minimalPeriod (k : Fin 1) :
    Function.minimalPeriod unknotTwo.next ((![0] : Fin 1 → Fin 2) k) = 2 :=
  minimalPeriod_eq_two unknotTwo (unknotTwo_next_next _)

theorem unknotTwo_width (k : Fin 1) :
    |((unknotTwo.next ((![0] : Fin 1 → Fin 2) k) : ℕ) : ℝ) -
      (((![0] : Fin 1 → Fin 2) k : Fin 2) : ℕ)| ≤ 2 := by
  fin_cases k
  simp [unknotTwo_next_zero]

theorem unknotTwo_height (k : Fin 1) :
    |((unknotTwo.X ((![0] : Fin 1 → Fin 2) k) : ℕ) : ℝ) -
      ((unknotTwo.O ((![0] : Fin 1 → Fin 2) k) : Fin 2) : ℕ)| ≤ 2 := by
  fin_cases k
  simp [unknotTwo_X_zero, unknotTwo_O_zero]

theorem unknotTwo_roundCurve (s : ℝ) :
    unknotTwo.roundCurve 0 s = !₂[1 - (Real.cos s + Real.sin s) / 2,
      1 + (Real.cos s - Real.sin s) / 2, Real.sin (2 * s)] := by
  ext j
  fin_cases j
  · simp [roundCurve, unknotTwo_next_zero]
    ring
  · simp [roundCurve, unknotTwo_X_zero, unknotTwo_O_zero]
    ring
  · simp [roundCurve]

/-- The round link of the grid diagram of the unknot. -/
noncomputable def unknotRound :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  unknotTwo.roundLink ![0] unknotTwo_injective unknotTwo_minimalPeriod unknotTwo_width
    unknotTwo_height

theorem unknotRound_apply (k : Fin 1) (s : ℝ) :
    unknotRound k s = !₂[1 - (Real.cos s + Real.sin s) / 2,
      1 + (Real.cos s - Real.sin s) / 2, Real.sin (2 * s)] := by
  rw [Subsingleton.elim k 0]
  exact unknotTwo_roundCurve s

theorem unknot_apply (k : Fin 1) (s : ℝ) :
    Knot.unknot k s = !₂[Real.cos s, Real.sin s, 0] := rfl

/-- A linear map of the plane of the form `(x, y) ↦ (p x - r y, r x + p y)` with
`p = (3 a - 1) / 2` and `r = (1 - a) / 2` is injective. -/
theorem eq_zero_of_similarity {a x y : ℝ}
    (h0 : (3 * a - 1) / 2 * x - (1 - a) / 2 * y = 0)
    (h1 : (1 - a) / 2 * x + (3 * a - 1) / 2 * y = 0) : x = 0 ∧ y = 0 := by
  have hpos : 0 < ((3 * a - 1) / 2) ^ 2 + ((1 - a) / 2) ^ 2 := by
    nlinarith [sq_nonneg (5 * a - 2)]
  have hx : (((3 * a - 1) / 2) ^ 2 + ((1 - a) / 2) ^ 2) * x = 0 := by
    linear_combination (3 * a - 1) / 2 * h0 + (1 - a) / 2 * h1
  have hy : (((3 * a - 1) / 2) ^ 2 + ((1 - a) / 2) ^ 2) * y = 0 := by
    linear_combination (3 * a - 1) / 2 * h1 - (1 - a) / 2 * h0
  exact ⟨(mul_eq_zero.1 hx).resolve_left hpos.ne', (mul_eq_zero.1 hy).resolve_left hpos.ne'⟩

/-- The round link of the grid diagram of the unknot is isotopic to the standard unknot: the
projection of every curve of the segment between them is a round circle. -/
theorem isotopic_unknotRound_unknot : unknotRound.IsotopicB Knot.unknot := by
  refine Knot.Link.isotopic_of_segment unknotRound Knot.unknot (fun a _ k t h => ?_)
    (fun a _ i j s t h => ?_)
  · have hR : DifferentiableAt ℝ (unknotRound k) t :=
      (unknotRound.contDiff k).differentiable (by simp) t
    have hU : DifferentiableAt ℝ (Knot.unknot k) t :=
      (Knot.unknot.contDiff k).differentiable (by simp) t
    have dR0 : deriv (fun s => unknotRound k s 0) t = -((-Real.sin t + Real.cos t) / 2) := by
      simp only [unknotRound_apply]
      exact ((((Real.hasDerivAt_cos t).add (Real.hasDerivAt_sin t)).div_const 2).const_sub
        1).deriv
    have dR1 : deriv (fun s => unknotRound k s 1) t = (-Real.sin t - Real.cos t) / 2 := by
      simp only [unknotRound_apply]
      exact ((((Real.hasDerivAt_cos t).sub (Real.hasDerivAt_sin t)).div_const 2).const_add
        1).deriv
    have dU0 : deriv (fun s => Knot.unknot k s 0) t = -Real.sin t := by
      simp only [unknot_apply]
      exact (Real.hasDerivAt_cos t).deriv
    have dU1 : deriv (fun s => Knot.unknot k s 1) t = Real.cos t := by
      simp only [unknot_apply]
      exact (Real.hasDerivAt_sin t).deriv
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      deriv_euclidean_apply hR, deriv_euclidean_apply hU, dR0, dR1, dU0, dU1] at h0 h1
    obtain ⟨hs, hc⟩ := eq_zero_of_similarity (a := a) (x := -Real.sin t) (y := Real.cos t)
      (by linear_combination h0) (by linear_combination h1)
    have e := Real.sin_sq_add_cos_sq t
    rw [hc, neg_eq_zero.1 hs] at e
    norm_num at e
  · refine ⟨Subsingleton.elim i j, ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unknotRound_apply, unknot_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    obtain ⟨hc, hs⟩ := eq_zero_of_similarity (a := a) (x := Real.cos s - Real.cos t)
      (y := Real.sin s - Real.sin t) (by linear_combination h0) (by linear_combination h1)
    exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (sub_eq_zero.1 hc) (sub_eq_zero.1 hs)

/-- **The standard link of the grid diagram of the unknot is the unknot**, up to isotopy. -/
theorem isotopic_gridLink_unknotTwo :
    (unknotTwo.gridLink ![0] unknotTwo_injective).IsotopicB Knot.unknot :=
  (isotopic_gridLink_roundLink unknotTwo ![0] unknotTwo_injective unknotTwo_minimalPeriod
    unknotTwo_width unknotTwo_height).trans isotopic_unknotRound_unknot

end Diagram

end FurtherProofs.RationalSurgery.Grid
