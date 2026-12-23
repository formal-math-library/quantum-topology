import Canon.Lemmas.SharedLemmasB.Proofs.PlaneDiagram.Basic
import Canon.Other.Proofs.Lemmas.Knot.PlaneDiagram
import Canon.Published3.Diagram.HeightLift

/-!
# The link over a plane diagram

`Canon.PlaneDiagram.toLink` lifts a plane diagram of period one by one particular height,
`Canon.PlaneDiagram.height`.  The official `Published3.heightLift` lifts a plane diagram of period
`2π` by any heights that fit its crossings.  After the change of parameter the first link is the
second one for these heights.
-/

open Real
open scoped ContDiff

namespace Published3.Links.PlaneDiagram

open SharedLemmasB.PlaneDiagram

variable {n : ℕ} (D : Diagram.PlaneDiagram n)

/-- The heights that the proofs choose for a plane diagram, with period `2π`, fit its crossings. -/
theorem isCompatibleHeight_height :
    IsCompatibleHeight D fun i t => (toPeriodOne D).height i (t / (2 * π)) where
  contDiff i := ((toPeriodOne D).contDiff_height i).comp (by fun_prop)
  periodic i t := by
    have h : (t + 2 * π) / (2 * π) = t / (2 * π) + 1 := by field_simp
    dsimp only
    rw [h, (toPeriodOne D).periodic_height i]
  isOver_iff i j s t h hne := by
    have hc (t : ℝ) : 2 * π * (t / (2 * π)) = t := mul_div_cancel₀ t (by positivity)
    have hcurve : (toPeriodOne D).curve i (s / (2 * π)) =
        (toPeriodOne D).curve j (t / (2 * π)) := by
      simp only [toPeriodOne, hc, h]
    have hne' : ¬ Canon.SameParam (i, s / (2 * π)) (j, t / (2 * π)) := fun h' =>
      hne (sameParam_div_iff.1 h')
    have hover (i : Fin n) (t : ℝ) : (toPeriodOne D).IsOver i (t / (2 * π)) ↔ D.IsOver i t := by
      simp only [toPeriodOne, hc]
    refine ⟨fun ho => (toPeriodOne D).height_lt (p := (i, s / (2 * π))) (q := (j, t / (2 * π)))
      hcurve hne' ((hover i s).2 ho), fun hlt => ?_⟩
    by_contra ho
    refine hlt.asymm ((toPeriodOne D).height_lt (p := (j, t / (2 * π))) (q := (i, s / (2 * π)))
      hcurve.symm (fun h' => hne' h'.symm) ((hover j t).2 ?_))
    exact not_not.1 fun ho' => ho ((D.isOver_xor h hne).2 ho')

/-- **The links over a plane diagram agree**: the link of period one over a plane diagram is the
official link over it, for the heights that the proofs choose. -/
theorem toLink_toPeriodOne :
    (toPeriodOne D).toLink = (heightLift (isCompatibleHeight_height D)).toPeriodOne := by
  unfold Canon.PlaneDiagram.toLink Knot.Link.toPeriodOne
  congr 1
  funext i t
  have hc : 2 * π * t / (2 * π) = t := mul_div_cancel_left₀ t (by positivity)
  change _ = !₂[D i (2 * π * t) 0, D i (2 * π * t) 1,
    (toPeriodOne D).height i (2 * π * t / (2 * π))]
  rw [hc]
  rfl

end Published3.Links.PlaneDiagram
