import Canon.Export.CGP.TwistPower
import Canon.Lemmas.Links2.Proofs.RibbonGraph.SlicedFunctor
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.NetworkValue

/-!
# Diagrams of ribbon graphs coloured by weight modules

The proofs draw ribbon graphs coloured by weight modules of the unrolled quantum group of `sl(2)` by
sliced diagrams `Canon.UnrolledWeightModule.WeightDiagram`, and
`Canon.UnrolledWeightModule.fullTurns` is the diagram of one strand with any number of full turns.
The official ribbon graphs are the expressions `RibbonDiagramB` in elementary graphs, and the
strands with full twists are `Export.twistPower`.

## Main definitions and results

* `Published2.Links.WeightDiagram.graphEquiv`: the isotopy classes of both kinds of diagrams are the
  same.
* `Published2.Links.WeightDiagram.graphEquiv_twistPower`: the strands with full turns agree.
-/

open CategoryTheory MonoidalCategory
open RibbonDiagramB (GraphCat)
open RibbonDiagramB.OtherBridge (line sliced)
open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory
open Skein.RibbonLevel (fullTurnWord isPath_fullTurnWord)

noncomputable section

namespace Published2.Links.WeightDiagram

variable {r : ℕ} [r.AtLeastTwo]

/-- **Diagrams coloured by weight modules.** For all rows `X` and `Y` of signed weight modules the
isotopy classes of official ribbon graphs from `X` to `Y` are those of the sliced diagrams between
the lines of the entries of the rows. -/
def graphEquiv (X Y : GraphCat (UnrolledWeightModule r)) :
    (X ⟶ Y) ≃ Quotient (isotopySetoid (Coupon := CouponColour (UnrolledWeightModule r))
      (line X).ends (line Y).ends) :=
  (Functor.FullyFaithful.ofFullyFaithful
    (RibbonGraph.sliceFunctor (UnrolledWeightModule r))).homEquiv

variable (V : UnrolledWeightModule r)

/-- One strand coloured by a weight module. -/
abbrev strand : FreeMonoidalCategory (UnrolledWeightModule r × Bool) := .of (V, true)

/-- One full twist of a strand is drawn by one full turn. -/
theorem sliced_twist (o : Bool) :
    sliced (if o then RibbonDiagramB.twist (strand V) else RibbonDiagramB.twistInv (strand V)) =
      homMk (X := line (strand V)) (Y := line (strand V))
        ⟨fullTurnWord o [(V, true)], isPath_fullTurnWord o [(V, true)]⟩ := by
  have ht : (RibbonCategory.twist (line (strand V))).hom =
      homMk (X := line (strand V)) (Y := line (strand V))
        ⟨fullTurnWord true [(V, true)], isPath_fullTurnWord true [(V, true)]⟩ := by
    obtain ⟨h, h', e⟩ := Skein.RibbonLevel.wordIsotopic_fullTurnWord_true
      (Coupon := CouponColour (UnrolledWeightModule r)) [(V, true)]
    exact (Quotient.sound e).symm
  cases o
  · refine ((Iso.eq_inv_comp _).2 ?_ |>.trans (Category.comp_id _)).symm
    rw [ht]
    obtain ⟨h, h', e⟩ := Skein.RibbonLevel.wordIsotopic_fullTurnWord_cancel
      (Coupon := CouponColour (UnrolledWeightModule r)) true [(V, true)]
    exact Quotient.sound e
  · exact ht

/-- Full twists of a strand, one after the other, are drawn by full turns. -/
theorem sliced_iterate (o : Bool) (n : ℕ) :
    sliced ((fun T => RibbonDiagramB.comp T (if o then RibbonDiagramB.twist (strand V) else
        RibbonDiagramB.twistInv (strand V)))^[n] (RibbonDiagramB.id (strand V))) =
      homMk (X := line (strand V)) (Y := line (strand V))
        (UnrolledWeightModule.fullTurns o V n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact congrArg₂ (· ≫ ·) ih (sliced_twist V o)

/-- **Full turns of a strand.** For every weight module `V` and every natural number `n`, the strand
of colour `V` with `n` full turns, positive or negative ones, is the official strand with `n` or
`-n` full twists. -/
theorem graphEquiv_twistPower (o : Bool) (n : ℕ) :
    graphEquiv (strand V) (strand V)
        (GraphCat.homMk (Export.twistPower (strand V) (if o then n else -n))) =
      Quotient.mk _ (UnrolledWeightModule.fullTurns o V n) := by
  refine Eq.trans (congrArg sliced ?_) (sliced_iterate V o n)
  rcases n.eq_zero_or_pos with rfl | hn
  · cases o <;> rfl
  · cases o <;> simp [Export.twistPower, hn.ne']

end Published2.Links.WeightDiagram
