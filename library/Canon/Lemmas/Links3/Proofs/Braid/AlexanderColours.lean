import Canon.Bridge.Proofs.Braid.Group
import Canon.Other.Proofs.Lemmas.Braid.Markov.Invariant
import Canon.Published3.Braid.AlexanderQuandle
import Canon.Published3.Braid.ClosureColourings

/-!
# The Alexander rule for the colours of a braid is a Hurwitz action

In the proof that the number of colourings of a closed braid is an invariant, the colours are
elements of a commutative ring `R` with a unit `t`, and a generator of the braid group acts on them
by the Alexander rule. This is the Hurwitz action for the Alexander quandle on `R`.

## Main results

* `Published3.Links.AlexanderColours.colourStep_eq`: the rule at a generator is a Hurwitz move.
* `Published3.Links.AlexanderColours.colourAction_eq`: the actions of the braid group agree.
* `Published3.Links.AlexanderColours.numColourings_eq`: the numbers of colourings agree.
-/

namespace Published3.Links.AlexanderColours

open Canon.BraidGroup

variable {n : ℕ} {R : Type*} [CommRing R] (t : Rˣ)

/-- The Alexander rule at a generator is the Hurwitz move for the Alexander quandle. -/
theorem colourStep_eq (i : Fin (n - 1)) :
    colourStep t i = letI := alexanderQuandle R t; hurwitzMove R i := by
  ext x p
  show (if p = left i then x (left i) + t * (x (right i) - x (left i))
    else if p = right i then x (left i) else x p) =
    if p.val = i.val then t * x (right i) + (1 - t) * x (left i)
    else if p.val = i.val + 1 then x (left i) else x p
  simp only [Fin.ext_iff, left, right]
  split_ifs
  exacts [by ring, rfl, rfl]

/-- The action of braids on colourings by the Alexander rule is the Hurwitz action for the Alexander
quandle. -/
theorem colourAction_eq (β : Braid.BraidGroup n) :
    colourAction t (Bridge.Braid.groupEquiv n β) =
      letI := alexanderQuandle R t; hurwitzAction n R β := by
  let := alexanderQuandle R t
  have h : (colourAction t).comp (Bridge.Braid.groupEquiv n).toMonoidHom = hurwitzAction n R :=
    Braid.BraidGroup.hom_ext fun i => (congrArg _ (Bridge.Braid.groupEquiv_σ i)).trans
      ((colourAction_σ t i).trans ((colourStep_eq t i).trans (Braid.BraidGroup.lift_σ ..).symm))
  exact DFunLike.congr_fun h β

/-- The number of colourings fixed by a braid is the number of colourings of its closure by the
Alexander quandle. -/
theorem numColourings_eq (β : Braid.BraidGroup n) :
    numColourings t (Bridge.Braid.groupEquiv n β) =
      letI := alexanderQuandle R t; numClosureColourings R β := by
  rw [numColourings, colourAction_eq]
  rfl

end Published3.Links.AlexanderColours
