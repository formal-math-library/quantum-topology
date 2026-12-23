import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reversal.Mirror
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reversal.Monogon
import Canon.Published2.TrivalentRibbonGraph.HoleDegree
import Canon.Published2.TrivalentRibbonGraph.Mirror

/-!
# Mirror images and face paths of ribbon graphs

The proofs turn a trivalent ribbon graph into its mirror image, which has the opposite cyclic order
at every vertex, and count the oriented edges of the face path of a hole.  These are the official
mirror image and the official degree of the hole.

## Main results

* `Published2.Links.FockGoncharov.mirror_eq`
* `Published2.Links.FockGoncharov.faceLength_eq`
-/

namespace Published2.Links.FockGoncharov

variable {E : Type*} (Γ : FockGoncharov.TrivalentRibbonGraph E)

/-- **Mirror images.**  For every trivalent ribbon graph the mirror image of the proofs is the
official one. -/
theorem mirror_eq :
    ConjectureProofs.FGDuality.Reversal.mirror Γ = Published2.TrivalentRibbonGraph.mirror Γ :=
  rfl

/-- **Lengths of face paths.**  For every hole of a finite trivalent ribbon graph the number of
oriented edges of its face path, as counted in the proofs, is the official degree of the hole. -/
theorem faceLength_eq [Fintype E] [DecidableEq E] (p : Γ.Hole) :
    ConjectureProofs.FGDuality.Reversal.faceLength Γ p =
      Published2.TrivalentRibbonGraph.holeDegree Γ p := by
  simp only [ConjectureProofs.FGDuality.Reversal.faceLength,
    Published2.TrivalentRibbonGraph.holeDegree, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.sum_boole]

end Published2.Links.FockGoncharov
