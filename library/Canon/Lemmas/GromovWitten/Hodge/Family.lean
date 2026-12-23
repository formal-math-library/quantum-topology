/-
The laws of the Chern classes of the Hodge bundle.
-/
import Canon.Lemmas.GromovWitten.Forget.HodgeClass
import Canon.Lemmas.GromovWitten.Hodge.GlueTotal
import Canon.Lemmas.GromovWitten.Hodge.JoinTotal
import Canon.Lemmas.GromovWitten.Hodge.Relabel
import Canon.Lemmas.GromovWitten.Mumford.HodgeFamily

/-!
# The laws of the Chern classes of the Hodge bundle

The Chern classes `λ_j` of the Hodge bundle over the Deligne–Mumford spaces do not depend on the
labels, are pulled back when a point is forgotten, and at a node they are those of the curve without
the node.

## Main results

* `GromovWitten.isHodgeFamily_hodgeClass`.
-/

open FurtherTheory.DeligneMumford

noncomputable section

namespace GromovWitten

/-- **The Chern classes of the Hodge bundle** have the laws of Hodge classes. -/
theorem isHodgeFamily_hodgeClass : IsHodgeFamily data hodgeClass where
  zero _ _ := hodgeClass_zero
  isPureDegree _ _ := isPureDegree_hodgeClass
  eq_zero _ _ _ _ := hodgeClass_eq_zero
  relabel g n hg σ j := (congrArg (evenPullback · (hodgeClass g n j)) (relabel_eq σ)).trans
    (evenPullback_relabelMap_hodgeClass σ hg j)
  forget := evenPullback_forget_hodgeClass
  glueSep g n _ _ _ _ h h' hg₁ hg₂ j :=
    (congrArg (evenPullback · (hodgeClass g n j)) (glueSep_eq h h')).trans
      (evenPullback_glueSepMap_hodgeClass h h' hg₁ hg₂ j)
  glueNonsep g n _ h hg j := (congrArg (evenPullback · (hodgeClass g n j)) (glueNonsep_eq h)).trans
    (evenPullback_glueNonsepMap_hodgeClass h hg j)

end GromovWitten
