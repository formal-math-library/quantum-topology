/-
One tower modulo two in every Spin^c structure of every rational homology sphere.
-/
import Canon.Lemmas.FloerTheory.MeridianDescent.Proofs.Descent
import Canon.Lemmas.FloerTheory.MirrorDegree.Proofs.Family

/-!
# The towers of the mirror arguments

The hypothesis on `HF^∞` modulo two of the mirror arguments holds: each structure of a rational
homology sphere has one tower.

Ozsváth–Szabó, *Holomorphic disks and three-manifold invariants: properties and applications*,
Theorem 10.1.

## Main results

* `FloerTheory.MirrorDegree.haveInfinityTowers`: one tower on every diagram of positive genus.
-/

open scoped Manifold ContDiff
open HeegaardFloer

noncomputable section

namespace FloerTheory.MirrorDegree

/-- **Every structure of a rational homology sphere has one tower modulo two.** -/
theorem haveInfinityTowers : HaveInfinityTowers :=
  fun D t hY hg => MeridianDescent.holdsForGenericPath_infinity_equiv_laurent hY t D hg

end FloerTheory.MirrorDegree

end
