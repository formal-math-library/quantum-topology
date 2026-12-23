import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.MirrorDegree.Proofs.Family
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryCounts.Proofs.TowerCount

/-!
# The towers of the mirror arguments

The hypothesis on `HF^∞` modulo two of the mirror arguments holds: each structure of a rational
homology sphere has one tower.

Ozsváth–Szabó, *Holomorphic disks and three-manifold invariants: properties and applications*,
Theorem 10.1.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.MirrorDegree.haveInfinityTowers`: one tower on every diagram
  of positive genus. -/

open scoped Manifold ContDiff

open HeegaardFloer

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.MirrorDegree

/-- **Every structure of a rational homology sphere has one tower modulo two.** -/
theorem haveInfinityTowers : HaveInfinityTowers :=
  fun D t hY hg => DInvariant.SurgeryCounts.holdsForGenericPath_infinity_equiv_laurent hY t D hg

end FurtherProofs.DInvariant.FloerTheory.MirrorDegree

end
