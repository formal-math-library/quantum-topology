import Canon.Lemmas.HigherCat.Proofs.SegalDescent
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.FullyFaithful
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.LastEdges
import Canon.Lemmas.HigherFusion.Ribbon.Framings.StraightToFull
import Canon.Lemmas.HigherFusion.Ribbon.Framings.StraightToUnfolded
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.SolidlyFramedManifolds

/-!
# The solidly framed manifolds satisfy the Segal condition

The straightened constructible bundles are weakly equivalent both to the solidly framed manifolds
with walls and to the solidly framed bundles without folds, so the condition passes from the
manifolds to the bundles.

## Main results

* `HigherFusion.hasSegalSquares_framedManifolds`
* `HigherFusion.hasSegalSquares_unfoldedBundles`
-/

namespace HigherFusion

open CategoryTheory HigherCat CobordismProgram.Bisimplicial

/-- **The solidly framed manifolds with walls form an `∞`-category** (Ayala and Francis, Section 2):
their simplicial space satisfies the Segal condition. -/
theorem hasSegalSquares_framedManifolds : HasSegalSquares framedManifolds :=
  hasSegalSquares_of_isFullyFaithfulAt FibredBundle.isFullyFaithfulAt_toManifolds
    FibredBundle.surjective_mapπ₀_toManifolds (FibredBundle.spaces.hasSegalSquares
      FibredBundle.nonempty_unique_space fun _ => FibredBundle.isWeakEquivalence_lastEdge)

/-- **The solidly framed bundles without folds form an `∞`-category**: their simplicial space
satisfies the Segal condition. -/
theorem hasSegalSquares_unfoldedBundles : HasSegalSquares (unfoldedBundles ⋙ diag) :=
  (hasSegalSquares_iff_of_isWeakEquivalence isWeakEquivalence_straightToUnfolded).1
    ((hasSegalSquares_iff_of_isWeakEquivalence (isWeakEquivalence_straightToFull _)).2
      hasSegalSquares_framedManifolds)

end HigherFusion
