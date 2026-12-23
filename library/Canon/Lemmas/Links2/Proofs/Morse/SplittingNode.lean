import Canon.Lemmas.Links2.Proofs.Morse.HeegaardFlow
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.SplittingNode

/-!
# The genus of a middle surface

The proofs join Heegaard splittings to a graph, whose nodes are flows with a middle surface.  The
genus of a node is the official genus of the Heegaard splitting given by a function of the flow.

## Main result

* `Published2.Links.Morse.splittingNode_genus_eq`
-/

open scoped Manifold

namespace Published2.Links.Morse

/-- The genus of a flow with a middle surface is the official genus of each function for which the
field of the flow is gradient-like.  Such functions exist, by `exists_isHeegaardFlow`. -/
theorem splittingNode_genus_eq {M : Canon.ClosedOrientedManifold 3} (N : Canon.SplittingNode M)
    {f : M.carrier → ℝ} (h : Published2.Morse.IsGradientLike (𝓡 3) f N.flow.field) :
    N.genus = Published2.Morse.splittingGenus f :=
  N.coe_genus.trans (genus_eq_splittingGenus N.flow.toLinearZeroFlow h)

end Published2.Links.Morse
