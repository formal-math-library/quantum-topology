/-
The instanton homology of a web with an embedded bridge is zero.
-/
import Canon.Lemmas.FurtherProofs.EmbeddedBridge.NoFlat
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Vanishing
import Canon.Lemmas.FurtherProofs.WebHomology.SharpIrreducible

/-!
# Webs with an embedded bridge have no instanton homology

No connection is flat over a web with an embedded bridge and the Hopf link.  So the group `J♯` of
the web is zero, for all data.

## Main results

* `FurtherProofs.EmbeddedBridge.subsingleton_homology`: webs over which no connection is flat.
* `FurtherProofs.EmbeddedBridge.subsingleton_of_isEmbeddedBridge`
-/

open scoped Manifold
open InstantonWeb FurtherProofs.Orbifold.Official FurtherProofs.WebHomology

namespace FurtherProofs.EmbeddedBridge

variable {K : Web} {a : SharpData K}

/-- **Webs without flat connections** have no instanton homology. -/
theorem subsingleton_homology (h : ∀ (c : MarkedConnection a.data.atlas (markedBall a.radius)
      (hopfArc a.radius)) b, (quaternionBundle a.data.metric a.data.isOriented a.data.convex_domain
        c.isConnection).IsConnection b → ∃ i j q, (quaternionBundle a.data.metric a.data.isOriented
          a.data.convex_domain c.isConnection).curvature b i j q ≠ 0) :
    Subsingleton a.homology := by
  have : ConnectedSpace ThreeSphere := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  exact Orbifold.Official.subsingleton_homology a.data a.data.convex_domain (isFree_data a) h

/-- **A web with an embedded bridge** has no instanton homology. -/
theorem subsingleton_of_isEmbeddedBridge {e : K.Edge} (he : K.IsEmbeddedBridge e) :
    Subsingleton a.homology :=
  subsingleton_homology fun _ _ => exists_curvature_ne_zero _ _ _ _ he a.ball.2

end FurtherProofs.EmbeddedBridge
