import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.ChainSystems
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Relations.ModelRelations
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Twists.Braid

/-!
# The relations on the standard surface

The twists of the configuration of the standard surface satisfy the relations of Wajnryb's
presentation in genus three and more: twists about curves that cross once braid, twists about
disjoint curves commute, and the chain, lantern and hyperelliptic relations hold.

## Main results

* `FurtherProofs.DInvariant.Canon.StandardSurface.TwistPairs.relations`
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Canon.StandardSurface

open _root_.Canon.StandardSurface

open FurtherProofs.DInvariant

open Canon.HandlebodyProfile

variable {g : ℕ} (D : TwistPairs g)

/-- The twists of the configuration satisfy the relations. -/
theorem TwistPairs.relations (hg : 3 ≤ g) : _root_.Surface.Wajnryb.Relations g D.twist := by
  have := (closedOriented g).isOfType.compactSpace
  have hs := fun n (hn : n ≤ 2 * g) => isSimpleClosedCurve_stdCurve (g := g) (by omega) hn
  have hc := isCurveChain_stdCurve (g := g) (by omega)
  have hT : ∀ n ≤ 2 * g, _root_.Surface.IsLeftDehnTwist (closedOriented g).orientation
      (stdCurve g n) (D.twist n) := D.isLeftDehnTwist
  exact
  { three_le := hg
    braid := fun i hi hi' => (hT i (by omega)).braid (hT (i + 1) hi') (hs i (by omega)) (hs _ hi')
      (Surface.Wajnryb.crossOnce_chain hc hi hi')
    comm := fun i j hi hij hj => (hT i (by omega)).commute (hT j hj) (hs j hj)
      (Surface.Wajnryb.disjoint_chain hc hi (by omega) (by omega) hj (by omega))
    braid_zero := (hT 0 (by omega)).braid (hT 4 (by omega)) (hs 0 (by omega)) (hs 4 (by omega))
      (crossOnce_stdCurve_zero (by omega))
    comm_zero := fun i hi hi4 hig => (hT 0 (by omega)).commute (hT i hig) (hs i hig)
      (disjoint_stdCurve_zero (by omega) hi hi4 hig)
    chain := D.chain hg
    lantern := D.lantern hg
    hyper := D.commute_hyper (by omega) }

end FurtherProofs.DInvariant.Canon.StandardSurface

end
