import Canon.FiniteGauge.UntwistedPartitionFunction
import Canon.Lemmas.FiniteGauge.BundleClassIntegral
import Canon.Lemmas.FieldTheoryResults.UniversalPairing.FiniteGroupCount

/-!
# The mass of the flat bundles on a closed manifold

The mass `FieldTheoryResults.UniversalPairing.bundleMass G X` is an integral over the gauge classes of flat
bundles, written as path transports.  It is the official partition function of the untwisted gauge
theory with group `G`, the sum over the isomorphism classes of principal bundles.

## Main results

* `Published3.Links.bundleMass_eq_untwistedPartitionFunction`
-/

open BordismB CategoryTheory

namespace Published3.Links

/-- **The mass of the flat bundles.** The mass of the flat `G`-bundles on a closed manifold is the
value of the partition function of the untwisted gauge theory with group `G`. -/
theorem bundleMass_eq_untwistedPartitionFunction (G : Type) [Group G] {m : ℕ}
    (X : ClosedOrientedManifold (m + 1)) :
    FieldTheoryResults.UniversalPairing.bundleMass G X =
      FiniteGauge.untwistedPartitionFunction G X.carrier := by
  have : LocallyPathConnectedSpace X.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (m + 1))) X.carrier
  have hX : SemilocallySimplyConnected X.carrier :=
    ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin (m + 1))) X.carrier
  have h : FiniteGauge.untwistedPartitionFunction G X.carrier =
      ∑ᶠ c : Quotient (isIsomorphicSetoid (FiniteGauge.PrincipalBundleB G X.carrier)),
        1 / (Nat.card (Aut c.out) : ℂ) := finsum_congr fun c => by
    conv_lhs => rw [← Quotient.out_eq c]
    rfl
  rw [h]
  exact (FiniteGauge.finsum_isoClass_eq_bundleIntegral hX (fun _ => 1) (fun _ _ => rfl)
    (fun _ => 1) fun _ _ => rfl).symm

end Published3.Links
