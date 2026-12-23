import Canon.FiniteGauge.UntwistedPartitionFunction
import Canon.Lemmas.FiniteGauge.BundleClassIntegral
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.GroupTier

/-!
# The mass of the flat bundles of a closed manifold

The function `UniversalPairing.groupMass G` of the closed oriented manifolds, an integral over the
path transports with values in `G`, is the official partition function of the untwisted gauge theory
with group `G`, a sum over the isomorphism classes of principal `G`-bundles.

## Main results

* `Published2.Links.FiniteGauge.groupMass_eq`
-/

open CategoryTheory

namespace Published2.Links.FiniteGauge

open _root_.FiniteGauge BordismB

/-- On a locally path-connected and semilocally simply connected space the official partition
function is the integral of `1` over the flat bundles. -/
theorem untwistedPartitionFunction_eq_bundleIntegral (G : Type) [Group G] {X : Type}
    [TopologicalSpace X] [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X) :
    untwistedPartitionFunction G X =
      bundleIntegral ∅ Set.univ fun _ : PathTransport X G => 1 := by
  rw [← finsum_isoClass_eq_bundleIntegral hX _ (fun _ _ => rfl) (fun _ => 1) fun _ _ => rfl]
  refine finsum_congr fun c => ?_
  conv_lhs => rw [← Quotient.out_eq c]
  rfl

/-- The integral of `1` over the flat bundles is a real number. -/
theorem ofReal_re_bundleIntegral (G : Type) [Group G] (X : Type) [TopologicalSpace X] :
    ((bundleIntegral ∅ Set.univ fun _ : PathTransport X G => 1).re : ℂ) =
      bundleIntegral ∅ Set.univ fun _ : PathTransport X G => 1 := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (bundleIntegral ∅ Set.univ fun _ : PathTransport X G => 1) = r :=
    ⟨_, (finsum_congr fun c => by simp).trans
      (AddMonoidHom.map_finsum_of_injective Complex.ofRealHom.toAddMonoidHom
        Complex.ofReal_injective fun c : Quotient (gaugeSetoid ∅ (Set.univ : Set
          (PathTransport X G))) => 1 / (Nat.card {k : X → G // (∀ x ∈ (∅ : Set X), k x = 1) ∧
            c.out.1.gauge k = c.out.1} : ℝ)).symm⟩
  rw [hr, Complex.ofReal_re]

/-- For every group `G` and every closed oriented manifold `X` the mass `groupMass G` of the class
of `X`, a real number, is the official partition function of the untwisted gauge theory on `X`. -/
theorem groupMass_eq (G : Type) [Group G] {m : ℕ} (X : ClosedOrientedManifold m) :
    (UniversalPairing.groupMass G (.mk X) : ℂ) = untwistedPartitionFunction G X.carrier := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin m)) X.carrier
  rw [untwistedPartitionFunction_eq_bundleIntegral G
    (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin m)) X.carrier)]
  exact ofReal_re_bundleIntegral G X.carrier

end Published2.Links.FiniteGauge
