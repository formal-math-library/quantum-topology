import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityLarge.Field.Proofs.LargeCount
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.Towers

/-!
# One tower over the integers from signed inequalities of frames

Large surgeries on Seifert framed tubes carry, modulo every prime, as many times the towers as the
coefficient, once the counts are subadditive in surgery triangles.  So the signed inequalities of
frames at the odd primes are all that is needed for one tower over the integers.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.hasInfinityTowers_of_signedTriangles`: the
  towers.
-/

open scoped Manifold ContDiff

open HeegaardFloer FloerAnalysis FloerAnalysis.Surgery Manifold3
  FurtherProofs.DInvariant.FloerTheory.InfinityPrime

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityLarge

/-- **One tower over the integers**, from signed inequalities of frames at the odd primes. -/
theorem hasInfinityTowers_of_signedTriangles
    (hsigned : ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
      [RiemannSurface S] [Nonempty S] [CompactSpace S] {n : ℕ} (F : TriangleFrame S n),
      HasSignedTriangles F q)
    {M : BordismB.ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    (hM : IsRationalHomologySphere (𝓡 3) M.carrier)
    (t : Manifold.VectorFieldClass (𝓡 3) M.carrier) : HasInfinityTowers M.orientation t :=
  InfinityPrime.hasInfinityTowers (fun _ hq hne Y N K T u _ hY ho hu hc hN =>
    mul_primeCount_le Y (fun _ _ _ _ _ _ h => haveMatchedHomologies_of_step h) hq
      (primeCount_triangle hq (hsigned _ hq hne) fun W hW =>
        have : ConnectedSpace W.carrier := hW.2.2.2.2.1
        exists_hasPrimeCount hW fun _ _ _ h => haveMatchedHomologies_of_step h)
      N u hY ho hu hc hN) hsigned hM t

end FurtherProofs.DInvariant.FloerTheory.InfinityLarge

end
