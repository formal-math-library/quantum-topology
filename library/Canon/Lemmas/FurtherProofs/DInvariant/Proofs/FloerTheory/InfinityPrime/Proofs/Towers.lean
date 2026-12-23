import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.Triangle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryCounts.Proofs.PrimeTowers

/-!
# One tower over the integers from signed triangles

Steps between stages match the homologies, so the numbers of towers modulo the primes exist, and
the signed inequalities of frames make them subadditive in surgery triangles.  With the bound on
large surgeries at odd primes, every structure of a rational homology sphere has one tower.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.hasInfinityTowers`: the towers.
-/

open scoped Manifold ContDiff

open HeegaardFloer FloerAnalysis FloerAnalysis.Surgery Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityPrime

/-- **One tower over the integers**, from large surgeries on Seifert framed tubes and signed
inequalities of frames, at the odd primes. -/
theorem hasInfinityTowers
    (hlarge : ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ (Y N : BordismB.ClosedOrientedManifold 3)
      (K : Knot.Link (𝓡 3) Y.carrier 1) (T : Knot.Tube K) (u : C(↥K.complement, Circle)) (c : ℕ),
      IsRationalHomologySphere (𝓡 3) Y.carrier → T.PreservesOrientation Y.orientation →
      InfinityLarge.IsSeifertMap T u → 0 < c →
      IsOrientedDehnSurgery Y.orientation T (fun _ => (c : ℤ)) (fun _ => 1) N.orientation →
      (c : ℤ) * primeCount q Y ≤ primeCount q N)
    (hsigned : ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
      [RiemannSurface S] [Nonempty S] [CompactSpace S] {n : ℕ} (F : TriangleFrame S n),
      HasSignedTriangles F q)
    {M : BordismB.ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    (hM : IsRationalHomologySphere (𝓡 3) M.carrier)
    (t : Manifold.VectorFieldClass (𝓡 3) M.carrier) : HasInfinityTowers M.orientation t :=
  DInvariant.SurgeryCounts.hasInfinityTowers_of_seifertTubes
    (fun _ _ _ _ _ _ h => haveMatchedHomologies_of_step h) hlarge
    (fun q hq hne => primeCount_triangle hq (hsigned q hq hne) fun W hW =>
      have : ConnectedSpace W.carrier := hW.2.2.2.2.1
      exists_hasPrimeCount hW fun _ _ _ h => haveMatchedHomologies_of_step h) hM t

end FurtherProofs.DInvariant.FloerTheory.InfinityPrime

end
