import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.Assembly
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.Reversed
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.Sphere
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryCounts.Proofs.TowerCount

/-!
# One tower over the integers from Seifert framed tubes

Modulo each odd prime the count of towers is blind to the orientation and, by assumption,
subadditive in surgery triangles and at least multiplied by a positive coefficient on a Seifert
framed tube; then it is the order of the first homology, as is the count modulo two, and every
structure has one tower over the integers.

## Main results

* `FurtherProofs.DInvariant.SurgeryCounts.hasInfinityTowers_of_seifertTubes`
-/

open scoped Manifold ContDiff

open Set Metric HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis Manifold3

open FloerTheory FurtherProofs.DInvariant.FloerTheory FloerTheory.InfinityLarge
  FurtherProofs.DInvariant.FloerTheory.InfinityLarge
  FurtherProofs.DInvariant.FloerTheory.InfinityPrime

noncomputable section

namespace FurtherProofs.DInvariant.SurgeryCounts

/-- **One tower over the integers**, from the steps between stages and
the two properties of the counts modulo the odd primes. -/
theorem hasInfinityTowers_of_seifertTubes
    (hstep : ∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
      ∀ [ConnectedSpace M.carrier] t (A B : AnalyticDiagram M.orientation),
        IsStageStep { carrier := M.carrier, orientation := M.orientation.toOther } .infinity t A B →
          HaveMatchedHomologies A B .infinity t)
    (hlarge : ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ (Y N : BordismB.ClosedOrientedManifold 3)
      (K : Knot.Link (𝓡 3) Y.carrier 1) (T : Knot.Tube K) (u : C(↥K.complement, Circle)) (c : ℕ),
      IsRationalHomologySphere (𝓡 3) Y.carrier → T.PreservesOrientation Y.orientation →
      IsSeifertMap T u → 0 < c →
      IsOrientedDehnSurgery Y.orientation T (fun _ => (c : ℤ)) (fun _ => 1) N.orientation →
      (c : ℤ) * primeCount q Y ≤ primeCount q N)
    (htri : ∀ q : ℕ, q.Prime → q ≠ 2 →
      ∀ (Y N N' : BordismB.ClosedOrientedManifold 3) (K : Knot.Link (𝓡 3) Y.carrier 1)
        (T : Knot.Tube K) (a : ℤ), IsRationalHomologySphere (𝓡 3) Y.carrier →
        IsRationalHomologySphere (𝓡 3) N.carrier → IsRationalHomologySphere (𝓡 3) N'.carrier →
        IsOrientedDehnSurgery Y.orientation T (fun _ => a) (fun _ => 1) N.orientation →
        IsOrientedDehnSurgery Y.orientation T (fun _ => a + 1) (fun _ => 1) N'.orientation →
        primeCount q N' ≤ primeCount q Y + primeCount q N)
    {M : BordismB.ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    (hM : IsRationalHomologySphere (𝓡 3) M.carrier)
    (t : Manifold.VectorFieldClass (𝓡 3) M.carrier) : HasInfinityTowers M.orientation t := by
  refine hasInfinityTowers_of_primeCount_le hM (hstep M hM)
    (towerCount_eq_firstHomologyOrder hM) (fun q hq hne => le_of_eq ?_) t
  let S : BordismB.ClosedOrientedManifold 3 :=
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 }
  have hS : IsRationalHomologySphere (𝓡 3) S.carrier :=
    FloerAnalysis.isRationalHomologySphere_of_homeomorph_sphere (Homeomorph.refl _)
  have : ConnectedSpace S.carrier := hS.2.2.2.2.1
  exact count_eq_firstHomologyOrder (primeCount_congr q)
    (primeCount_sphere (exists_hasPrimeCount hS (hstep S hS)) hq)
    (fun W hW => by
      have : ConnectedSpace W.carrier := hW.2.2.2.2.1
      exact primeCount_neg hW (exists_hasPrimeCount hW (hstep W hW)) (exists_hasPrimeCount hW
        (hstep { carrier := W.carrier, orientation := -W.orientation } hW)) hq)
    (hlarge q hq hne) (htri q hq hne) hM

end FurtherProofs.DInvariant.SurgeryCounts

end
