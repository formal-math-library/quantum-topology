import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityIntegral.Proofs.PrimeTowers
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.Classes
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.LargeSurgery.Proofs.OneTower

/-!
# One tower over the integers from the counts

A rational homology sphere has at least as many towers modulo each prime as its first homology
has elements.  So when it has at most as many modulo the odd primes and as many modulo two,
`HF^∞` over `ℤ` of each structure is one copy of `ℤ[T, T⁻¹]`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.hasInfinityTowers_of_primeCount_le`: from the
  counts.
-/

open scoped Manifold ContDiff Polynomial

open HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityPrime

/-- **One tower over the integers from the counts.** -/
theorem hasInfinityTowers_of_primeCount_le {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}
    (hY : IsRationalHomologySphere (𝓡 3) Y)
    (hstep : ∀ t, ∀ A B : AnalyticDiagram o,
      IsStageStep { carrier := Y, orientation := o.toOther } .infinity t A B →
        HaveMatchedHomologies A B .infinity t)
    (htwo : LargeSurgery.towerCount { carrier := Y, orientation := o } = firstHomologyOrder Y)
    (hodd : ∀ q : ℕ, q.Prime → q ≠ 2 →
      primeCount q { carrier := Y, orientation := o } ≤ firstHomologyOrder Y)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) : HasInfinityTowers o t :=
  hasInfinityTowers_of_two_of_odd_primes hY
    (fun D hg => AnalyticDiagram.holdsForGenericPath_mono
      (LargeSurgery.holdsForGenericPath_infinity_equiv_laurent hY htwo t D hg) fun _ h => h.2)
    fun D hg or => AnalyticDiagram.holdsForGenericPath_mono
      (holdsForGenericPath_finrank_eq_one hY hstep t D hg or) fun _ h q hq hne =>
        h q hq ((hodd q hq hne).antisymm (firstHomologyOrder_le_primeCount hY hstep hq))

end FurtherProofs.DInvariant.FloerTheory.InfinityPrime

end
