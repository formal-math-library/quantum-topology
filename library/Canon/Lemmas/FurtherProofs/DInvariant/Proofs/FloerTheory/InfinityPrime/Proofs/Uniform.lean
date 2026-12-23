import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.Classes
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.Rebase
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.LargeSurgery.Proofs.BasepointClasses

/-!
# Equally many towers modulo a prime in each structure

The dimension of a structure modulo a prime is seen on every diagram and agrees on the two
structures of a tuple for two base points, and moves of the base point reach every structure.  So
it is one positive number and the number of towers modulo the prime is the order of the first
homology times it (Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants:
properties and applications*, Theorem 10.1).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.exists_forall_classDimension`: one number for
  all structures.
* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.exists_primeCount_eq_mul`: the number of
  towers.
-/

open scoped Manifold ContDiff

open Set Module HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis
  FloerAnalysis.GradedTower

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityPrime

/-- **One number for all structures**, granted the matchings of the steps between stages. -/
theorem exists_forall_classDimension {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hstep : ∀ t, ∀ A B : AnalyticDiagram o,
      IsStageStep { carrier := Y, orientation := o.toOther } .infinity t A B →
        HaveMatchedHomologies A B .infinity t) :
    ∃ n : ℕ → ℤ, ∀ t, ∀ D : AnalyticDiagram o, 0 < D.genus → ∀ or : D.Orientations,
      D.HoldsForGenericPath fun J => ∀ q : ℕ, q.Prime →
        (finrank (ZMod q) (LinearMap.ker (foldedDifferential fun x y k =>
            (integralCoefficients or J (D.spinGenerators t) x y k : ZMod q))) : ℤ) =
          finrank (ZMod q) (LinearMap.range (foldedDifferential fun x y k =>
            (integralCoefficients or J (D.spinGenerators t) x y k : ZMod q))) + n q := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  choose m hm using fun t => exists_classDimensions (t := t) hY (hstep t)
  rcases isEmpty_or_nonempty (Manifold.VectorFieldClass (𝓡 3) Y) with h | ⟨⟨s₀⟩⟩
  · exact ⟨0, fun t => isEmptyElim t⟩
  obtain ⟨D₀, hg₀, -⟩ := RationalGrading.exists_diagram o hY
  refine ⟨m s₀, fun t D hg or => AnalyticDiagram.holdsForGenericPath_mono (hm t D hg or)
    fun J hJ q hq => ?_⟩
  rw [hJ q hq, LargeSurgery.forall_eq_of_tuples hY D₀ hg₀ (fun s => m s q)
    (fun _ _ hz hz' p hp _ _ hs hs' =>
      classDimension_eq_of_basepoints hY D₀ hg₀ hm hz hz' p hp hs hs' hq) t s₀]

/-- **The number of towers modulo a prime is the order of the first homology times one number.** -/
theorem exists_primeCount_eq_mul (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hstep : ∀ t, ∀ A B : AnalyticDiagram M.orientation,
      IsStageStep { carrier := M.carrier, orientation := M.orientation.toOther } .infinity t A B →
        HaveMatchedHomologies A B .infinity t)
    {q : ℕ} (hq : q.Prime) :
    ∃ r : ℕ, primeCount q M = Manifold3.firstHomologyOrder M.carrier * r := by
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  obtain ⟨n, hn⟩ := exists_forall_classDimension hM hstep
  obtain ⟨hfin, hcard⟩ := NegativeDefinite.finite_and_natCard_vectorFieldClass M.orientation hM
  have := Fintype.ofFinite (Manifold.VectorFieldClass (𝓡 3) M.carrier)
  obtain ⟨D, hg, -⟩ := exists_analyticDiagram_genus_pos M.orientation
  have hex := exists_hasPrimeCount hM hstep
  have hcount : primeCount q { carrier := M.carrier, orientation := M.orientation } =
      Manifold3.firstHomologyOrder M.carrier * n q := by
    rw [primeCount, dif_pos hex, hasPrimeCount_unique hex.choose_spec
      (hasPrimeCount_sum (m := fun _ => n) hn) D hg hq, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Nat.card_eq_fintype_card, hcard]
  have hlow := firstHomologyOrder_le_primeCount hM hstep hq
  rw [hcount] at hlow
  have hpos : (0 : ℤ) < Manifold3.firstHomologyOrder M.carrier := by
    have := hM.2.2.2.2.2
    exact_mod_cast (Nat.card_pos : 0 < Manifold3.firstHomologyOrder M.carrier)
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n q by nlinarith)
  exact ⟨r, hcount.trans (by rw [hr])⟩

end FurtherProofs.DInvariant.FloerTheory.InfinityPrime

end
