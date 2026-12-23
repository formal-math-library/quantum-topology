/-
Lemmas only: the distinguished point of a winding triple is a signed cycle of every multiplicity.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.WindingTopCycle
import Canon.Lemmas.FloerTheory.Invariance.Theta.Proofs.TopCycle
import Canon.Lemmas.FloerAnalysis.SURG.WindingThetaGrading
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.WindingDegree

/-!
# The distinguished point is a signed cycle of every multiplicity

The distinguished point has greatest degree among the generators of the winding family and the
cores, so no disc of index one from it has positive multiplicity at the basepoint.  Hence a system
in which it is a cycle of the signed hat complex has no signed discs of any multiplicity from it,
as the signed Leibniz rule of the middle classes needs.

## Main results

* `FloerTheory.InfinityLarge.signedDiscs_theta_eq_zero`: the vanishing.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Surgery.WindingFrame FloerAnalysis.Degeneration

namespace FloerTheory.InfinityLarge

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {a b : ℕ}

/-- **No signed discs from the distinguished point**: if it is a cycle of the signed hat complex
and the discs of index one are finitely many and non-negative at the basepoint, the signed count
of every multiplicity vanishes. -/
theorem signedDiscs_theta_eq_zero (Δ : MultiAnalyticData (F.tripleW a b))
    (o : CoherentOrientation {P : (F.tripleW a b).PathOn |
        (Δ.pairData 1 2 (show (1 : Fin 3) ≠ 2 by decide)).IsPath P}
      (torus (range ∘ (F.tripleW a b).curve 1)) (torus (range ∘ (F.tripleW a b).curve 2)))
    (J : (F.tripleW a b).PathOn)
    (hfin : ∀ y y' : (F.tripleW a b).Generator 1 2, Finite (MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk (range ∘ (F.tripleW a b).curve 1)
        (range ∘ (F.tripleW a b).curve 2) J y.1 y'.1))
    (hnn : ∀ (y y' : (F.tripleW a b).Generator 1 2) (t : MinusDifferential.IndexOneDiscs
        SymmetricProductSpace.mk (range ∘ (F.tripleW a b).curve 1)
          (range ∘ (F.tripleW a b).curve 2) J y.1 y'.1) n,
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ (F.tripleW a b).curve 1)
        (range ∘ (F.tripleW a b).curve 2) F.wPoint t.1.1 n → 0 ≤ n)
    (hhat : FarFloer.Signs.blockedDifferential (D := (F.tripleW a b).pair 1 2 (by decide)) ∅ o J
      (single (F.thetaGenerator a b) 1) = 0)
    (y : (F.tripleW a b).Generator 1 2) (n : ℤ) :
    TriangleLevels.signedDiscs o J F.wPoint (F.thetaGenerator a b) y n = 0 := by
  let D := (F.tripleW a b).pair 1 2 (by decide)
  have : Subsingleton (Fin D.k) := inferInstanceAs (Subsingleton (Fin 1))
  have ht : |(-(1 / 4) : ℝ)| ≤ 1 / 4 := by norm_num
  obtain ⟨M, hM⟩ := F.exists_grading_thetaDiagram a b ht (by norm_num)
  refine Theta.weightCount_eq_zero_of_top (D := D) (A := Δ.pairData 1 2 (by decide)) o
    (⟨0, one_pos⟩ : Fin 1) (θ := F.thetaGenerator a b) (fun y t m hm => ?_)
    (fun y t m hm => hnn _ _ t m hm) (fun y => ?_) (fun y => ?_) y n
  · have : 1 - 2 * m = M ⟨F.theta a b, F.theta_mem a b⟩ - M y :=
      hM (F.thetaGenerator a b) y t.1.1 1 m t.1.2 hm
    have := F.grading_le_theta a b ht (by norm_num) hM y
    omega
  · have := hfin (F.thetaGenerator a b) y
    exact Finite.of_injective (fun t => t.1) Subtype.val_injective
  · rw [show FarFloer.Based.IsHatClass (FarFloer.Signs.toBasedDiagram D) (F.thetaGenerator a b) y
        = FarFloer.Signs.IsBlockedClass D ∅ (F.thetaGenerator a b) y from
        funext fun φ => propext ⟨fun h => ⟨fun μ hμ => (h.1 μ).1 hμ, h.2,
          fun p hp => absurd hp (Finset.notMem_empty p)⟩, fun h => ⟨fun μ => ⟨h.1 μ, fun e => by
            obtain ⟨ν, hν, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
              D.isCurveFamily_lower D.isCurveFamily_upper D.crosses φ
            exact e ▸ h.1 ν hν ▸ hν⟩, h.2.1⟩⟩]
    exact (FarFloer.Signs.blockedDifferential_single_apply (D := D) (z := ∅) o J
      (F.thetaGenerator a b) y).symm.trans (DFunLike.congr_fun hhat y)

end FloerTheory.InfinityLarge

end
