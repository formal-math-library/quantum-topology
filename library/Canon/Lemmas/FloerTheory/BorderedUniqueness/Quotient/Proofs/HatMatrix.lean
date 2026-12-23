/-
The pairs with a shielded left part receive no arrows from the other generators.
-/
import Canon.Lemmas.FloerApplications.Based.PositivityEnergy.Proofs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.Shielded

/-!
# The quotient by the other generators

The domain of a counted class is non-negative and vanishes at the basepoint, so no arrow of the hat
complex of a glued diagram leads from another generator to a pair with a shielded left part.

## Main results

* `FloerTheory.BorderedUniqueness.IsShielded.hatMatrix_eq_zero`: no arrows into the pairs.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing FarFloer.Based Manifold3

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {A : Type} {eL : A → L.Generator}

/-- **No arrows into the quotient.** -/
theorem IsShielded.hatMatrix_eq_zero (hL : IsShielded L eL)
    {e : {p : A × MatchedGenerator L H eL // chosenIdem L eL p.1 = matchedIdem L H p.2} →
      (gluedBased L H).Generator}
    (he : ∀ p, IsGluedPair L H (e p) (eL p.1.1) p.1.2.1) (data : AnalyticData (gluedBased L H))
    {J : ℝ → ∀ x : SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d,
      TangentSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) x}
    (hJ : data.IsPath J) {z : (gluedBased L H).Generator} (hz : z ∉ range e)
    (q : {p : A × MatchedGenerator L H eL // chosenIdem L eL p.1 = matchedIdem L H p.2}) :
    hatMatrix (gluedBased L H) J z (e q) = 0 := by
  classical
  obtain ⟨G, hG⟩ := exists_metric_forall_domain_nonneg_and_energy_le (gluedBased L H)
  unfold hatMatrix BasedDiagram.hatDifferential hatFloerDifferential
  erw [Finsupp.linearCombination_single, one_smul]
  refine finsum_induction (fun v => (v : _ →₀ ZMod 2) (e q) = 0) rfl
    (fun v v' h h' => (Finsupp.add_apply _ _ _).trans (by rw [h, h', add_zero])) fun y => ?_
  by_cases hy : y = e q
  · subst hy
    erw [Finsupp.single_eq_same]
    rw [diskCount]
    refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
    split_ifs with h
    · rcases (moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) J
          (torus (range ∘ (gluedBased L H).lower)) (torus (range ∘ (gluedBased L H).upper))
          z.1 (e q).1 φ).eq_empty_or_nonempty with hemp | ⟨u, hu⟩
      · have he0 : (unparametrizedModuli 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) J
            (torus (range ∘ (gluedBased L H).lower)) (torus (range ∘ (gluedBased L H).upper))
            z.1 (e q).1 φ) = ∅ := by
          refine eq_empty_iff_forall_notMem.2 fun O ⟨u, hu, _⟩ => ?_
          exact eq_empty_iff_forall_notMem.1 hemp u hu
        exact (congrArg (fun s => ((Set.ncard s : ℕ) : ZMod 2)) he0).trans (by simp)
      · obtain ⟨f, hf, hpos, -⟩ := (hG data J hJ z (e q) φ).1 u hu
        refine absurd (hL.mem_range he hf hpos ?_) hz
        have hn := hf _ ((gluedBased L H).w_notMem (0 : Fin 1)) 0
        exact (hn.1 (((h.2.2 (0 : Fin 1)).1 0).2 rfl)).symm
    · rfl
  · exact Finsupp.single_eq_of_ne (Ne.symm hy)

end FloerTheory.BorderedUniqueness

end
