/-
The function of a Heegaard splitting whose signs are the two handlebodies.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.FloerAnalysis.Naturality.Based
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.SurfaceSplitting
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.SplittingCriterion
import Canon.Lemmas.Port.Manifold.LocalExtremum

/-!
# The side of a Heegaard splitting

The surface of a Heegaard splitting is the zero set of a smooth function which is positive in the
first handlebody and negative in the second one.  A Morse function falls with it along the surface
and has no low critical points in the second handlebody.

## Main results

* `FurtherProofs.ContactClass.exists_side_of_isSmoothHeegaardSplitting`: these functions.
* `FurtherProofs.ContactClass.exists_side`: those of a Heegaard diagram.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

open Canon HeegaardFloer FloerAnalysis

/-- **The side of a Heegaard splitting.** The function `h` has the first handlebody where it is not
negative and the second one where it is not positive; the function `w` rises against it along the
surface, and in the second handlebody has only non-degenerate critical points which are not low. -/
theorem exists_side_of_isSmoothHeegaardSplitting {M : Canon.ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] {g : ℕ} {H₁ H₂ : Set M.carrier}
    (hH : Manifold3.IsSmoothHeegaardSplitting g H₁ H₂) :
    ∃ h w : M.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w ∧
      (∀ x, x ∈ H₁ ↔ 0 ≤ h x) ∧ (∀ x, x ∈ H₂ ↔ h x ≤ 0) ∧
      (∀ x, h x = 0 → ∃ v, differential (𝓡 3) 𝓘(ℝ, ℝ) h x v < 0 ∧
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) w x v) ∧
      ∀ x, h x < 0 → IsCriticalPoint (𝓡 3) w x →
        IsNondegenerateCriticalPoint (𝓡 3) w x ∧ ¬IsLowCritical w x := by
  obtain ⟨N, -, hup, hlow⟩ := Bridge.exists_node_of_isSmoothHeegaardSplitting hH
  obtain ⟨w, hw, ⟨V, k, hs, hk⟩, -⟩ := N.middle.exists_isMorseFunction_isSplittingSet
  have hrise : ∀ x, k x = 0 → ∃ v, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) w x v ∧
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) k x v := fun x hx =>
    HandleCalculus.IsSplitting.exists_rise hs hx
  have hcl : ∀ x, x ∈ closure {x | k x < 0} ↔ k x ≤ 0 := fun x => by
    refine ⟨fun h => closure_lt_subset_le hs.cut.contMDiff.continuous continuous_const h,
      fun h => ?_⟩
    rcases h.lt_or_eq with h | h
    · exact subset_closure h
    by_contra hn
    obtain ⟨v, -, hv⟩ := hrise x h
    have : IsLocalMin k x := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
      rw [h]
      exact not_lt.1 fun hy' => hy (subset_closure hy')
    exact hv.ne' (DFunLike.congr_fun (IsLocalMin.mfderiv_eq_zero' this) v)
  refine ⟨fun x => -k x, w, hs.cut.contMDiff.neg, hw.1, fun x => ?_, fun x => ?_, fun x hx => ?_,
    fun x hx hcr => ⟨hw.2 x hcr, fun hl => (neg_neg_iff_pos.1 hx).not_gt ((hs.neg_iff x hcr).2 hl)⟩⟩
  · rw [← hup, ← hk, hcl, neg_nonneg]
  · rw [← hlow, ← hk, mem_compl_iff, mem_ofPred_eq, not_lt, neg_nonpos]
  · obtain ⟨v, h1, h2⟩ := hrise x (neg_eq_zero.1 hx)
    refine ⟨v, lt_of_eq_of_lt ?_ (neg_neg_of_pos h2), h1⟩
    exact DFunLike.congr_fun
      (hs.cut.contMDiff.mdifferentiable (by simp) x).hasMFDerivAt.neg.mfderiv v

/-- **The side of a Heegaard diagram.** The function `h` has the upper handlebody where it is not
negative and the lower one where it is not positive; the function `w` rises against it along the
surface, and in the lower handlebody has only non-degenerate critical points which are not low. -/
theorem exists_side {X : BasedThreeManifold} (D : AnalyticDiagram (-X.orientation)) :
    ∃ h w : X.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w ∧
      (∀ x, x ∈ D.upperBody ↔ 0 ≤ h x) ∧ (∀ x, x ∈ D.lowerBody ↔ h x ≤ 0) ∧
      (∀ x, h x = 0 → ∃ v, differential (𝓡 3) 𝓘(ℝ, ℝ) h x v < 0 ∧
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) w x v) ∧
      ∀ x, h x < 0 → IsCriticalPoint (𝓡 3) w x →
        IsNondegenerateCriticalPoint (𝓡 3) w x ∧ ¬IsLowCritical w x :=
  have hc := D.isDiagram.complexStructure
  exists_side_of_isSmoothHeegaardSplitting
    (M := { carrier := X.carrier, orientation := X.orientation.toOther })
    (Grid.isSmoothHeegaardSplitting_of_isEmbedding hc.isHeegaardSplitting.symm hc.contMDiff
      hc.isEmbedding hc.injective_mfderiv (hc.range_eq.trans (inter_comm _ _)))

end FurtherProofs.ContactClass

end
