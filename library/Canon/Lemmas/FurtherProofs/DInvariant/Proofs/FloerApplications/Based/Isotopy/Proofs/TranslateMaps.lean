import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.TranslateStep
import Canon.Lemmas.FloerApplications.Signs.Triangle.BandPairs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Isotopy.Proofs.BandTopCycle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Signs.Proofs.NearMaps

/-!
# The triangle maps of translates

In the quadruple of a band model the cores and the third wave are homotopic circle by circle,
their common points are joined and their top is a cycle of some system at good paths arbitrarily
near the complex structure.  So each system of either of the two pairs with the
lower circles has one of the other with the signed maps of a translate, as soon as the broken
configurations have signed ends and some systems for all tamed paths carry ones for triangles.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Based.Isotopy.hasHatTranslateMaps_of_signedEnds`: the maps.
-/

open Set Finsupp HeegaardFloer FloerAnalysis

open FloerAnalysis.Isotopy (IsBandFamily)

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Based.Isotopy

open _root_.FarFloer.Based _root_.FarFloer.Based.Isotopy

variable [Fact ((1 : ℝ≥0∞) ≤ 4)] {D : BasedDiagram}

/-- **The signed triangle maps of translates.** -/
theorem hasHatTranslateMaps_of_signedEnds (hends : HasHatSignedEnds)
    (hbase : ∀ (N : FarFloer.Based.MultiDiagram 4) (Δ : FarFloer.Based.MultiAnalyticData N),
      N.IsAdmissible → HasTamedTriangleBase Δ 0 1 3) :
    HasHatTranslateMaps D := by
  intro z Q G u u' h
  set N := bandQuadruple h
  intro Δ
  have hadm : N.IsAdmissible := isAdmissible_bandQuadruple h
  have hG : IsBandFamily (range D.w) G := ⟨h.bands.isBand, h.bands.eq_of_apply_eq,
    fun i p hp hm => h.bands.notMem i p hp (Or.inl (Or.inl hm))⟩
  obtain ⟨o, ho⟩ := exists_system_topCycle (D := N.pair 1 3 (by decide)) hG (h.small 0) (h.small 2)
    (h.wave_ne (by decide)) (fun _ => rfl) (fun _ => rfl) (Δ.pairData 1 3 (by decide))
    ⟨bandTop h 0 2, mem_univ _⟩ rfl
  have hθ : HasNearCycle Δ (by decide) o (bandTop h 0 2) := fun O hO => by
    obtain ⟨J, hJ, -, hgood, hc⟩ := ho _ (Δ.holdsForGenericPath_isGoodPath (p := 4)
      (by norm_num) (by norm_num) (show (1 : Fin 4) ≠ 3 by decide) (hadm.pair (by decide))) O hO
    exact ⟨J, hJ, hgood, hc⟩
  have hjoined : ∀ y y' : N.Generator 1 3,
      Nonempty (WhitneyClass (torus (range ∘ N.curve 1)) (torus (range ∘ N.curve 3))
        (y : SymmetricProductSpace D.Surface D.d) y') := fun y y' =>
    FarFloer.Signs.nonempty_whitneyClass_bandCurve hG (h.small 0) (h.small 2) y.2.1 y.2.2
      y'.2.1 y'.2.2
  refine ⟨fun o₁ => ?_, fun o₃ => ?_⟩
  · exact exists_thirdSystem_hatMap (i := 0) (j := 1) (l := 3) hadm hends (hbase N Δ hadm)
      hjoined hθ (Or.inr (FarFloer.Signs.hasLoopsIn_bandCurve hG (h.small 0) (h.small 2)))
      (fun m => FarFloer.Signs.exists_sum_degree_bandCurve hG
        (fun k => (N.curve_isSmoothEmbedding 1 k).isEmbedding.continuous)
        (fun k => (N.curve_isSmoothEmbedding 3 k).isEmbedding.continuous) m) o₁
  · exact exists_firstSystem_hatMap (i := 0) (j := 1) (l := 3) hadm hends (hbase N Δ hadm)
      hjoined hθ (Or.inr (FarFloer.Signs.hasLoopsIn_bandCurve hG (h.small 2) (h.small 0)))
      (fun m => FarFloer.Signs.exists_sum_degree_bandCurve hG
        (fun k => (N.curve_isSmoothEmbedding 3 k).isEmbedding.continuous)
        (fun k => (N.curve_isSmoothEmbedding 1 k).isEmbedding.continuous) m) o₃

end FurtherProofs.DInvariant.FarFloer.Based.Isotopy

end
