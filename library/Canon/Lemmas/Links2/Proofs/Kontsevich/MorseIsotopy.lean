import Canon.Lemmas.Links2.Proofs.Kontsevich.LinkCurves
import Canon.Lemmas.Links2.Proofs.Kontsevich.Normalized
import Canon.Published2.KontsevichIntegral.MorseIsotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Deformations through Morse links

In the proof of the invariance of the Kontsevich integral a Morse deformation joins two families of
closed curves of period one. Two families are joined by one exactly when they consist of the
components of two official links that are isotopic in the class of Morse links.
-/

open scoped Manifold ContDiff
open Real Set

namespace Published2.Links.Kontsevich

variable {n : ℕ} {γ γ' : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- For every two families of curves in `ℝ³`: a smooth deformation through curves of Morse links
joins them exactly when they are the components of two official links, run through with period one,
that are isotopic in the class of Morse links. -/
theorem morseDeformation_iff :
    Canon.Kontsevich.MorseDeformation γ γ' ↔
      ∃ L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
        KontsevichIntegral.MorseIsotopic L L' ∧
          γ = (fun i s ↦ L i (2 * π * s)) ∧ γ' = fun i s ↦ L' i (2 * π * s) := by
  constructor
  · rintro ⟨H, hs, hH, he⟩
    have hu (u : ℝ) : smoothTransition u ∈ Icc (0 : ℝ) 1 :=
      ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
    choose F hF hc using fun u : ℝ ↦ isMorseCurves_iff.1 (hH _ (hu u))
    refine ⟨F 0, F 1, ⟨F, fun i ↦ ?_, hF, rfl, rfl⟩, ?_, ?_⟩
    · have h : (fun p : ℝ × ℝ ↦ F p.1 i p.2) =
          fun p ↦ Function.uncurry (H i) (smoothTransition p.1, (2 * π)⁻¹ * p.2) := by
        funext p
        refine Eq.trans ?_ (congrFun (congrFun (hc p.1) i) ((2 * π)⁻¹ * p.2)).symm
        rw [mul_inv_cancel_left₀ (by positivity)]
      rw [h]
      exact (hs i).comp ((smoothTransition.contDiff.comp contDiff_fst).prodMk
        (contDiff_const.mul contDiff_snd))
    · rw [← hc 0, smoothTransition.zero]
      exact funext fun i ↦ (he i).1.symm
    · rw [← hc 1, smoothTransition.one]
      exact funext fun i ↦ (he i).2.symm
  · rintro ⟨L, L', ⟨F, hs, hF, rfl, rfl⟩, rfl, rfl⟩
    refine ⟨fun i u s ↦ F u i (2 * π * s), fun i ↦ ?_, fun u _ ↦ isMorseCurves_iff.2
      ⟨F u, hF u, rfl⟩, fun i ↦ ⟨rfl, rfl⟩⟩
    exact (hs i).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))

/-- Two official links are isotopic in the class of Morse links exactly when a Morse deformation
joins their components, run through with period one. -/
theorem morseIsotopic_iff {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    KontsevichIntegral.MorseIsotopic L L' ↔
      Canon.Kontsevich.MorseDeformation (fun i s ↦ L i (2 * π * s)) fun i s ↦ L' i (2 * π * s) := by
  rw [morseDeformation_iff]
  refine ⟨fun h ↦ ⟨L, L', h, rfl, rfl⟩, fun ⟨M, M', h, hM, hM'⟩ ↦ ?_⟩
  rwa [link_unique hM, link_unique hM']

end Published2.Links.Kontsevich
