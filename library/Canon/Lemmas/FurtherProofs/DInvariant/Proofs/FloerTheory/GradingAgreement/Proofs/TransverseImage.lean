/-
Transversality and duality of moved systems.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerTheory.GradingAgreement.DualSpan
import Canon.Lemmas.FloerAnalysis.MOV.Transport

/-!
# Transversality and duality of moved systems

A diffeomorphism of either orientation sign carries transverse systems to transverse systems and
dual systems to dual systems.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.isTransversePair_diffeomorph_comp`:
  transversality of moved systems.
* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.IsDualPair.diffeomorph_comp`: duality of
  moved systems.
-/

open scoped Manifold ContDiff ComplexConjugate

open Set Function HeegaardFloer FloerAnalysis Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.GradingAgreement

open _root_.FloerTheory.GradingAgreement

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] {d : ℕ}

/-- A diffeomorphism of either orientation sign carries transverse systems to transverse
systems. -/
theorem isTransversePair_diffeomorph_comp (F : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
    {a b : Fin d → Circle → S} (ha : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hb : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i)) (h : IsTransversePair a b) :
    IsTransversePair (fun i => F ∘ a i) (fun i => F ∘ b i) := fun i j s t hst => by
  have hst' : a i s = b j t := F.injective hst
  have h0 := h i j s t hst'
  have key : ∀ (L : ℂ →L[ℝ] ℂ) (v w : ℂ), Injective L →
      (SignType.sign (conj v * w).im : ℤ) ≠ 0 →
        (SignType.sign (conj (L v) * L w).im : ℤ) ≠ 0 := fun L v w hL hvw => by
    have hdet : L.det ≠ 0 := fun h0 =>
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne' (LinearMap.ker_eq_bot.2 hL)
    have hs : ∀ x : ℝ, (SignType.sign x : ℤ) = 0 ↔ x = 0 := fun x => by
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · simp [sign_neg hx, hx.ne]
      · simp
      · simp [sign_pos hx, hx.ne']
    rw [MOV.im_conj_mul_apply, ne_eq, hs, mul_eq_zero]
    exact not_or_intro hdet fun h1 => hvw ((hs _).2 h1)
  unfold crossingSign at h0 ⊢
  rw [MOV.velocity_comp (ha i) F.contMDiff, MOV.velocity_comp (hb j) F.contMDiff, hst']
  refine key _ _ _ ?_ h0
  rw [← F.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (F.mfderivToContinuousLinearEquiv (by simp) (b j t)).injective

/-- A diffeomorphism of either orientation sign carries dual systems to dual systems. -/
theorem IsDualPair.diffeomorph_comp {b c : Fin d → Circle → S} (h : IsDualPair b c)
    (hb : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i)) (hc : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (F : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T) : IsDualPair (fun i => F ∘ b i) (fun i => F ∘ c i) where
  disjoint i j hij := by
    simp only [range_comp]
    exact disjoint_image_of_injective F.injective (h.disjoint i j hij)
  meet_once i := (h.meet_once i).elim fun p hp => ⟨F p, by
    rw [range_comp, range_comp, ← image_inter (f := ⇑F) F.injective, hp, image_singleton]⟩
  transverse := isTransversePair_diffeomorph_comp F hb hc h.transverse

end FurtherProofs.DInvariant.FloerTheory.GradingAgreement

end
