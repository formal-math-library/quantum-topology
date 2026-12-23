/-
Smooth connections that are gauge equivalent by a transformation of Sobolev class.
-/
import Canon.Lemmas.FurtherTheory.EmptyLink.SobolevGauge
import Canon.Lemmas.Manifold.SobolevEmbedding.Smooth

/-!
# Sobolev gauge equivalence of smooth connections

On a closed three-manifold two smooth connections that differ by a gauge transformation of Sobolev
class differ by a smooth one: the transformation solves a linear first order equation with smooth
coefficients.

* `FurtherTheory.EmptyLink.isSingularGaugeTransform_iff_exists_gaugeGroup`: the equivalence.
-/

open Set MeasureTheory Module Manifold InstantonFloer InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherTheory.EmptyLink

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {B₀ A A' : Form M} {k : ℕ}

/-- **Smooth connections on a closed three-manifold are gauge equivalent in Sobolev class exactly
when they are smoothly gauge equivalent.** -/
theorem isSingularGaugeTransform_iff_exists_gaugeGroup (hB₀ : IsConnection B₀)
    (hA : IsConnection A) (hA' : IsConnection A') :
    IsSingularGaugeTransform e.isFrame B₀ k A A' ↔
      ∃ g ∈ gaugeGroup M, A' = gaugeTransform e g A := by
  rw [isSingularGaugeTransform_iff fun a => (hB₀ a).1]
  constructor
  · rintro ⟨g, D, h1, hD, -, hB⟩
    have hDe : ∀ a, D a =ᵐ[frameVolume e.toFun] fun x => g x * A' a x - A a x * g x := fun a => by
      filter_upwards [h1, hB a] with x hx hBx
      have hgx : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [hx])
      rw [hBx, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hgx, one_mul, ← mul_assoc,
        mul_inv_cancel₀ hgx, one_mul, add_sub_cancel_left]
    have hall : ∀ l, MemFrameL2Sobolev e.isFrame l g := by
      intro l
      induction l with
      | zero => exact memLp_two_of_norm_eq_one h1 (hD 0)
      | succ l ih =>
        refine ⟨memLp_two_of_norm_eq_one h1 (hD 0), D, fun a => ⟨hD a, ?_⟩⟩
        have h := ih.clm_field (A := fun x => (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (A' a x) -
          ContinuousLinearMap.mul ℝ ℍ[ℝ] (A a x))
          (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contMDiff.comp (hA' a).1).sub
            ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contMDiff.comp (hA a).1))
        exact h.congr_ae ((hDe a).mono fun x hx => by simp [hx])
    obtain ⟨g₀, hg₀, hgg⟩ :=
      SobolevEmbedding.exists_contMDiff_ae_eq_of_forall_memFrameL2Sobolev e.isFrame hall
    have := isOpenPosMeasure_frameVolume e.isFrame
    have hn : ∀ x, ‖g₀ x‖ = 1 := congrFun ((hg₀.continuous.norm.ae_eq_iff_eq (frameVolume e.toFun)
      continuous_const).1 (by filter_upwards [h1, hgg] with x hx hxg; rw [← hxg, hx]))
    have hd : ∀ a, e.deriv a g₀ = fun x => g₀ x * A' a x - A a x * g₀ x := fun a => by
      refine ((e.contMDiff_deriv a hg₀).continuous.ae_eq_iff_eq (frameVolume e.toFun)
        ((hg₀.continuous.mul (hA' a).1.continuous).sub
          ((hA a).1.continuous.mul hg₀.continuous))).1 ?_
      have h := ((hD a).congr hgg (hDe a)).ae_eq
        (isWeakFrameDeriv_frameDeriv e.isFrame a (hg₀.of_le (by simp)))
      filter_upwards [h, hgg] with x hx hxg
      exact hx.symm.trans (by rw [hxg]; rfl)
    refine ⟨g₀, ⟨hg₀, hn⟩, funext fun a => funext fun x => ?_⟩
    have hgx : g₀ x ≠ 0 := norm_ne_zero_iff.1 (by simp [hn x])
    rw [gaugeTransform, hd, mul_sub, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hgx, one_mul,
      add_sub_cancel]
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g, fun a => e.deriv a g, ae_of_all _ hg.2, fun a =>
      isWeakFrameDeriv_frameDeriv e.isFrame a (hg.1.of_le (by simp)), fun a =>
      memFrameL2Sobolev_of_contMDiff e.isFrame k (e.contMDiff_deriv a hg.1), fun a => ?_⟩
    exact ae_eq_refl _

end FurtherTheory.EmptyLink
