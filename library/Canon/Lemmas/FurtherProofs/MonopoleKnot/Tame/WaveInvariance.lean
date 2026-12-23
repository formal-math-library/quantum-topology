/-
Waves are gauge invariant integrals of cosines.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.AtlasFunctions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.AtlasGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CosineFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PhaseWave
import Canon.Lemmas.Analysis.NormedShortcuts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Waves are gauge invariant

The waves of a phase atlas are integrals of cosines of phase functions.  A gauge transformation
shifts the phase of the spinors, over which the integral runs.

## Main results

* `FurtherProofs.MonopoleKnot.PhaseAtlas.isCosineFamily_wave`
* `FurtherProofs.MonopoleKnot.PhaseAtlas.wave_gaugeField`
-/

open scoped Manifold ContDiff Real ComplexConjugate
open MeasureTheory Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.PhaseAtlas

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (P : PhaseAtlas e)
  (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
    ∀ x, u x ≠ 0) (V : DenseCurve Y P.Test)
include hu

theorem isCosineFamily_wave [T2Space Y] : IsCosineFamily e (P.wave he u V) := by
  obtain ⟨G, hG⟩ := P.exists_isPhaseFunction he hu (L := (ℝ × ℝ) × (Fin 1 → ℝ))
    (V := fun q => V.curve q.1.1)
    (V.isSmoothFunctionFamily_curve.comp_left (contDiff_fst.comp contDiff_fst))
    (w := fun q => Complex.exp (q.2 0 * Complex.I)) (((Complex.ofRealCLM.contDiff.comp
      ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd)).mul contDiff_const).cexp)
  have h1 := volume_preserving_funUnique (Fin 1) ℝ
  refine ⟨1, volume, MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹' Icc (-π) π, _, _, inferInstance, ?_,
    hG.add (.const (r := fun q => q.1.2) (contDiff_snd.comp contDiff_fst)), fun p x _ => ?_⟩
  · exact (Homeomorph.funUnique (Fin 1) ℝ).isClosedEmbedding.isCompact_preimage isCompact_Icc
  · exact (h1.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)
      (fun α => Real.cos (P.total he u (V.curve p.1) (Complex.exp (α * Complex.I)) x + p.2)) _).symm

/-- **Waves are gauge invariant.** -/
theorem wave_gaugeField {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) (p : ℝ × ℝ)
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    P.wave he u V p (gaugeField he u g x) = P.wave he u V p x := by
  obtain hY | ⟨⟨y⟩⟩ := isEmpty_or_nonempty Y
  · exact congrArg _ (Subsingleton.elim _ _)
  obtain ⟨c, hc⟩ := P.exists_constant g hg
  obtain ⟨k, hk⟩ := P.exists_weight_ne_zero y
  have h1 : ‖c‖ = 1 := by
    rw [← hg.2 y, hc k y hk, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h2 : conj c = Complex.exp ((-c.arg : ℝ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I c, h1, Complex.ofReal_one, one_mul]
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun α : ℝ =>
    Real.cos (P.total he u (V.curve p.1) (Complex.exp (α * Complex.I)) x + p.2) := ⟨_, rfl⟩
  have hf' : Function.Periodic f (2 * π) := fun α => by
    simp only [hf, Complex.ofReal_add, add_mul, Complex.exp_add]
    simp
  have h3 (α : ℝ) : P.total he u (V.curve p.1) (Complex.exp (α * Complex.I)) (gaugeField he u g x) =
      P.total he u (V.curve p.1) (Complex.exp ((α - c.arg : ℝ) * Complex.I)) x := by
    rw [P.total_gaugeField he hu hg hc _ _ hx, h2, ← Complex.exp_add]
    push_cast
    ring_nf
  have h4 (h : ℝ → ℝ) : ∫ α in Icc (-π) π, h α = ∫ α in -π..π, h α := by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  calc P.wave he u V p (gaugeField he u g x) = ∫ α in -π..π, f (α - c.arg) := by
        rw [wave, h4]
        simp only [h3, hf]
    _ = ∫ α in -π - c.arg..-π - c.arg + 2 * π, f α := by
        rw [intervalIntegral.integral_comp_sub_right]
        ring_nf
    _ = ∫ α in -π..-π + 2 * π, f α := hf'.intervalIntegral_add_eq _ _
    _ = _ := by rw [wave, h4, hf, two_mul, neg_add_cancel_left]

end FurtherProofs.MonopoleKnot.PhaseAtlas
