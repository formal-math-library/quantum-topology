/-
Bounds of one-forms from their products with one-forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Volume
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Kato

/-!
# Bounds from products

Over a closed orbifold a smooth one-form is bounded by a constant if its products with all one-forms
are at most this constant times the integrals of their lengths.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsConnection.norm_le_of_integral_inner_le`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [CompactSpace X] [OrbifoldSpace I X]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {v : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **Bounds from products.**  A one-form is bounded by `C` if its products with all one-forms are
at most `C` times the integrals of their lengths. -/
theorem QuaternionBundle.IsConnection.norm_le_of_integral_inner_le (hv : F.IsConnection v) {C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ b, F.IsConnection b → ∫ x, ⟪v x, b x⟫ ∂T.volume ≤ C * ∫ x, ‖b x‖ ∂T.volume) (x : X) :
    ‖v x‖ ≤ C := by
  let χ (r : ℝ) : ℝ := Real.smoothTransition (r - C ^ 2)
  have hχ0 (r : ℝ) : 0 ≤ χ r := Real.smoothTransition.nonneg _
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hs : IsSmoothFunction I fun x => χ (‖v x‖ ^ 2) :=
    hχ.contMDiff.comp (MetricBundle.IsSmooth.contMDiff_norm_sq hv.1)
  have hn : Continuous fun x => ‖v x‖ := hv.1.continuous_norm
  have hχn : Continuous fun x => χ (‖v x‖ ^ 2) := hχ.continuous.comp (hn.pow 2)
  have hi {f : X → ℝ} (hf : Continuous f) : Integrable f T.volume :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 : ∫ x, χ (‖v x‖ ^ 2) * ‖v x‖ * (‖v x‖ - C) ∂T.volume ≤ 0 := by
    have h1 := h _ (hv.smul hs)
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hχ0 _)] at h1
    rw [← integral_const_mul, ← sub_nonpos, ← integral_sub] at h1
    · exact (integral_congr_ae (.of_forall fun x => by ring)).trans_le h1
    · exact hi (hχn.mul (hn.pow 2))
    · exact hi ((hχn.mul hn).const_mul C)
  have h2 (x : X) : 0 ≤ χ (‖v x‖ ^ 2) * ‖v x‖ * (‖v x‖ - C) := by
    rcases le_total (‖v x‖) C with h3 | h3
    · rw [show χ (‖v x‖ ^ 2) = 0 from Real.smoothTransition.zero_of_nonpos
        (sub_nonpos.2 (pow_le_pow_left₀ (norm_nonneg _) h3 2)), zero_mul, zero_mul]
    · exact mul_nonneg (mul_nonneg (hχ0 _) (norm_nonneg _)) (sub_nonneg.2 h3)
  have h3 : Continuous fun x => χ (‖v x‖ ^ 2) * ‖v x‖ * (‖v x‖ - C) :=
    (hχn.mul hn).mul (hn.sub continuous_const)
  have h4 := congrFun ((h3.ae_eq_iff_eq T.volume continuous_const).1
    ((integral_eq_zero_iff_of_nonneg h2 (hi h3)).1 (h1.antisymm (integral_nonneg h2)))) x
  by_contra! h5
  exact (mul_pos (mul_pos (Real.smoothTransition.pos_of_pos (sub_pos.2
    (pow_lt_pow_left₀ h5 hC two_ne_zero))) (hC.trans_lt h5)) (sub_pos.2 h5)).ne' h4

end FurtherProofs.Orbifold
