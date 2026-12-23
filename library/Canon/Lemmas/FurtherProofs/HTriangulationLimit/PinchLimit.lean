import Canon.Lemmas.AndersenKashaev.Decay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals with a pinched contour

Two simple poles at `iha` and `-iha` in one variable pinch the real line as `a` tends to zero: an
integral with these poles, over this and further variables, grows like `1 / a`, with a multiple of
an integral over the further variables as its coefficient.

## Main results

* `FurtherProofs.HTriangulationLimit.tendsto_mul_integral_pinch`
-/

noncomputable section

open Complex Filter MeasureTheory
open scoped Real Topology

namespace FurtherProofs.HTriangulationLimit

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {μ : Measure W} [μ.IsAddHaarMeasure]

/-- The kernel of two poles is integrable. -/
theorem integrable_inv_sq_add_sq {h : ℝ} (hh : 0 < h) :
    Integrable fun v : ℝ => (v ^ 2 + h ^ 2)⁻¹ := by
  refine ((integrable_inv_one_add_sq.comp_div hh.ne').const_mul (h ^ 2)⁻¹).congr
    (.of_forall fun v => ?_)
  simp only
  rw [← mul_inv]
  congr 1
  field_simp
  ring

/-- The integral of the kernel of two poles. -/
theorem integral_inv_sq_add_sq {h : ℝ} (hh : 0 < h) :
    ∫ v : ℝ, (v ^ 2 + h ^ 2)⁻¹ = π / h := by
  have h1 : ∀ v : ℝ, (v ^ 2 + h ^ 2)⁻¹ = (h ^ 2)⁻¹ * (1 + (v / h) ^ 2)⁻¹ := fun v => by
    rw [← mul_inv]
    congr 1
    field_simp
    ring
  simp only [h1]
  rw [integral_const_mul, Measure.integral_comp_div (fun v => (1 + v ^ 2)⁻¹),
    integral_univ_inv_one_add_sq, abs_of_pos hh, smul_eq_mul]
  field_simp

/-- Rescaling the first variable of an integral. -/
theorem integral_mul_fst {a : ℝ} (ha : 0 < a) (f : ℝ × W → ℂ) :
    ∫ p, f p ∂(volume.prod μ) = (a : ℂ) * ∫ p, f (a * p.1, p.2) ∂(volume.prod μ) := by
  have hm : (volume.prod μ).map (fun p : ℝ × W => (a * p.1, p.2)) =
      ENNReal.ofReal a⁻¹ • (volume.prod μ) := by
    have h1 := Real.map_volume_mul_left ha.ne'
    rw [abs_of_pos (inv_pos.2 ha)] at h1
    have h2 := Measure.map_prod_map (volume : Measure ℝ) μ
      (f := fun v => a * v) (g := id) (measurable_const_mul a) measurable_id
    rw [Measure.map_id, h1, Measure.prod_smul_left] at h2
    exact h2.symm
  have he : MeasurableEmbedding (fun p : ℝ × W => (a * p.1, p.2)) :=
    ((Homeomorph.mulLeft₀ a ha.ne').prodCongr (Homeomorph.refl W)).measurableEmbedding
  have h := he.integral_map (μ := volume.prod μ) f
  rw [hm, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.2 ha).le] at h
  rw [← h, real_smul, ← mul_assoc]
  push_cast
  rw [mul_inv_cancel₀ (by exact_mod_cast ha.ne'), one_mul]

/-- **A pinched contour.** -/
theorem tendsto_mul_integral_pinch {F : ℝ → ℝ × W → ℂ} {g : W → ℂ} {h K κ : ℝ} {C : ℂ}
    (hh : 0 < h) (hκ : 0 < κ) (hF : ∀ᶠ a in 𝓝[>] 0, Continuous (F a))
    (hle : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ p,
      ‖F a p‖ * (p.1 ^ 2 + (h * a) ^ 2) ≤ K * Real.exp (-κ * ‖p.2‖))
    (hlim : ∀ p : ℝ × W, Tendsto (fun a : ℝ => (a : ℂ) ^ 2 * F a (a * p.1, p.2)) (𝓝[>] 0)
      (𝓝 (C * ((p.1 ^ 2 + h ^ 2)⁻¹ : ℝ) * g p.2))) :
    Tendsto (fun a : ℝ => (a : ℂ) * ∫ p, F a p ∂(volume.prod μ)) (𝓝[>] 0)
      (𝓝 (C * (π / h : ℝ) * ∫ w, g w ∂μ)) := by
  have hval : C * (π / h : ℝ) * ∫ w, g w ∂μ =
      ∫ p : ℝ × W, C * ((p.1 ^ 2 + h ^ 2)⁻¹ : ℝ) * g p.2 ∂(volume.prod μ) := by
    rw [integral_prod_mul (μ := volume) (ν := μ) (fun v : ℝ => C * ((v ^ 2 + h ^ 2)⁻¹ : ℝ)) g,
      integral_const_mul, integral_complex_ofReal, integral_inv_sq_add_sq hh]
  rw [hval]
  refine (tendsto_integral_filter_of_dominated_convergence (μ := volume.prod μ)
    (F := fun (a : ℝ) (p : ℝ × W) => (a : ℂ) ^ 2 * F a (a * p.1, p.2))
    (fun p => (p.1 ^ 2 + h ^ 2)⁻¹ * (K * Real.exp (-κ * ‖p.2‖))) ?_ ?_
    ((integrable_inv_sq_add_sq hh).mul_prod
      ((AndersenKashaev.integrable_exp_neg_mul_norm μ hκ).const_mul K))
    (.of_forall hlim)).congr' ?_
  · filter_upwards [hF] with a ha
    exact (by fun_prop : Continuous fun p : ℝ × W =>
      (a : ℂ) ^ 2 * F a (a * p.1, p.2)).aestronglyMeasurable
  · filter_upwards [hle, self_mem_nhdsWithin] with a ha ha0
    have ha0 : 0 < a := ha0
    refine .of_forall fun p => ?_
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ha0.le]
    refine le_of_eq_of_le ?_ (ha (a * p.1, p.2))
    ring
  · filter_upwards [self_mem_nhdsWithin] with a ha
    rw [integral_mul_fst ha (F a), ← mul_assoc, ← sq, integral_const_mul]

end FurtherProofs.HTriangulationLimit

end
