/-
Connections of finite energy whose difference is small at the ends have the same charge.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Transgression
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Exhaustion

/-!
# The charge depends on the ends only

The difference of the charge densities of two connections is the divergence of their transgression
field.  If both have finite energy and their difference is in `L²` and `L⁴`, this field is
integrable, and so the integral of its divergence is zero.

## Main results

* `FurtherProofs.PropertyP.integral_divergence_eq_zero`: the integral of a divergence on a
  manifold with an exhaustion of bounded slope.
* `FurtherProofs.PropertyP.charge_eq_of_memLp`: the charges of two connections which are close at
  the ends are equal.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The product of two functions in `L⁴` is in `L²`. -/
theorem memLp_mul_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℍ[ℝ]}
    (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) : MemLp (fun x => f x * g x) 2 μ := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  exact hg.mul hf

/-- The field `⟨a ∧ F⟩` of square integrable forms is integrable. -/
theorem integrable_wedgeField {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Fin 4 → Ω → ℍ[ℝ]} {F : Fin 4 → Fin 4 → Ω → ℍ[ℝ]} (ha : ∀ i, MemLp (a i) 2 μ)
    (hF : ∀ i j, MemLp (F i j) 2 μ) (l : Fin 4) :
    Integrable (fun x => wedgeField (fun i => a i x) (fun i j => F i j x) l) μ := by
  have h : ∀ i j k, Integrable (fun x => inner ℝ (a i x) (F j k x)) μ := fun i j k =>
    ((ha i).norm.integrable_mul (hF j k).norm).mono'
      ((ha i).aestronglyMeasurable.inner (hF j k).aestronglyMeasurable)
      (ae_of_all _ fun x => norm_inner_le_norm _ _)
  refine Fin.cases ?_ (fun l => ?_) l
  · exact (integrable_finsetSum _ fun i _ => h _ _ _).neg
  · exact ((h _ _ _).sub (h _ _ _)).add (h _ _ _)

section Energy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  {A B : Fin 4 → M → ℍ[ℝ]}

variable (A) in
/-- The components of the curvature are bounded by the energy density. -/
theorem sq_norm_curvature_le (i j : Fin 4) (x : M) :
    ‖curvature he A i j x‖ ^ 2 ≤ energyDensity he A x := by
  have h : ∀ i j, ‖curvature he A j i x‖ = ‖curvature he A i j x‖ := fun i j => by
    rw [curvature_neg he, norm_neg]
  have h0 : ∀ i, ‖curvature he A i i x‖ = 0 := fun i => by
    simp [curvature, extDeriv, structureFunction, Ring.lie_def]
  have h1 : energyDensity he A x = ‖curvature he A 0 1 x‖ ^ 2 + ‖curvature he A 2 3 x‖ ^ 2 +
      (‖curvature he A 0 2 x‖ ^ 2 + ‖curvature he A 3 1 x‖ ^ 2) +
      (‖curvature he A 0 3 x‖ ^ 2 + ‖curvature he A 1 2 x‖ ^ 2) := by
    simp only [energyDensity, Fin.sum_univ_three]
    rfl
  rw [h1]
  have h2 := fun i j => sq_nonneg ‖curvature he A i j x‖
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp only [h0, h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3] <;>
    linarith [h2 0 1, h2 0 2, h2 0 3, h2 1 2, h2 1 3, h2 2 3]

variable [FiniteDimensional ℝ E]

/-- The charge density of a smooth form is continuous. -/
theorem continuous_chargeDensity (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) :
    Continuous (chargeDensity he A) := by
  have h := fun i j => (contMDiff_curvature he hA i j).continuous
  exact (continuous_finsetSum _ fun i _ => (h _ _).inner (h _ _)).neg

/-- The energy density of a smooth form is continuous. -/
theorem continuous_energyDensity (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) :
    Continuous (energyDensity he A) := by
  have h := fun i j => (contMDiff_curvature he hA i j).continuous
  exact continuous_finsetSum _ fun i _ => ((h _ _).norm.pow 2).add ((h _ _).norm.pow 2)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The curvature of a form of finite energy is square integrable. -/
theorem memLp_curvature (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (h : Integrable (energyDensity he A) (frameVolume e)) (i j : Fin 4) :
    MemLp (curvature he A i j) 2 (frameVolume e) := by
  have hc := (contMDiff_curvature he hA i j).continuous
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
    (h.mono' (hc.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_))
  rw [Real.norm_of_nonneg (by positivity)]
  exact sq_norm_curvature_le he A i j x

/-- The transgression field of two forms of finite energy whose difference is in `L²` and `L⁴`. -/
theorem integrable_transgression (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i))
    (hEA : Integrable (energyDensity he A) (frameVolume e))
    (hEB : Integrable (energyDensity he B) (frameVolume e))
    (h2 : ∀ i, MemLp (fun x => B i x - A i x) 2 (frameVolume e))
    (h4 : ∀ i, MemLp (fun x => B i x - A i x) 4 (frameVolume e)) (l : Fin 4) :
    Integrable (transgression he A B l) (frameVolume e) := by
  have hb : ∀ i j, MemLp (fun x => ⁅B i x - A i x, B j x - A j x⁆) 2 (frameVolume e) := fun i j =>
    (memLp_mul_of_memLp_four (h4 i) (h4 j)).sub (memLp_mul_of_memLp_four (h4 j) (h4 i))
  have hc : ∀ i j, MemLp (fun x => curvature he A i j x + curvature he B i j x) 2
      (frameVolume e) := fun i j =>
    (memLp_curvature he hA hEA i j).add (memLp_curvature he hB hEB i j)
  exact integrable_wedgeField h2 (fun i j =>
    ((hc i j).const_smul (2⁻¹ : ℝ)).sub ((hb i j).const_smul (6⁻¹ : ℝ))) l

end Energy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]

/-- **The integral of a divergence is zero** if the field and its divergence are integrable, on a
manifold with an exhaustion of bounded slope. -/
theorem integral_divergence_eq_zero {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {τ : M → ℝ} (hτ : IsExhaustion e τ) {T : ι → M → ℝ}
    (hT : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (T i)) (hi : ∀ i, Integrable (T i) (frameVolume e))
    (hd : Integrable (fun x => ∑ i, (frameDeriv e i (T i) x + frameDivergence he i x * T i x))
      (frameVolume e)) :
    ∫ x, ∑ i, (frameDeriv e i (T i) x + frameDivergence he i x * T i x) ∂frameVolume e = 0 := by
  obtain ⟨ψ, C, hC, hψ, -, hc, hb, h0, h1⟩ := hτ.exists_cutoffs
  have hs : ∀ n, HasCompactSupport fun x => ψ n (τ x) := fun n =>
    hτ.hasCompactSupport_comp (h0 n)
  have key := fun n => (integral_sum_frameDeriv_mul_eq_neg he (c := fun x i => T i x)
    (fun i => (hT i).of_le (by simp)) (hc n).contMDiff (hs n)).2
  have hl : Tendsto (fun n => ∫ x, ψ n (τ x) *
      ∑ i, (frameDeriv e i (T i) x + frameDivergence he i x * T i x) ∂frameVolume e) atTop
      (𝓝 (∫ x, ∑ i, (frameDeriv e i (T i) x + frameDivergence he i x * T i x)
        ∂frameVolume e)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (hc n).contMDiff.continuous.aestronglyMeasurable.mul hd.aestronglyMeasurable)
      hd.norm (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb n x).1
    · obtain ⟨N, hN⟩ := exists_nat_gt (τ x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      rw [h1 n _ (by linarith), one_mul]
  have hr : Tendsto (fun n => ∫ x, ∑ i, frameDeriv e i (fun y => ψ n (τ y)) x * T i x
      ∂frameVolume e) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => C / (n + 1) * ∫ x, ∑ i, ‖T i x‖ ∂frameVolume e)
      (fun n => ?_) ?_
    · rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le ((integrable_finsetSum _ fun i _ =>
        (hi i).norm).const_mul _) (ae_of_all _ fun x => ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hb n x).2 i) (norm_nonneg _)
    · simpa using ((tendsto_const_div_atTop_nhds_zero_nat C).comp
        (tendsto_add_atTop_nat 1)).mul_const (∫ x, ∑ i, ‖T i x‖ ∂frameVolume e)
  refine tendsto_nhds_unique hl ?_
  simpa [key] using hr.neg

variable {e : Fin 4 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  {A B : Fin 4 → M → ℍ[ℝ]}

/-- **The charge depends on the ends only**: it is the same for connections of finite energy whose
difference is in `L²` and `L⁴`. -/
theorem charge_eq_of_memLp {τ : M → ℝ} (hτ : IsExhaustion e τ)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0)
    (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i)) (hB0 : ∀ i x, (B i x).re = 0)
    (hEA : Integrable (energyDensity he A) (frameVolume e))
    (hEB : Integrable (energyDensity he B) (frameVolume e))
    (h2 : ∀ i, MemLp (fun x => B i x - A i x) 2 (frameVolume e))
    (h4 : ∀ i, MemLp (fun x => B i x - A i x) 4 (frameVolume e)) :
    charge he A = charge he B := by
  have hi : ∀ {C : Fin 4 → M → ℍ[ℝ]}, (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (C i)) →
      Integrable (energyDensity he C) (frameVolume e) →
      Integrable (chargeDensity he C) (frameVolume e) := fun hC hE => hE.mono'
        (continuous_chargeDensity he hC).aestronglyMeasurable
        (ae_of_all _ fun x => abs_chargeDensity_le he _ x)
  have hs := fun x => chargeDensity_sub he hA hA0 hB hB0 x
  have h := integral_divergence_eq_zero he hτ (contMDiff_transgression he hA hB)
    (integrable_transgression he hA hB hEA hEB h2 h4)
    (((hi hB hEB).sub (hi hA hEA)).congr (ae_of_all _ hs))
  rw [← integral_congr_ae (ae_of_all _ hs), integral_sub (hi hB hEB) (hi hA hEA)] at h
  rw [charge, charge, sub_eq_zero.1 h]

end FurtherProofs.PropertyP
