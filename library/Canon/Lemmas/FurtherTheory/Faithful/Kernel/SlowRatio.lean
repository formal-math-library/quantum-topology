/-
Ratios of integrals that move slowly along a second order evolution equation.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Canon.Lemmas.Analysis.ParametricManifoldIntegral
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.OperatorBound
import Canon.Lemmas.Manifold.DifferentialOperator.VolumePositive

/-!
# Slow ratios

On a closed manifold let the non-negative functions `ρ` satisfy the evolution equation
`∂ρ/∂t = -(D ρ + k γ ρ) / 2(k + l) + β ρ`, with a second order operator `D` without zero order
term, a function `γ`, and a function `β` of time alone.  Weighted by a positive function that
depends on `γ` only, the averages of any fixed function over `ρ` move by `O(1/k)`.

## Main results

* `FurtherTheory.Faithful.contMDiff_primitive`: primitives in the time of smooth functions.
* `FurtherTheory.Faithful.exists_weight_ratio_sub_le`: the estimate.
-/

open Bundle MeasureTheory Manifold Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- If two functions of time change at the same relative rate up to errors of at most `ε` times the
second one, which is positive, and the first is at most `B` times the second, then their ratio
moves in unit time by at most `(1 + B) ε`. -/
theorem abs_div_sub_div_le {N M E F β : ℝ → ℝ} {ε B : ℝ}
    (hN : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt N (E t + β t * N t) t)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt M (F t + β t * M t) t)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < M t) (hE : ∀ t ∈ Icc (0 : ℝ) 1, |E t| ≤ ε * M t)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, |F t| ≤ ε * M t) (hB : ∀ t ∈ Icc (0 : ℝ) 1, |N t| ≤ B * M t) :
    |N 1 / M 1 - N 0 / M 0| ≤ (1 + B) * ε := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => N t / M t)
      ((E t * M t - N t * F t) / M t ^ 2) (Icc 0 1) t := fun t ht =>
    (((hN t ht).div (hM t ht) (hpos t ht).ne').congr_deriv (by ring)).hasDerivWithinAt
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖(E t * M t - N t * F t) / M t ^ 2‖ ≤ (1 + B) * ε := fun t ht => by
    have h0 := hpos t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos h0 2), div_le_iff₀ (pow_pos h0 2)]
    calc |E t * M t - N t * F t| ≤ |E t| * M t + |N t| * |F t| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos h0]
      _ ≤ ε * M t * M t + B * M t * (ε * M t) := add_le_add
          (mul_le_mul_of_nonneg_right (hE t ht) h0.le)
          (mul_le_mul (hB t ht) (hF t ht) (abs_nonneg _) ((abs_nonneg _).trans (hB t ht)))
      _ = (1 + B) * ε * M t ^ 2 := by ring
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simpa using h

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) ∞ X]

/-- The primitive in the time of a smooth function of time and place is smooth. -/
theorem contMDiff_primitive {γ : ℝ × X → ℝ}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ γ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × X => ∫ s in (0 : ℝ)..q.1, γ (s, q.2) := by
  intro q₀
  set e := extChartAt (𝓡 n) q₀.2
  have hU : IsOpen (univ ×ˢ e.target : Set (ℝ × EuclideanSpace ℝ (Fin n))) :=
    isOpen_univ.prod (isOpen_extChartAt_target _)
  have hF : ContDiffOn ℝ ∞ (fun p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ =>
      γ (p.1.1 * p.2, e.symm p.1.2)) ((univ ×ˢ e.target) ×ˢ univ) := by
    have h1 : ContMDiffOn 𝓘(ℝ, (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ) (𝓡 n) ∞
        (fun p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ => e.symm p.1.2)
        ((univ ×ˢ e.target) ×ˢ univ) :=
      (contMDiffOn_extChartAt_symm q₀.2).comp
        (contDiff_snd.comp contDiff_fst).contMDiff.contMDiffOn fun p hp => hp.1.2
    have h2 : ContMDiff 𝓘(ℝ, (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ) 𝓘(ℝ, ℝ) ∞
        fun p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ => p.1.1 * p.2 :=
      ((contDiff_fst.comp contDiff_fst).mul contDiff_snd).contMDiff
    exact (hγ.comp_contMDiffOn (h2.contMDiffOn.prodMk h1)).contDiffOn
  have hint := (contDiff_fst (𝕜 := ℝ) (n := ∞)).contDiffOn.mul
    (ParametricInterval.contDiffOn_integral (a := 0) (b := 1) hU hF)
  have hmem : (q₀.1, e q₀.2) ∈ (univ ×ˢ e.target : Set (ℝ × EuclideanSpace ℝ (Fin n))) :=
    ⟨mem_univ _, mem_extChartAt_target _⟩
  have hc : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ∞
      (fun q : ℝ × X => (q.1, e q.2)) q₀ :=
    contMDiffAt_fst.prodMk_space
      ((contMDiffAt_extChartAt (I := 𝓡 n) (x := q₀.2)).comp q₀ contMDiffAt_snd)
  refine ((hint.contMDiffOn.contMDiffAt (hU.mem_nhds hmem)).comp q₀ hc).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡 n) q₀.2)]
    with q hq
  have h := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun s => γ (s, q.2)) q.1
  simp only [mul_zero, mul_one] at h
  simp only [Function.comp_apply, e.left_inv hq, h]

/-- A second order operator with smooth coefficients keeps functions smooth. -/
theorem contMDiff_fieldOperators {ι : Type*} [Fintype ι] {W : ι → Π x : X, TangentSpace (𝓡 n) x}
    (hW : ∀ i, ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, W i x⟩ : TangentBundle (𝓡 n) X))
    {A : ι → ι → ℝ × X → ℝ} (hA : ∀ i j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (A i j))
    {B : ι → ℝ × X → ℝ} (hB : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (B i)) (t : ℝ)
    {ρ : X → ℝ} (hρ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fieldOperators W A B t ρ) := by
  have hslice : ContMDiff (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ fun x : X => (t, x) :=
    contMDiff_const.prodMk contMDiff_id
  exact (ContMDiff.sum fun i _ => contMDiff_mfderiv_apply (ContMDiff.sum fun j _ =>
    ((hA i j).comp hslice).mul (contMDiff_mfderiv_apply hρ (hW j))) (hW i)).add
      (ContMDiff.sum fun i _ => ((hB i).comp hslice).mul (contMDiff_mfderiv_apply hρ (hW i)))

variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : X => TangentSpace (𝓡 n) x))

/-- **Slow ratios.**  There is a positive weight, depending on `γ` only, such that the weighted
average of a fixed function over a non-negative solution of
`∂ρ/∂t = -(D ρ + k γ ρ) / 2(k + l) + β ρ` moves by `O(1/k)` in unit time. -/
theorem exists_weight_ratio_sub_le {ι : Type*} [Fintype ι] {W : ι → Π x : X, TangentSpace (𝓡 n) x}
    (hW : ∀ i, ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, W i x⟩ : TangentBundle (𝓡 n) X))
    {A : ι → ι → ℝ × X → ℝ} (hA : ∀ i j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (A i j))
    {B : ι → ℝ × X → ℝ} (hB : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (B i))
    {γ : ℝ × X → ℝ} (hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ γ) (l : ℝ) :
    ∃ w : ℝ × X → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ w ∧ (∀ q, 0 < w q) ∧
      ∀ f : X → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → ∃ C, 0 ≤ C ∧ ∀ k : ℝ, 0 < k + l →
        ∀ ρ : ℝ × X → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ ρ → (∀ q, 0 ≤ ρ q) →
          (∀ t, ∃ x, ρ (t, x) ≠ 0) → ∀ β : ℝ → ℝ,
          (∀ t x, HasDerivAt (fun s => ρ (s, x)) (β t * ρ (t, x) -
            (fieldOperators W A B t (fun y => ρ (t, y)) x + k * (γ (t, x) * ρ (t, x))) /
              (2 * (k + l))) t) →
          |(∫ x, f x * (w (1, x) * ρ (1, x)) ∂Riemannian.volumeMeasure g) /
              (∫ x, w (1, x) * ρ (1, x) ∂Riemannian.volumeMeasure g) -
            (∫ x, f x * (w (0, x) * ρ (0, x)) ∂Riemannian.volumeMeasure g) /
              (∫ x, w (0, x) * ρ (0, x) ∂Riemannian.volumeMeasure g)| ≤ C / (k + l) := by
  have := Riemannian.volumeMeasure_isFiniteMeasure g
  set μ := Riemannian.volumeMeasure g with hμ
  let w : ℝ × X → ℝ := fun q => Real.exp ((1 / 2) * ∫ s in (0 : ℝ)..q.1, γ (s, q.2))
  have hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ w :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul (contMDiff_primitive hγ))
  have hw0 : ∀ q, 0 < w q := fun q => Real.exp_pos _
  have hwd : ∀ t x, HasDerivAt (fun s => w (s, x)) (1 / 2 * γ (t, x) * w (t, x)) t := fun t x => by
    have hc : Continuous fun s => γ (s, x) :=
      hγ.continuous.comp (continuous_id.prodMk continuous_const)
    have h := ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul (1 / 2 : ℝ)).exp
    exact h.congr_deriv (mul_comm _ _)
  have hslice : ∀ {ψ : ℝ × X → ℝ}, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ ψ → ∀ t,
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => ψ (t, x) := fun hψ t =>
    hψ.comp (contMDiff_const.prodMk contMDiff_id)
  have hint : ∀ {h : X → ℝ}, Continuous h → Integrable h μ := fun hh =>
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the error terms
  have herr : ∀ f : X → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ ρ : X → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ → (∀ x, 0 ≤ ρ x) →
        |∫ x, f x * (w (t, x) * (l * γ (t, x) * ρ x - fieldOperators W A B t ρ x)) ∂μ| ≤
          C * ∫ x, w (t, x) * ρ x ∂μ := by
    intro f hf
    have hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × X => f q.2 * w q :=
      (hf.comp contMDiff_snd).mul hw
    obtain ⟨C₁, hC₁, h₁⟩ := exists_integral_fieldOperators_le g hW hA hB hφ
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set X)) := isCompact_Icc.prod isCompact_univ
    obtain ⟨C₂, h₂⟩ := hK.exists_bound_of_continuousOn
      (hφ.continuous.mul (continuous_const.mul hγ.continuous) :
        Continuous fun q => f q.2 * w q * (l * γ q)).continuousOn
    obtain ⟨C₃, h₃⟩ := hK.exists_bound_of_continuousOn
      (hw.continuous.inv₀ fun q => (hw0 q).ne').continuousOn
    refine ⟨(C₁ + |C₂|) * |C₃|, by positivity, fun t ht ρ hρ hρ0 => ?_⟩
    have hD := (contMDiff_fieldOperators hW hA hB t hρ).continuous
    have hc := fun {ψ : ℝ × X → ℝ} (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ ψ) =>
      (hslice hψ t).continuous
    have i₁ : Integrable (fun x => f x * w (t, x) * (l * γ (t, x)) * ρ x) μ :=
      hint (((hf.continuous.mul (hc hw)).mul (continuous_const.mul (hc hγ))).mul hρ.continuous)
    have i₂ : Integrable (fun x => f x * w (t, x) * fieldOperators W A B t ρ x) μ :=
      hint ((hf.continuous.mul (hc hw)).mul hD)
    have e : ∫ x, f x * (w (t, x) * (l * γ (t, x) * ρ x - fieldOperators W A B t ρ x)) ∂μ =
        ∫ x, f x * w (t, x) * (l * γ (t, x)) * ρ x ∂μ -
          ∫ x, f x * w (t, x) * fieldOperators W A B t ρ x ∂μ := by
      rw [← integral_sub i₁ i₂]
      exact integral_congr_ae (.of_forall fun x => by ring)
    have hle : ∫ x, ρ x ∂μ ≤ |C₃| * ∫ x, w (t, x) * ρ x ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono (hint hρ.continuous)
        (hint (continuous_const.mul ((hc hw).mul hρ.continuous))) fun x => ?_
      have h := (h₃ (t, x) ⟨ht, mem_univ x⟩).trans (le_abs_self _)
      rw [Pi.inv_apply, Real.norm_of_nonneg (inv_pos.2 (hw0 _)).le,
        inv_le_iff_one_le_mul₀ (hw0 _)] at h
      calc ρ x ≤ |C₃| * w (t, x) * ρ x := le_mul_of_one_le_left (hρ0 x) h
        _ = |C₃| * (w (t, x) * ρ x) := mul_assoc _ _ _
    have h₂' : |∫ x, f x * w (t, x) * (l * γ (t, x)) * ρ x ∂μ| ≤ |C₂| * ∫ x, ρ x ∂μ := by
      rw [← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (integral_mono i₁.abs
        ((hint hρ.continuous).const_mul _) fun x => ?_)
      simp only [abs_mul _ (ρ x), abs_of_nonneg (hρ0 x)]
      exact mul_le_mul_of_nonneg_right ((h₂ (t, x) ⟨ht, mem_univ x⟩).trans (le_abs_self _)) (hρ0 x)
    rw [e]
    calc |_ - _| ≤ |C₂| * ∫ x, ρ x ∂μ + C₁ * ∫ x, ρ x ∂μ :=
          (abs_sub _ _).trans (add_le_add h₂' (h₁ t ht ρ hρ hρ0))
      _ = (C₁ + |C₂|) * ∫ x, ρ x ∂μ := by ring
      _ ≤ (C₁ + |C₂|) * (|C₃| * ∫ x, w (t, x) * ρ x ∂μ) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := (mul_assoc _ _ _).symm
  refine ⟨w, hw, hw0, fun f hf => ?_⟩
  obtain ⟨C, hC, hCf⟩ := herr f hf
  obtain ⟨C', hC', hC1⟩ := herr (fun _ => 1) contMDiff_const
  obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
  refine ⟨(1 + |b|) * (max C C' / 2), by positivity, fun k hk ρ hρ hρ0 hne β hev => ?_⟩
  -- the derivative of a weighted integral
  have hder : ∀ f : X → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → ∀ t,
      HasDerivAt (fun s => ∫ x, f x * (w (s, x) * ρ (s, x)) ∂μ)
        ((∫ x, f x * (w (t, x) * (l * γ (t, x) * ρ (t, x) -
          fieldOperators W A B t (fun y => ρ (t, y)) x)) ∂μ) / (2 * (k + l)) +
            β t * ∫ x, f x * (w (t, x) * ρ (t, x)) ∂μ) t := by
    intro f hf t
    have hwρ := (hw.mul hρ).contMDiffOn (s := univ ×ˢ univ)
    have h1 := ParametricManifoldIntegral.hasFDerivAt_integral (μ := μ) isOpen_univ hf.continuous
      hwρ (mem_univ t)
    have h2 := ParametricManifoldIntegral.fderiv_integral_apply (μ := μ) isOpen_univ hf.continuous
      hwρ (mem_univ t) (1 : ℝ)
    have hD := (contMDiff_fieldOperators hW hA hB t (hslice hρ t)).continuous
    have hk0 := hk.ne'
    have e : ∀ x, fderiv ℝ (fun z => (w * ρ) (z, x)) t (1 : ℝ) =
        w (t, x) * (l * γ (t, x) * ρ (t, x) - fieldOperators W A B t (fun y => ρ (t, y)) x) /
          (2 * (k + l)) + β t * (w (t, x) * ρ (t, x)) := fun x => by
      have h3 : HasDerivAt (fun z => (w * ρ) (z, x)) _ t := (hwd t x).mul (hev t x)
      rw [h3.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
      field_simp
      ring
    have i₁ : Integrable (fun x => f x * (w (t, x) * (l * γ (t, x) * ρ (t, x) -
        fieldOperators W A B t (fun y => ρ (t, y)) x))) μ :=
      hint (hf.continuous.mul ((hslice hw t).continuous.mul (((continuous_const.mul
        (hslice hγ t).continuous).mul (hslice hρ t).continuous).sub hD)))
    have i₂ : Integrable (fun x => f x * (w (t, x) * ρ (t, x))) μ :=
      hint (hf.continuous.mul ((hslice hw t).continuous.mul (hslice hρ t).continuous))
    refine (h1.differentiableAt.hasDerivAt).congr_deriv ?_
    rw [← fderiv_apply_one_eq_deriv, h2, ← integral_div, ← integral_const_mul,
      ← integral_add (i₁.div_const _) (i₂.const_mul _)]
    exact integral_congr_ae (.of_forall fun x => by simp only [e, smul_eq_mul]; ring)
  have hpos : ∀ t, 0 < ∫ x, w (t, x) * ρ (t, x) ∂μ := fun t => by
    have := Riemannian.volumeMeasure_isOpenPosMeasure g
    obtain ⟨x, hx⟩ := hne t
    have hc := ((hslice hw t).mul (hslice hρ t)).continuous
    exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun y => mul_nonneg (hw0 _).le (hρ0 _))
      (mul_ne_zero (hw0 _).ne' hx)
  have hk2 : 0 < 2 * (k + l) := by positivity
  have hbound : ∀ {c C : ℝ} {t : ℝ}, |c| ≤ C * ∫ x, w (t, x) * ρ (t, x) ∂μ → ∀ {D : ℝ}, C ≤ D →
      |c / (2 * (k + l))| ≤ D / (2 * (k + l)) * ∫ x, w (t, x) * ρ (t, x) ∂μ := fun h D hD => by
    rw [abs_div, abs_of_pos hk2, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right hD (hpos _).le)) hk2.le
  have h := abs_div_sub_div_le (fun t _ => hder f hf t)
    (fun t _ => by simpa only [one_mul] using hder (fun _ => 1) contMDiff_const t)
    (fun t _ => hpos t)
    (fun t ht => hbound (hCf t ht _ (hslice hρ t) fun x => hρ0 _) (le_max_left C C'))
    (fun t ht => hbound (by simpa only [one_mul] using hC1 t ht _ (hslice hρ t) fun x => hρ0 _)
      (le_max_right C C')) (B := |b|) fun t _ => ?_
  · refine h.trans_eq ?_
    field_simp
  · have hc := ((hslice hw t).mul (hslice hρ t)).continuous
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono (hint (hf.continuous.mul hc)).abs
      ((hint hc).const_mul _) fun x => ?_)
    have h0 : 0 ≤ w (t, x) * ρ (t, x) := mul_nonneg (hw0 _).le (hρ0 _)
    simp only [abs_mul (f x), abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right ((hb x (mem_univ x)).trans (le_abs_self b)) h0

end FurtherTheory.Faithful

end
