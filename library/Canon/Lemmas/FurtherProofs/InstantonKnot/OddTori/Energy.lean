/-
A gap for connections with little energy along odd tori.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Gap

/-!
# A gap from little energy

Let a bundle over a closed four-manifold be odd over the tori of a band.  If the energy of a
connection for some metric is small compared with the size of the band, then its covariant
derivative bounds test sections in `L²`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.curvatureAlong_stretch`: the curvature along a map
  does not depend on the metric.
* `FurtherProofs.InstantonKnot.QuaternionBundle.sq_setIntegral_norm_curvatureAlong_le`: the
  curvature and the energy.
* `FurtherProofs.InstantonKnot.exists_hasGap_of_energy`: the bound.
* `FurtherProofs.InstantonKnot.exists_hasGap_of_energy_of_weight`: with a weight for the tori.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The value of a two-form on two vectors. -/
private theorem norm_sum_sum_smul_sq_le {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (a b : Fin n → ℝ) {Φ : Fin n → Fin n → V} (hΦ : ∀ i j, Φ i j = -Φ j i) :
    2 * ‖∑ i, ∑ j, (a i * b j) • Φ i j‖ ^ 2 ≤
      (∑ i, a i ^ 2) * (∑ i, b i ^ 2) * ∑ i, ∑ j, ‖Φ i j‖ ^ 2 := by
  have h1 : (2 : ℝ) • ∑ i, ∑ j, (a i * b j) • Φ i j =
      ∑ i, ∑ j, (a i * b j - a j * b i) • Φ i j := by
    have h2 : ∑ i, ∑ j, (a j * b i) • Φ i j = -∑ i, ∑ j, (a i * b j) • Φ i j := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hΦ j i, smul_neg]
    simp only [sub_smul, Finset.sum_sub_distrib, h2, sub_neg_eq_add, two_smul]
  have h3 : ∑ i, ∑ j, (a i * b j - a j * b i) ^ 2 ≤ 2 * ((∑ i, a i ^ 2) * ∑ i, b i ^ 2) := by
    have h4 : ∑ i, ∑ j, a j ^ 2 * b i ^ 2 = ∑ i, ∑ j, a i ^ 2 * b j ^ 2 := Finset.sum_comm
    have h5 (i j : Fin n) : (a i * b j - a j * b i) ^ 2 =
        a i ^ 2 * b j ^ 2 + a j ^ 2 * b i ^ 2 - 2 * (a i * b i * (a j * b j)) := by ring
    have h6 := sq_nonneg (∑ i, a i * b i)
    rw [sq, Finset.sum_mul_sum] at h6
    have h7 : ∑ i, ∑ j, 2 * (a i * b i * (a j * b j)) = 2 * ∑ i, ∑ j, a i * b i * (a j * b j) := by
      simp only [Finset.mul_sum]
    simp only [h5, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h4, h7, Finset.sum_mul_sum]
    linarith
  have h4 : ‖∑ i, ∑ j, (a i * b j - a j * b i) • Φ i j‖ ^ 2 ≤
      (∑ i, ∑ j, (a i * b j - a j * b i) ^ 2) * ∑ i, ∑ j, ‖Φ i j‖ ^ 2 := by
    simp only [← Fintype.sum_prod_type']
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
    simp only [sq_abs]
  rw [← h1, norm_smul, mul_pow] at h4
  have h5 := h4.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  norm_num at h5
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

namespace QuaternionBundle

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {φ : P → M} {T : MetricFrame I M n}
  {F : QuaternionBundle T} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

theorem curvatureAlong_eq_sum (z v w : P) : F.curvatureAlong A φ z v w =
    ∑ i, ∑ j, (T.coeff i (φ z) (mfderiv 𝓘(ℝ, P) I φ z v) *
      T.coeff j (φ z) (mfderiv 𝓘(ℝ, P) I φ z w)) • F.curvature A i j (φ z) := by
  rw [curvatureAlong, T.value_apply, T.value_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]; rfl

/-- **The curvature along a map** does not depend on the metric. -/
theorem curvatureAlong_stretch {T : MetricFrame I M 4} {F : QuaternionBundle T} (G : T.Stretch)
    {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {z : P} (hA : F.forms.IsSmoothAt A (φ z)) (v w : P) :
    (F.stretch G).curvatureAlong (G.components A) φ z v w = F.curvatureAlong A φ z v w := by
  have h1 (u : TangentSpace I (φ z)) (i : Fin 4) : T.coeff i (φ z) u =
      ∑ p, (T.stretch G).coeff p (φ z) u * G.toFun (φ z) p i := by
    conv_lhs => rw [← (T.stretch G).sum_coeff_smul (φ z) u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => (map_smul _ _ _).trans ?_
    exact congrArg (_ * ·) (T.coeff_sum_smul (φ z) (G.toFun (φ z) p) i)
  have h2 (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℍ[ℝ]) :
      ∑ p, ∑ q, ∑ i, ∑ j, t p q i j = ∑ i, ∑ j, ∑ p, ∑ q, t p q i j := by
    simpa only [Fintype.sum_prod_type] using Finset.sum_comm (s := .univ) (t := .univ)
      (f := fun x y : Fin 4 × Fin 4 => t x.1 x.2 y.1 y.2)
  rw [curvatureAlong_eq_sum, curvatureAlong_eq_sum]
  simp only [F.curvature_stretch G hA, PropertyP.rotated, h1, Finset.sum_mul_sum, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [h2]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [mul_mul_mul_comm]

variable [BoundarylessManifold I M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [CompactSpace M] [MeasureSpace P] [BorelSpace P]
  [IsFiniteMeasureOnCompacts (volume : Measure P)]

variable {ρ : P → ℝ} (hρ : Continuous ρ) (hρ0 : ∀ p, 0 ≤ ρ p)
include hρ hρ0

omit [NormedSpace ℝ P] in
/-- The square of an integral over a compact set with a weight. -/
private theorem sq_setIntegral_le {f : P → ℝ} (hf : Continuous f) {K : Set P} (hK : IsCompact K) :
    (∫ p in K, ρ p * f p) ^ 2 ≤ (∫ p in K, ρ p) * ∫ p in K, ρ p * f p ^ 2 := by
  have hi {g : P → ℝ} (hg : Continuous g) : IntegrableOn g K :=
    hg.continuousOn.integrableOn_compact hK
  have h1 := discrim_le_zero (a := ∫ p in K, ρ p) (b := -2 * ∫ p in K, ρ p * f p)
    (c := ∫ p in K, ρ p * f p ^ 2) fun t => by
      have h2 : 0 ≤ ∫ p in K, ρ p * (f p - t) ^ 2 :=
        integral_nonneg fun p => mul_nonneg (hρ0 p) (sq_nonneg _)
      have h3 (p : P) : ρ p * (f p - t) ^ 2 =
          ρ p * f p ^ 2 - 2 * t * (ρ p * f p) + t ^ 2 * ρ p := by ring
      simp only [h3] at h2
      rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)),
        integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul,
        integral_const_mul] at h2
      linarith
  rw [discrim] at h1
  linarith

/-- **The curvature and the energy** along a compact part of a map with a weight, if the function
`e` bounds the density of the energy. -/
theorem sq_setIntegral_mul_norm_curvatureAlong_le (hA : F.IsConnection A)
    (hφ : ContMDiff 𝓘(ℝ, P) I ∞ φ) {K : Set P} (hK : IsCompact K) {c : ℝ≥0}
    (hc : ((volume.restrict K).withDensity fun p => ENNReal.ofReal (ρ p)).map φ ≤
      (c : ℝ≥0∞) • T.volume) {v w : P} {a b : ℝ}
    (ha : ∀ p ∈ K, ∑ i, T.coeff i (φ p) (mfderiv 𝓘(ℝ, P) I φ p v) ^ 2 ≤ a ^ 2)
    (hb : ∀ p ∈ K, ∑ i, T.coeff i (φ p) (mfderiv 𝓘(ℝ, P) I φ p w) ^ 2 ≤ b ^ 2) {e : M → ℝ}
    (he : Continuous e) (heA : ∀ x, ∑ i, ∑ j, ‖F.curvature A i j x‖ ^ 2 ≤ 2 * e x) :
    (∫ p in K, ρ p * ‖F.curvatureAlong A φ p v w‖) ^ 2 ≤
      (∫ p in K, ρ p) * (a ^ 2 * b ^ 2 * (c * ∫ x, e x ∂T.volume)) := by
  have he0 (x : M) : 0 ≤ e x := by
    have h1 : 0 ≤ ∑ i, ∑ j, ‖F.curvature A i j x‖ ^ 2 := by positivity
    linarith [heA x]
  have hcv := F.continuous_norm_curvatureAlong hA hφ v w
  refine (sq_setIntegral_le hρ hρ0 hcv hK).trans
    (mul_le_mul_of_nonneg_left ?_ (integral_nonneg hρ0))
  have h1 (p : P) (hp : p ∈ K) :
      ‖F.curvatureAlong A φ p v w‖ ^ 2 ≤ a ^ 2 * b ^ 2 * e (φ p) := by
    have h2 := norm_sum_sum_smul_sq_le (fun i => T.coeff i (φ p) (mfderiv 𝓘(ℝ, P) I φ p v))
      (fun i => T.coeff i (φ p) (mfderiv 𝓘(ℝ, P) I φ p w)) (Φ := fun i j => F.curvature A i j (φ p))
      fun i j => F.curvature_swap A i j _
    rw [← curvatureAlong_eq_sum] at h2
    have h3 := mul_le_mul (mul_le_mul (ha p hp) (hb p hp) (Finset.sum_nonneg fun i _ => sq_nonneg _)
      (sq_nonneg a)) (heA (φ p)) (by positivity) (by positivity)
    linarith
  have h2 : ∫ p in K, ρ p * e (φ p) ≤ c * ∫ x, e x ∂T.volume := by
    have h3 := integral_mono_measure hc (ae_of_all _ he0)
      ((he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).smul_measure
        ENNReal.coe_ne_top)
    rw [integral_map hφ.continuous.aemeasurable he.aestronglyMeasurable, integral_smul_measure,
      ENNReal.coe_toReal, smul_eq_mul, integral_withDensity_eq_integral_toReal_smul
        hρ.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h3
    simpa only [ENNReal.toReal_ofReal (hρ0 _), smul_eq_mul] using h3
  have hi {g : P → ℝ} (hg : Continuous g) : IntegrableOn g K :=
    hg.continuousOn.integrableOn_compact hK
  have h3 : IntegrableOn (fun p => a ^ 2 * b ^ 2 * (ρ p * e (φ p))) K :=
    hi (continuous_const.mul (hρ.mul (he.comp hφ.continuous)))
  refine (setIntegral_mono_on (hi (hρ.mul (hcv.pow 2))) h3 hK.measurableSet fun p hp =>
    (mul_le_mul_of_nonneg_left (h1 p hp) (hρ0 p)).trans_eq (mul_left_comm _ _ _)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

omit hρ hρ0 in
/-- **The curvature and the energy** along a compact part of a map, if the function `e` bounds the
density of the energy. -/
theorem sq_setIntegral_norm_curvatureAlong_le (hA : F.IsConnection A)
    (hφ : ContMDiff 𝓘(ℝ, P) I ∞ φ) {K : Set P} (hK : IsCompact K) {c : ℝ≥0}
    (hc : (volume.restrict K).map φ ≤ (c : ℝ≥0∞) • T.volume) {v w : P} {a b : ℝ}
    (ha : ∀ p ∈ K, ∑ i, T.coeff i (φ p) (mfderiv 𝓘(ℝ, P) I φ p v) ^ 2 ≤ a ^ 2)
    (hb : ∀ p ∈ K, ∑ i, T.coeff i (φ p) (mfderiv 𝓘(ℝ, P) I φ p w) ^ 2 ≤ b ^ 2) {e : M → ℝ}
    (he : Continuous e) (heA : ∀ x, ∑ i, ∑ j, ‖F.curvature A i j x‖ ^ 2 ≤ 2 * e x) :
    (∫ p in K, ‖F.curvatureAlong A φ p v w‖) ^ 2 ≤
      volume.real K * (a ^ 2 * b ^ 2 * (c * ∫ x, e x ∂T.volume)) := by
  simpa using sq_setIntegral_mul_norm_curvatureAlong_le (ρ := fun _ => 1) continuous_const
    (fun _ => zero_le_one) hA hφ hK (by simpa using hc) ha hb he heA

end QuaternionBundle

variable [BoundarylessManifold I M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasureSpace W]
  [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)] {Φ : W × (ℝ × ℝ) → M}

/-- **A gap from little energy** for any metric `G`, with a weight `ρ` for the tori: their circles
are at most `a` and `b` long for `G`, and the measure of the band is at most `c` times the volume of
`G`. -/
theorem exists_hasGap_of_energy_of_weight (T : MetricFrame I M 4)
    (hΦ : ContMDiff 𝓘(ℝ, W × (ℝ × ℝ)) I ∞ Φ) (hd : finrank ℝ W + 2 = finrank ℝ E) {D : Set W}
    (hD : IsCompact D)
    (hΦD : ∀ p ∈ D ×ˢ Icc 0 1, Function.Injective (mfderiv 𝓘(ℝ, W × (ℝ × ℝ)) I Φ p))
    {ρ : W → ℝ} (hρ : Continuous ρ) (hρ0 : ∀ w, 0 ≤ ρ w) {a b e : ℝ} {c : ℝ≥0}
    (he : a ^ 2 * b ^ 2 * (c * e) < ∫ w in D, ρ w) :
    ∃ C : ℝ≥0, ∀ (F : QuaternionBundle T) (A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (G : T.Stretch),
      F.IsConnection A → (∀ w ∈ D, F.IsOddTorus fun z => Φ (w, z)) →
      ((volume.restrict (D ×ˢ Icc 0 1)).withDensity fun p => ENNReal.ofReal (ρ p.1)).map Φ ≤
        (c : ℝ≥0∞) • (T.stretch G).volume →
      (∀ p ∈ D ×ˢ Icc 0 1, ∑ i, (T.stretch G).coeff i (Φ p)
        (mfderiv 𝓘(ℝ, W × (ℝ × ℝ)) I Φ p (0, (1, 0))) ^ 2 ≤ a ^ 2) →
      (∀ p ∈ D ×ˢ Icc 0 1, ∑ i, (T.stretch G).coeff i (Φ p)
        (mfderiv 𝓘(ℝ, W × (ℝ × ℝ)) I Φ p (0, (0, 1))) ^ 2 ≤ b ^ 2) →
      ∫ x, (F.stretch G).energyDensity (G.components A) x ∂(T.stretch G).volume ≤ e →
        F.HasGap A C := by
  have hDQ : IsCompact (D ×ˢ Icc (0 : ℝ × ℝ) 1) := hD.prod isCompact_Icc
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod _ _).IsAddHaarMeasure
  have : (volume : Measure (W × (ℝ × ℝ))).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod _ _).IsAddHaarMeasure
  set d := ∫ w in D, ρ w
  have hd0 : 0 ≤ d := integral_nonneg hρ0
  obtain ⟨C, hC⟩ := exists_hasGap_of_weight T hΦ hd hD hΦD hρ hρ0
    (κ := (d + a ^ 2 * b ^ 2 * (c * e)) / 2) (by linarith)
  refine ⟨C, fun F A G hA hF hG ha hb hE => hC F A hA hF ?_⟩
  have hρ' : Continuous fun p : W × (ℝ × ℝ) => ρ p.1 := hρ.comp continuous_fst
  have h1 := QuaternionBundle.sq_setIntegral_mul_norm_curvatureAlong_le hρ' (fun p => hρ0 p.1)
    ((F.isConnection_components G).2 hA) hΦ hDQ hG ha hb
    ((F.stretch G).continuous_energyDensity ((F.isConnection_components G).2 hA))
    fun x => ((F.stretch G).two_mul_energyDensity _ x).ge
  have h2 : ∫ p in D ×ˢ Icc (0 : ℝ × ℝ) 1, ρ p.1 = d := by
    have h3 := setIntegral_prod_mul ρ (fun _ : ℝ × ℝ => (1 : ℝ)) D (Icc 0 1) (μ := volume)
      (ν := volume)
    simp only [mul_one] at h3
    refine h3.trans ?_
    rw [setIntegral_const, measureReal_def, volume_unitSquare]
    simp [d]
  simp only [QuaternionBundle.curvatureAlong_stretch G (hA.1.isSmoothAt _), h2] at h1
  have h3 : a ^ 2 * b ^ 2 * (c * ∫ x, (F.stretch G).energyDensity (G.components A) x
      ∂(T.stretch G).volume) ≤ a ^ 2 * b ^ 2 * (c * e) := by gcongr
  have h4 : 0 ≤ ∫ x, (F.stretch G).energyDensity (G.components A) x ∂(T.stretch G).volume :=
    integral_nonneg ((F.stretch G).energyDensity_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left h3 hd0
  refine abs_le_of_sq_le_sq' (h1.trans (h5.trans ?_)) ?_ |>.2
  · nlinarith [sq_nonneg (d - a ^ 2 * b ^ 2 * (c * e))]
  · have h6 : 0 ≤ a ^ 2 * b ^ 2 * (c * e) := le_trans (by positivity) h3
    positivity

/-- **A gap from little energy** for any metric `G`: the circles of the tori are at most `a` and `b`
long for `G`, and the measure of the band is at most `c` times the volume of `G`. -/
theorem exists_hasGap_of_energy (T : MetricFrame I M 4) (hΦ : ContMDiff 𝓘(ℝ, W × (ℝ × ℝ)) I ∞ Φ)
    (hd : finrank ℝ W + 2 = finrank ℝ E) {D : Set W} (hD : IsCompact D)
    (hΦD : ∀ p ∈ D ×ˢ Icc 0 1, Function.Injective (mfderiv 𝓘(ℝ, W × (ℝ × ℝ)) I Φ p))
    {a b e : ℝ} {c : ℝ≥0} (he : a ^ 2 * b ^ 2 * (c * e) < volume.real D) :
    ∃ C : ℝ≥0, ∀ (F : QuaternionBundle T) (A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (G : T.Stretch),
      F.IsConnection A → (∀ w ∈ D, F.IsOddTorus fun z => Φ (w, z)) →
      (volume.restrict (D ×ˢ Icc 0 1)).map Φ ≤ (c : ℝ≥0∞) • (T.stretch G).volume →
      (∀ p ∈ D ×ˢ Icc 0 1, ∑ i, (T.stretch G).coeff i (Φ p)
        (mfderiv 𝓘(ℝ, W × (ℝ × ℝ)) I Φ p (0, (1, 0))) ^ 2 ≤ a ^ 2) →
      (∀ p ∈ D ×ˢ Icc 0 1, ∑ i, (T.stretch G).coeff i (Φ p)
        (mfderiv 𝓘(ℝ, W × (ℝ × ℝ)) I Φ p (0, (0, 1))) ^ 2 ≤ b ^ 2) →
      ∫ x, (F.stretch G).energyDensity (G.components A) x ∂(T.stretch G).volume ≤ e →
        F.HasGap A C := by
  simpa only [ENNReal.ofReal_one, withDensity_const, one_smul] using
    exists_hasGap_of_energy_of_weight T hΦ hd hD hΦD (ρ := fun _ => 1) continuous_const
      (fun _ => zero_le_one) (a := a) (b := b) (c := c) (e := e) (by simpa using he)

end FurtherProofs.InstantonKnot
