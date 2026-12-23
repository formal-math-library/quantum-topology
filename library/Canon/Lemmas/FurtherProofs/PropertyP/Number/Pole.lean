/-
Measures with the singularity of the fundamental solution on framed four-manifolds.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MeanValueProfile
import Canon.Lemmas.FurtherProofs.PropertyP.Number.KernelFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Number.RealLaplacian

/-!
# Poles

Let `D` be nearly the square of the distance to a point `p` of a framed four-manifold.  The function
`1 / D`, with lower terms and cut off, is a supersolution with a pole at `p`, and it is the density
of a measure which bounds functions at `p` and their covariant derivatives by the Laplacian.

## Main definitions

* `FurtherProofs.PropertyP.IsPole he C r c p D`: `D` is nearly the square of the distance to `p`.
* `FurtherProofs.PropertyP.poleMeasure e C r D`: the measure.

## Main results

* `FurtherProofs.PropertyP.IsPole.enorm_le`: the mean value inequality.
* `FurtherProofs.PropertyP.IsPole.eLpNorm_covForm_sq_le`: the energy of a bounded function.
* `FurtherProofs.PropertyP.exists_isKernelFamily_of_isPole`: poles with common constants give
  measures which behave like the fundamental solution.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.PropertyP

section Profile

variable {C r ε q : ℝ}

/-- The smoothed profile is below the singular one. -/
theorem parametrix_le_zero (hr : 0 < r) (hC : 0 ≤ C) (hq : 0 < q) :
    parametrix C 0 r ε q ≤ parametrix C 0 r 0 q := by
  have h1 : q ≤ q + ε ^ 2 := le_add_of_nonneg_right (sq_nonneg ε)
  have h2 : Real.log q ≤ Real.log (q + ε ^ 2) := Real.log_le_log hq h1
  simp only [parametrix, poleProfile, zero_pow two_ne_zero, add_zero]
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_
    (by positivity))) (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
      (Real.smoothTransition.nonneg _)
  · exact inv_anti₀ hq h1
  · exact inv_anti₀ (Real.sqrt_pos.2 hq) (Real.sqrt_le_sqrt h1)

/-- The smoothed profile tends to the singular one. -/
theorem tendsto_parametrix (hq : 0 < q) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => parametrix C 0 r (s n) q) atTop (𝓝 (parametrix C 0 r 0 q)) := by
  have h1 : Tendsto (fun n => q + s n ^ 2) atTop (𝓝 (q + 0 ^ 2)) := (hs.pow 2).const_add q
  have h2 : 0 < q + (0 : ℝ) ^ 2 := by positivity
  exact ((hasDerivAt_poleProfile h2).continuousAt.tendsto.comp h1).const_mul _

theorem measurable_parametrix : Measurable (parametrix C 0 r ε) := by
  have h1 : Measurable (poleProfile C (2 * C ^ 2 + 0) r) :=
    ((measurable_inv.add (Real.continuous_sqrt.measurable.inv.const_mul _))).add
      ((Real.measurable_log.const_sub _).const_mul _)
  exact (contDiff_radialCutoff.continuous.measurable.comp (measurable_id.div_const _)).mul
    (h1.comp (measurable_id.add_const _))

/-- The bound of the Laplacian of the supersolution. -/
def poleConst : ℝ := exists_parametrix_le.choose

/-- The bound of the mass of the supersolution. -/
def massConst : ℝ := 8 * (exists_parametrix_size_le.choose + 1)

theorem poleConst_pos : 0 < poleConst := exists_parametrix_le.choose_spec.1

theorem massConst_pos : 0 < massConst :=
  mul_pos (by norm_num) (add_pos_of_nonneg_of_pos exists_parametrix_size_le.choose_spec.1 one_pos)

/-- **The differential inequality of the profile**, with its own size on the right side. -/
theorem deriv_parametrix_le {P T : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hCr : C * r ≤ 1 / 8) (hε : 0 < ε)
    (hεr : ε < r / 2) (hq : 0 ≤ q)
    (hPT : q < r ^ 2 → |P - 4 * q| ≤ C * (q * √q) ∧ |T - 8| ≤ C * √q) :
    0 ≤ parametrix C 0 r ε q ∧
      deriv (deriv (parametrix C 0 r ε)) q * P + deriv (parametrix C 0 r ε) q * T ≤
        (if q < r ^ 2 then poleConst / r ^ 4 else 0) -
          (massConst * r ^ 2)⁻¹ * parametrix C 0 r ε q - (if q ≤ ε ^ 2 then (ε ^ 4)⁻¹ else 0) := by
  have h1 := exists_parametrix_le.choose_spec.2 C 0 r ε q P T hC le_rfl hr hCr (by simp) hε.ne'
    (pow_le_pow_left₀ hε.le (by linarith) 2) hq hPT
  rw [zero_mul, add_zero, show exists_parametrix_le.choose = poleConst from rfl] at h1
  have hs : 0 < q + ε ^ 2 := by positivity
  have hw : 0 < √(q + ε ^ 2) := Real.sqrt_pos.2 hs
  have h2 : (if q ≤ ε ^ 2 then (ε ^ 4)⁻¹ else 0) ≤
      if q < r ^ 2 / 4 then 8 * ε ^ 2 / (q + ε ^ 2) ^ 3 else 0 := by
    split_ifs with h3 h4 h4
    · rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
      calc (q + ε ^ 2) ^ 3 ≤ (2 * ε ^ 2) ^ 3 := pow_le_pow_left₀ hs.le (by linarith) 3
        _ = ε ^ 4 * (8 * ε ^ 2) := by ring
    · exact absurd (h3.trans_lt (by nlinarith)) h4
    · positivity
    · exact le_rfl
  rcases lt_or_ge q (r ^ 2) with h | h
  · obtain ⟨h3, h4, -⟩ := exists_parametrix_size_le.choose_spec.2 C 0 r ε q hC le_rfl hr hCr
      (by simp) hε.ne' (pow_le_pow_left₀ hε.le (by linarith) 2) hq h
    refine ⟨h3, h1.trans ?_⟩
    rw [if_pos h, if_pos h]
    have h5 : (massConst * r ^ 2)⁻¹ * parametrix C 0 r ε q ≤
        r⁻¹ / 8 / ((q + ε ^ 2) * √(q + ε ^ 2)) := by
      have h6 := exists_parametrix_size_le.choose_spec.1
      rw [inv_mul_le_iff₀ (mul_pos massConst_pos (pow_pos hr 2)), massConst]
      generalize exists_parametrix_size_le.choose = c at h4 h6 ⊢
      refine (h4.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (by positivity))).trans_eq ?_
      field_simp
    linarith
  · obtain ⟨h3, -, -⟩ := parametrix_eq_zero (C := C) (K := 0) (ε := ε) hr h
    rw [h3]
    refine ⟨le_rfl, h1.trans ?_⟩
    rw [if_neg h.not_gt, if_neg h.not_gt]
    linarith

end Profile

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}

/-- `D` is nearly the square of the distance to `p`, with the constants `C`, `r` and `c`. -/
structure IsPole (he : IsLocalFrameOn I E ∞ e univ) (C r c : ℝ) (p : M) (D : M → ℝ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ D
  nonneg (x : M) : 0 ≤ D x
  eq_zero_iff (x : M) : D x = 0 ↔ x = p
  isCompact : IsCompact {x | D x ≤ r ^ 2}
  gradient_le (x : M) : D x < r ^ 2 →
    |∑ i, frameDeriv e i D x ^ 2 - 4 * D x| ≤ C * (D x * √(D x))
  laplacian_le (x : M) : D x < r ^ 2 → |laplacian he D x - 8| ≤ C * √(D x)
  volume_ge (δ : ℝ) : 0 < δ → δ ≤ r →
    ENNReal.ofReal (c * δ ^ 4) ≤ frameVolume e {x | D x ≤ δ ^ 2}
  volume_le (δ : ℝ) : 0 < δ → δ ≤ r →
    frameVolume e {x | D x < δ ^ 2} ≤ ENNReal.ofReal (C * δ ^ 4)

/-- The measure with the singularity of the fundamental solution at the pole of `D`. -/
def poleMeasure (e : Fin 4 → (x : M) → TangentSpace I x) (C r : ℝ) (D : M → ℝ) : Measure M :=
  (frameVolume e).withDensity fun x => ENNReal.ofReal (parametrix C 0 r 0 (D x))

namespace IsPole

variable {C r c ε : ℝ} {p : M} {D : M → ℝ}

/-- The constants may be worsened. -/
theorem mono (h : IsPole he C r c p D) {C' r' c' : ℝ} (hC : C ≤ C') (hr0 : 0 ≤ r') (hr : r' ≤ r)
    (hc : c' ≤ c) : IsPole he C' r' c' p D where
  contMDiff := h.contMDiff
  nonneg := h.nonneg
  eq_zero_iff := h.eq_zero_iff
  isCompact := h.isCompact.of_isClosed_subset
    (isClosed_le h.contMDiff.continuous continuous_const) fun _ hx =>
      le_trans (α := ℝ) hx (pow_le_pow_left₀ hr0 hr 2)
  gradient_le x hx := (h.gradient_le x (hx.trans_le (pow_le_pow_left₀ hr0 hr 2))).trans
    (mul_le_mul_of_nonneg_right hC (mul_nonneg (h.nonneg x) (Real.sqrt_nonneg _)))
  laplacian_le x hx := (h.laplacian_le x (hx.trans_le (pow_le_pow_left₀ hr0 hr 2))).trans
    (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))
  volume_ge δ hδ hδr := le_trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hc (pow_nonneg hδ.le 4))) (h.volume_ge δ hδ (hδr.trans hr))
  volume_le δ hδ hδr := (h.volume_le δ hδ (hδr.trans hr)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (pow_nonneg hδ.le 4)))

/-- The smoothed supersolution is smooth. -/
theorem contMDiff_parametrix (h : IsPole he C r c p D) {a : ℝ} (hε : 0 < ε) :
    ContMDiff I 𝓘(ℝ) ∞ fun x => parametrix a 0 r ε (D x) := fun x =>
  (contDiffAt_parametrix (by have := h.nonneg x; positivity)).contMDiffAt.comp x (h.contMDiff x)

/-- It has compact support. -/
theorem hasCompactSupport_parametrix [T2Space M] (h : IsPole he C r c p D) {a : ℝ} (hr : 0 < r) :
    HasCompactSupport fun x => parametrix a 0 r ε (D x) :=
  HasCompactSupport.intro h.isCompact fun _ hx => (parametrix_eq_zero hr (not_le.1 hx).le).1

/-- The pole has no volume. -/
theorem frameVolume_singleton (h : IsPole he C r c p D) (hr : 0 < r) : frameVolume e {p} = 0 := by
  have h1 : ∀ δ ∈ Ioc 0 r, frameVolume e {p} ≤ ENNReal.ofReal (C * δ ^ 4) := fun δ hδ =>
    (measure_mono (singleton_subset_iff.2 (by
      rw [mem_ofPred_eq, (h.eq_zero_iff p).2 rfl]
      exact pow_pos hδ.1 2))).trans (h.volume_le δ hδ.1 hδ.2)
  have h2 : Tendsto (fun δ : ℝ => ENNReal.ofReal (C * δ ^ 4)) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Continuous fun δ : ℝ => ENNReal.ofReal (C * δ ^ 4) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (h3.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_antisymm (ge_of_tendsto h2 (eventually_of_mem (Ioc_mem_nhdsGT hr) h1)) zero_le

variable (hC : 0 ≤ C) (hr : 0 < r) (hCr : C * r ≤ 1 / 8)

include hC hr hCr in
/-- **The supersolution**: it is not negative, and its Laplacian is bounded above by a constant less
a multiple of the function itself and less a large multiple of the indicator of a small ball. -/
theorem laplacian_parametrix_le (h : IsPole he C r c p D) (hε : 0 < ε) (hεr : ε < r / 2) (x : M) :
    0 ≤ parametrix C 0 r ε (D x) ∧
      laplacian he (fun x => parametrix C 0 r ε (D x)) x ≤
        (if D x < r ^ 2 then poleConst / r ^ 4 else 0) -
          (massConst * r ^ 2)⁻¹ * parametrix C 0 r ε (D x) -
            (if D x ≤ ε ^ 2 then (ε ^ 4)⁻¹ else 0) := by
  rw [laplacian_comp h.contMDiff fun z => contDiffAt_parametrix (by
    have := h.nonneg z
    positivity)]
  exact deriv_parametrix_le hC hr hCr hε hεr (h.nonneg x) fun hx => ⟨h.gradient_le x hx,
    h.laplacian_le x hx⟩

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

include hC hr hCr in
/-- **The supersolution as a test function.** -/
theorem integral_mul_le (h : IsPole he C r c p D) (hε : 0 < ε) (hεr : ε < r / 2) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hu0 : ∀ x, 0 ≤ u x) :
    (ε ^ 4)⁻¹ * ∫ x in {x | D x ≤ ε ^ 2}, u x ∂frameVolume e +
        (massConst * r ^ 2)⁻¹ * ∫ x, parametrix C 0 r ε (D x) * u x ∂frameVolume e ≤
      poleConst / r ^ 4 * ∫ x in {x | D x < r ^ 2}, u x ∂frameVolume e -
        ∫ x, parametrix C 0 r ε (D x) * laplacian he u x ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  set Φ : M → ℝ := fun x => parametrix C 0 r ε (D x)
  have hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ := h.contMDiff_parametrix hε
  have hΦc : HasCompactSupport Φ := h.hasCompactSupport_parametrix hr
  have hDc := h.contMDiff.continuous
  have m1 : MeasurableSet {x | D x ≤ ε ^ 2} := (isClosed_le hDc continuous_const).measurableSet
  have m2 : MeasurableSet {x | D x < r ^ 2} := (isOpen_lt hDc continuous_const).measurableSet
  have i0 : IntegrableOn u {x | D x ≤ r ^ 2} (frameVolume e) :=
    hu.continuous.continuousOn.integrableOn_compact h.isCompact
  have i1 : Integrable ({x | D x ≤ ε ^ 2}.indicator u) (frameVolume e) :=
    (integrable_indicator_iff m1).2 (i0.mono_set fun x hx => le_trans (α := ℝ) hx
      (pow_le_pow_left₀ hε.le (by linarith) 2))
  have i2 : Integrable ({x | D x < r ^ 2}.indicator u) (frameVolume e) :=
    (integrable_indicator_iff m2).2 (i0.mono_set fun x hx => le_of_lt (α := ℝ) hx)
  have i3 : Integrable (fun x => Φ x * u x) (frameVolume e) :=
    (hΦ.continuous.mul hu.continuous).integrable_of_hasCompactSupport hΦc.mul_right
  have i4 : Integrable (fun x => u x * laplacian he Φ x) (frameVolume e) :=
    (hu.continuous.mul (continuous_laplacian hΦ)).integrable_of_hasCompactSupport
      (hΦc.mono' fun x hx => by_contra fun h => hx (by
        simp [laplacian_eq_zero_of_notMem_tsupport h]))
  have h1 := integral_mono i4 (((i2.const_mul (poleConst / r ^ 4)).sub
    (i3.const_mul (massConst * r ^ 2)⁻¹)).sub (i1.const_mul (ε ^ 4)⁻¹)) fun x => by
      have h2 := mul_le_mul_of_nonneg_left (h.laplacian_parametrix_le hC hr hCr hε hεr x).2 (hu0 x)
      simp only [Pi.sub_apply, indicator_apply, mem_ofPred_eq]
      refine h2.trans_eq ?_
      split_ifs <;> ring
  rw [← integral_mul_laplacian_comm hu hΦ hΦc, integral_sub' ((i2.const_mul _).sub (i3.const_mul _))
    (i1.const_mul _), integral_sub' (i2.const_mul _) (i3.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_indicator m1, integral_indicator m2] at h1
  linarith

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem measurable_density (h : IsPole he C r c p D) {ε : ℝ} :
    Measurable fun x => ENNReal.ofReal (parametrix C 0 r ε (D x)) :=
  (measurable_parametrix.comp h.contMDiff.continuous.measurable).ennreal_ofReal

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
include hr in
theorem ae_pos (h : IsPole he C r c p D) : ∀ᵐ x ∂frameVolume e, 0 < D x := by
  refine measure_mono_null (fun x hx => ?_) (h.frameVolume_singleton hr)
  exact (h.eq_zero_iff x).1 (le_antisymm (not_lt.1 hx) (h.nonneg x))

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
include hC hr in
/-- The supersolution is below the density. -/
theorem lintegral_parametrix_le (h : IsPole he C r c p D) {F : M → ℝ≥0∞} (hF : Measurable F)
    {ε : ℝ} : ∫⁻ x, ENNReal.ofReal (parametrix C 0 r ε (D x)) * F x ∂frameVolume e ≤
      ∫⁻ x, F x ∂poleMeasure e C r D := by
  rw [poleMeasure, lintegral_withDensity_eq_lintegral_mul _ h.measurable_density hF]
  refine lintegral_mono_ae ((h.ae_pos hr).mono fun x hx => ?_)
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (parametrix_le_zero hr hC hx)) _

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
include hr in
/-- Bounds for the supersolutions give bounds for the measure. -/
theorem lintegral_le_of_forall (h : IsPole he C r c p D) {F : M → ℝ≥0∞} (hF : Measurable F)
    {K : ℝ≥0∞} (hK : ∀ ε, 0 < ε → ε < r / 2 →
      ∫⁻ x, ENNReal.ofReal (parametrix C 0 r ε (D x)) * F x ∂frameVolume e ≤ K) :
    ∫⁻ x, F x ∂poleMeasure e C r D ≤ K := by
  rw [poleMeasure, lintegral_withDensity_eq_lintegral_mul _ h.measurable_density hF]
  set s : ℕ → ℝ := fun n => r / (n + 3)
  have hs : ∀ n, 0 < s n ∧ s n < r / 2 := fun n =>
    ⟨by positivity, div_lt_div_of_pos_left hr two_pos (by linarith [n.cast_nonneg (α := ℝ)])⟩
  have hs0 : Tendsto s atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine (lintegral_mono_ae ((h.ae_pos hr).mono fun x hx => ?_)).trans ((lintegral_liminf_le
    (f := fun n x => ENNReal.ofReal (parametrix C 0 r (s n) (D x)) * F x)
      fun n => h.measurable_density.mul hF).trans (liminf_le_of_frequently_le'
        (Frequently.of_forall (f := atTop) fun n => hK _ (hs n).1 (hs n).2)))
  rcases eq_or_ne (ENNReal.ofReal (parametrix C 0 r 0 (D x))) 0 with h0 | h0
  · simp [h0]
  · exact (ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_parametrix hx hs0)) (Or.inl h0)).liminf_eq.ge

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
include hr in
/-- Near the pole a continuous function is nearly its value there. -/
theorem exists_radius (h : IsPole he C r c p D) {u : M → ℝ} (hu : Continuous u) {a : ℝ}
    (ha : a < u p) : ∃ ε, 0 < ε ∧ ε < r / 2 ∧ ∀ x, D x ≤ ε ^ 2 → a ≤ u x := by
  have hS := h.isCompact.inter_right (isClosed_le hu (continuous_const (y := a)))
  obtain ⟨m, hm, hmS⟩ := hS.exists_forall_le' (a := (0 : ℝ)) h.contMDiff.continuous.continuousOn
    fun x hx => (h.nonneg x).lt_of_ne' fun h0 => ha.not_ge (by
      rw [← (h.eq_zero_iff x).1 h0]
      exact hx.2)
  have hε : 0 < min (r / 3) (√m / 2) := by positivity
  refine ⟨min (r / 3) (√m / 2), hε, (min_le_left _ _).trans_lt (by linarith),
    fun x hx => not_lt.1 fun hlt => ?_⟩
  have h1 : min (r / 3) (√m / 2) ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ hε.le ((min_le_left _ _).trans (by linarith)) 2
  have h2 : min (r / 3) (√m / 2) ^ 2 ≤ m / 4 :=
    (pow_le_pow_left₀ hε.le (min_le_right _ _) 2).trans_eq (by
      rw [div_pow, Real.sq_sqrt hm.le]
      ring)
  linarith [hmS x ⟨hx.trans h1, hlt.le⟩]

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem integrable_parametrix_mul (h : IsPole he C r c p D) (hr : 0 < r) (hε : 0 < ε) {g : M → ℝ}
    (hg : Continuous g) :
    Integrable (fun x => parametrix C 0 r ε (D x) * g x) (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  exact ((h.contMDiff_parametrix hε).continuous.mul hg).integrable_of_hasCompactSupport
    (h.hasCompactSupport_parametrix hr).mul_right

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
include hC hr hCr in
/-- Integrals against the supersolution. -/
theorem ofReal_integral_parametrix (h : IsPole he C r c p D) (hε : 0 < ε) (hεr : ε < r / 2)
    {V : Type*} [NormedAddCommGroup V] {g : M → V} (hg : Continuous g) :
    ENNReal.ofReal (∫ x, parametrix C 0 r ε (D x) * ‖g x‖ ∂frameVolume e) =
      ∫⁻ x, ENNReal.ofReal (parametrix C 0 r ε (D x)) * ‖g x‖ₑ ∂frameVolume e := by
  have h0 := fun x => (h.laplacian_parametrix_le hC hr hCr hε hεr x).1
  rw [ofReal_integral_eq_lintegral_ofReal (h.integrable_parametrix_mul hr hε hg.norm)
    (ae_of_all _ fun x => mul_nonneg (h0 x) (norm_nonneg _))]
  exact lintegral_congr fun x => by rw [ENNReal.ofReal_mul (h0 x), ofReal_norm]

include hr in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem real_le (h : IsPole he C r c p D) (hC : 0 ≤ C) :
    (frameVolume e).real {x | D x < r ^ 2} ≤ C * r ^ 4 :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) (h.volume_le r hr le_rfl)

include hC hr hCr in
/-- The mass of the measure. -/
theorem poleMeasure_univ_le (h : IsPole he C r c p D) : poleMeasure e C r D univ ≤
    ENNReal.ofReal (massConst * r ^ 2 * (poleConst * C)) := by
  have h1 := h.lintegral_le_of_forall hr (F := fun _ => 1) measurable_const
    (K := ENNReal.ofReal (massConst * r ^ 2 * (poleConst * C))) fun ε hε hεr => ?_
  · simpa using h1
  have h2 := h.integral_mul_le hC hr hCr hε hεr (u := fun _ => 1) contMDiff_const
    fun _ => zero_le_one
  have h3 : ∀ x, laplacian he (fun _ => (1 : ℝ)) x = 0 := fun x => by
    have h4 : ∀ i, frameDeriv e i (fun _ : M => (1 : ℝ)) = fun _ => 0 := fun i =>
      funext (frameDeriv_fun_const e i 1)
    simp [laplacian, h4, frameDeriv_fun_const]
  have h5 := h.ofReal_integral_parametrix hC hr hCr hε hεr (g := fun _ => (1 : ℝ)) continuous_const
  simp only [norm_one, enorm_one] at h5
  rw [← h5]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [h3, mul_zero, integral_zero, sub_zero, setIntegral_const, smul_eq_mul, mul_one] at h2 ⊢
  have h6 : poleConst / r ^ 4 * (frameVolume e).real {x | D x < r ^ 2} ≤ poleConst * C :=
    (mul_le_mul_of_nonneg_left (h.real_le hr hC)
      (div_nonneg poleConst_pos.le (pow_nonneg hr.le 4))).trans_eq (by field_simp)
  have h7 : 0 ≤ (ε ^ 4)⁻¹ * (frameVolume e).real {x | D x ≤ ε ^ 2} := by positivity
  rw [← inv_mul_le_iff₀ (mul_pos massConst_pos (pow_pos hr 2))]
  linarith

include hC hr hCr in
/-- **The energy of a bounded function** for the measure. -/
theorem eLpNorm_covForm_sq_le (h : IsPole he C r c p D) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0) {f : M → ℍ[ℝ]}
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) {s : ℝ≥0} (hs : ∀ y, ‖f y‖ ≤ s) :
    eLpNorm (covForm e A f) 2 (poleMeasure e C r D) ^ 2 ≤
      s * (ENNReal.ofReal (poleConst * C) * s +
        eLpNorm (covLaplacian he A f) 1 (poleMeasure e C r D)) := by
  have hL : Continuous (covLaplacian he A f) := (contMDiff_covLaplacian he hA hf).continuous
  have hF : Continuous (covForm e A f) := continuous_covForm he (fun i => (hA i).continuous) hf
  have h1 : eLpNorm (covForm e A f) 2 (poleMeasure e C r D) ^ 2 =
      ∫⁻ x, ‖covForm e A f x‖ₑ ^ 2 ∂poleMeasure e C r D := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [h1]
  refine h.lintegral_le_of_forall hr (hF.enorm.measurable.pow_const 2) fun ε hε hεr => ?_
  have h0 := fun x => (h.laplacian_parametrix_le hC hr hCr hε hεr x).1
  have h2 := h.integral_mul_le hC hr hCr hε hεr (u := fun x => ‖f x‖ ^ 2)
    ((contDiff_norm_sq ℝ).comp_contMDiff hf) fun x => sq_nonneg _
  have h3 := h.ofReal_integral_parametrix hC hr hCr hε hεr hL
  have h4 := h.ofReal_integral_parametrix hC hr hCr hε hεr
    (g := fun x => ‖covForm e A f x‖ ^ 2) (hF.norm.pow 2)
  simp only [enorm_pow, enorm_norm, norm_pow, norm_norm] at h4
  rw [← h4, eLpNorm_one_eq_lintegral_enorm]
  have i1 := h.integrable_parametrix_mul (C := C) hr hε (g := fun x => ‖covForm e A f x‖ ^ 2)
    (hF.norm.pow 2)
  have i2 := h.integrable_parametrix_mul (C := C) hr hε hL.norm
  set J := ∫ x, parametrix C 0 r ε (D x) * ‖covLaplacian he A f x‖ ∂frameVolume e
  have h5 : 2 * ∫ x, parametrix C 0 r ε (D x) * ‖covForm e A f x‖ ^ 2 ∂frameVolume e - 2 * s * J ≤
      ∫ x, parametrix C 0 r ε (D x) * laplacian he (fun y => ‖f y‖ ^ 2) x
        ∂frameVolume e := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (i1.const_mul _)
      (i2.const_mul _)]
    refine integral_mono ((i1.const_mul _).sub (i2.const_mul _)) (h.integrable_parametrix_mul hr hε
      (continuous_laplacian ((contDiff_norm_sq ℝ).comp_contMDiff hf))) fun x => ?_
    have h6 : ‖covForm e A f x‖ ^ 2 = ∑ i, ‖covDeriv e A f i x‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
    have h7 : -(s * ‖covLaplacian he A f x‖) ≤ ⟪f x, covLaplacian he A f x⟫ :=
      (neg_le_neg (mul_le_mul_of_nonneg_right (hs x) (norm_nonneg _))).trans
        ((neg_le_neg (abs_real_inner_le_norm _ _)).trans (neg_abs_le _))
    simp only [laplacian_norm_sq hA hA0 hf, h6]
    nlinarith [mul_le_mul_of_nonneg_left h7 (h0 x)]
  have h6 : ∫ x in {x | D x < r ^ 2}, ‖f x‖ ^ 2 ∂frameVolume e ≤ s ^ 2 * (C * r ^ 4) := by
    refine (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const (C := (s : ℝ) ^ 2)
      (f := fun x => ‖f x‖ ^ 2) ((h.volume_le r hr le_rfl).trans_lt ENNReal.ofReal_lt_top)
        fun x _ => ?_).trans (mul_le_mul_of_nonneg_left (h.real_le hr hC) (sq_nonneg _)))
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hs x) 2
  have h7 : poleConst / r ^ 4 * ∫ x in {x | D x < r ^ 2}, ‖f x‖ ^ 2 ∂frameVolume e ≤
      poleConst * C * s ^ 2 :=
    (mul_le_mul_of_nonneg_left h6 (div_nonneg poleConst_pos.le (by positivity))).trans_eq
      (by field_simp)
  have h8 : 0 ≤ (ε ^ 4)⁻¹ * ∫ x in {x | D x ≤ ε ^ 2}, ‖f x‖ ^ 2 ∂frameVolume e :=
    mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)
  have h9 : 0 ≤ (massConst * r ^ 2)⁻¹ *
      ∫ x, parametrix C 0 r ε (D x) * ‖f x‖ ^ 2 ∂frameVolume e :=
    mul_nonneg (inv_nonneg.2 (mul_pos massConst_pos (pow_pos hr 2)).le)
      (integral_nonneg fun x => mul_nonneg (h0 x) (sq_nonneg _))
  have h10 : ∫ x, parametrix C 0 r ε (D x) * ‖covForm e A f x‖ ^ 2 ∂frameVolume e ≤
      s * (poleConst * C * s + J) := by
    have h11 : 0 ≤ poleConst * C * s ^ 2 := by
      have := poleConst_pos
      positivity
    linarith
  refine (ENNReal.ofReal_le_ofReal h10).trans ?_
  rw [ENNReal.ofReal_mul s.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  refine mul_le_mul_right (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)) _
  · rw [ENNReal.ofReal_mul (mul_nonneg poleConst_pos.le hC), ENNReal.ofReal_coe_nnreal]
  · exact h3.trans_le (h.lintegral_parametrix_le hC hr hL.enorm.measurable)

include hC hr hCr in
/-- The mean value inequality for real integrals. -/
private theorem mul_norm_le (h : IsPole he C r c p D) (hc : 0 < c) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0) {f : M → ℍ[ℝ]}
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) {Y : ℝ} (hY0 : 0 ≤ Y) (hY : ∀ ε, 0 < ε → ε < r / 2 →
      ∫ x, parametrix C 0 r ε (D x) * ‖covLaplacian he A f x‖ ∂frameVolume e ≤ Y) {t : ℝ}
    (ht : 0 < t) : c * ‖f p‖ ≤
      poleConst / r ^ 4 * (∫ x in {x | D x < r ^ 2}, ‖f x‖ ∂frameVolume e) + Y +
        (c + poleConst * C) * t := by
  have := isLocallyFiniteMeasure_frameVolume he
  have h0 := poleConst_pos
  have hX : 0 ≤ ∫ x in {x | D x < r ^ 2}, ‖f x‖ ∂frameVolume e :=
    integral_nonneg fun x => norm_nonneg _
  rcases le_or_gt ‖f p‖ t with hle | hlt
  · have h1 := mul_le_mul_of_nonneg_left hle hc.le
    have h2 := mul_nonneg (div_nonneg h0.le (pow_nonneg hr.le 4)) hX
    have h3 : 0 ≤ poleConst * C * t := by positivity
    linarith
  set u : M → ℝ := fun x => √(‖f x‖ ^ 2 + t ^ 2)
  have hu : ContMDiff I 𝓘(ℝ) ∞ u := contMDiff_sqrt_norm_sq hf ht
  have hu0 : ∀ x, ‖f x‖ ≤ u x := fun x => Real.le_sqrt_of_sq_le (by linarith [sq_nonneg t])
  have hu1 : ∀ x, u x ≤ ‖f x‖ + t := fun x => Real.sqrt_le_iff.2
    ⟨by positivity, by nlinarith [norm_nonneg (f x)]⟩
  obtain ⟨ε, hε, hεr, hεu⟩ := h.exists_radius hr hu.continuous (a := ‖f p‖ - t)
    (by linarith [hu0 p])
  have h1 := h.integral_mul_le hC hr hCr hε hεr hu fun x => Real.sqrt_nonneg _
  have hΦ := fun x => (h.laplacian_parametrix_le hC hr hCr hε hεr x).1
  have h2 : -Y ≤ ∫ x, parametrix C 0 r ε (D x) * laplacian he u x ∂frameVolume e := by
    refine (neg_le_neg (hY ε hε hεr)).trans ?_
    rw [← integral_neg]
    refine integral_mono
      (h.integrable_parametrix_mul hr hε (contMDiff_covLaplacian he hA hf).continuous.norm).neg
      (h.integrable_parametrix_mul hr hε (continuous_laplacian hu)) fun x => ?_
    have h3 := mul_le_mul_of_nonneg_left (neg_norm_le_laplacian (he := he) hA hA0 hf ht x) (hΦ x)
    rwa [mul_neg] at h3
  have hDc := h.contMDiff.continuous
  have hB : ∀ δ, δ ≤ r → 0 < δ → frameVolume e {x | D x ≤ δ ^ 2} ≠ ⊤ := fun δ hδ hδ0 =>
    ((measure_mono fun x hx => le_trans (α := ℝ) hx (pow_le_pow_left₀ hδ0.le hδ 2)).trans_lt
      h.isCompact.measure_lt_top).ne
  have h3 : c * (‖f p‖ - t) ≤ (ε ^ 4)⁻¹ * ∫ x in {x | D x ≤ ε ^ 2}, u x ∂frameVolume e := by
    have hS : IsClosed {x | D x ≤ ε ^ 2} := isClosed_le hDc continuous_const
    have h4 := setIntegral_ge_of_const_le_real hS.measurableSet (hB ε (by linarith) hε)
      (fun x hx => hεu x hx) (hu.continuous.continuousOn.integrableOn_compact
        (h.isCompact.of_isClosed_subset hS fun x hx => le_trans (α := ℝ) hx
          (pow_le_pow_left₀ hε.le (by linarith) 2)))
    have h5 : c * ε ^ 4 ≤ (frameVolume e).real {x | D x ≤ ε ^ 2} :=
      (ENNReal.ofReal_le_iff_le_toReal (hB ε (by linarith) hε)).1 (h.volume_ge ε hε (by linarith))
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h4
    nlinarith [mul_le_mul_of_nonneg_left h5 (sub_pos.2 hlt).le]
  have h6 : ∫ x in {x | D x < r ^ 2}, u x ∂frameVolume e ≤
      (∫ x in {x | D x < r ^ 2}, ‖f x‖ ∂frameVolume e) + C * r ^ 4 * t := by
    have hi : ∀ {g : M → ℝ}, Continuous g → IntegrableOn g {x | D x < r ^ 2} (frameVolume e) :=
      fun hg => (hg.continuousOn.integrableOn_compact h.isCompact).mono_set fun x hx =>
        le_of_lt (α := ℝ) hx
    refine (setIntegral_mono (hi hu.continuous) (hi (hf.continuous.norm.add continuous_const))
      hu1).trans ?_
    rw [integral_add' (f := fun x => ‖f x‖) (g := fun _ => t) (hi hf.continuous.norm)
      (hi continuous_const), setIntegral_const, smul_eq_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (h.real_le hr hC) ht.le) _
  have h7 := mul_le_mul_of_nonneg_left h6 (div_nonneg h0.le (pow_nonneg hr.le 4))
  have h8 : 0 ≤ (massConst * r ^ 2)⁻¹ * ∫ x, parametrix C 0 r ε (D x) * u x ∂frameVolume e :=
    mul_nonneg (inv_nonneg.2 (mul_pos massConst_pos (pow_pos hr 2)).le)
      (integral_nonneg fun x => mul_nonneg (hΦ x) (Real.sqrt_nonneg _))
  have h9 : poleConst / r ^ 4 * ((∫ x in {x | D x < r ^ 2}, ‖f x‖ ∂frameVolume e) +
      C * r ^ 4 * t) = poleConst / r ^ 4 * (∫ x in {x | D x < r ^ 2}, ‖f x‖ ∂frameVolume e) +
        poleConst * C * t := by
    field_simp
  linarith

include hC hr hCr in
/-- **The mean value inequality** at the pole. -/
theorem enorm_le (h : IsPole he C r c p D) (hc : 0 < c) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0) {f : M → ℍ[ℝ]}
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) : ENNReal.ofReal c * ‖f p‖ₑ ≤
      ENNReal.ofReal (poleConst / r ^ 4) * (ENNReal.ofReal (C * r ^ 4) ^ (1 / 2 : ℝ) *
        eLpNorm f 2 (frameVolume e)) + eLpNorm (covLaplacian he A f) 1 (poleMeasure e C r D) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have h0 := poleConst_pos
  have hL : Continuous (covLaplacian he A f) := (contMDiff_covLaplacian he hA hf).continuous
  rcases eq_or_ne (eLpNorm (covLaplacian he A f) 1 (poleMeasure e C r D)) ⊤ with htop | htop
  · rw [htop, add_top]
    exact le_top
  set X := ∫ x in {x | D x < r ^ 2}, ‖f x‖ ∂frameVolume e
  have h1 : c * ‖f p‖ ≤ poleConst / r ^ 4 * X +
      (eLpNorm (covLaplacian he A f) 1 (poleMeasure e C r D)).toReal := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hk : 0 < c + poleConst * C := by positivity
    refine (h.mul_norm_le hC hr hCr hc hA hA0 hf ENNReal.toReal_nonneg (fun ε hε hεr => ?_)
      (div_pos hη hk)).trans_eq (by rw [mul_div_cancel₀ _ hk.ne'])
    rw [← ENNReal.ofReal_le_iff_le_toReal htop, h.ofReal_integral_parametrix hC hr hCr hε hεr hL,
      eLpNorm_one_eq_lintegral_enorm]
    exact h.lintegral_parametrix_le hC hr hL.enorm.measurable
  have h2 : ENNReal.ofReal X ≤ ENNReal.ofReal (C * r ^ 4) ^ (1 / 2 : ℝ) *
      eLpNorm f 2 (frameVolume e) := by
    have h3 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
      (μ := (frameVolume e).restrict {x | D x < r ^ 2}) one_le_two
      hf.continuous.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_enorm, Measure.restrict_apply_univ, mul_comm] at h3
    have h4 : IntegrableOn f {x | D x < r ^ 2} (frameVolume e) :=
      (hf.continuous.continuousOn.integrableOn_compact h.isCompact).mono_set fun x hx =>
        le_of_lt (α := ℝ) hx
    rw [ofReal_integral_norm_eq_lintegral_enorm h4]
    refine h3.trans (mul_le_mul' ?_ (eLpNorm_restrict_le _ _ _ _))
    norm_num
    exact ENNReal.rpow_le_rpow (h.volume_le r hr le_rfl) (by norm_num)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hc.le]
  refine (ENNReal.ofReal_le_ofReal h1).trans (ENNReal.ofReal_add_le.trans (add_le_add ?_
    (ENNReal.ofReal_toReal htop).le))
  rw [ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right h2 _

end IsPole

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **Kernels from poles** with common constants. -/
theorem exists_isKernelFamily_of_isPole {C r c : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hc : 0 < c)
    (h : ∀ p, ∃ D, IsPole he C r c p D) :
    ∃ (κ : M → Measure M) (K : ℝ≥0), IsKernelFamily he κ K := by
  choose D hD using h
  set ρ := min r (1 / (8 * (C + 1)))
  have hρ : 0 < ρ := by positivity
  have hCρ : C * ρ ≤ 1 / 8 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right r (1 / (8 * (C + 1)))) hC
    refine h1.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hP := fun p => (hD p).mono le_rfl hρ.le (min_le_left _ _) le_rfl
  have ha : ENNReal.ofReal (poleConst / ρ ^ 4) * ENNReal.ofReal (C * ρ ^ 4) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      ENNReal.ofReal_ne_top)
  lift ENNReal.ofReal (poleConst / ρ ^ 4) * ENNReal.ofReal (C * ρ ^ 4) ^ (1 / 2 : ℝ) to ℝ≥0
    using ha with a ha'
  set b := (massConst * ρ ^ 2 * (poleConst * C)).toNNReal
  set d := (poleConst * C).toNNReal
  lift c to ℝ≥0 using hc.le
  refine ⟨fun p => poleMeasure e C ρ (D p), b + (d + 1) + c⁻¹ * (a + 1), fun p => ?_,
    fun A f p hA hA0 hf => ?_, fun A f s p hA hA0 hf hs => ?_⟩
  · refine ((hP p).poleMeasure_univ_le hC hρ hCρ).trans (ENNReal.coe_le_coe.2 ?_)
    exact le_add_right le_self_add
  · have h1 := (hP p).enorm_le hC hρ hCρ hc hA hA0 hf
    rw [← mul_assoc, ← ha', ENNReal.ofReal_coe_nnreal] at h1
    have hc0 : c ≠ 0 := (NNReal.coe_pos.1 hc).ne'
    calc ‖f p‖ₑ = (c⁻¹ : ℝ≥0) * (c * ‖f p‖ₑ) := by
          rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hc0, ENNReal.coe_one, one_mul]
      _ ≤ (c⁻¹ : ℝ≥0) * ((a + 1 : ℝ≥0) * (eLpNorm f 2 (frameVolume e) +
            ⨆ p, eLpNorm (covLaplacian he A f) 1 (poleMeasure e C ρ (D p)))) := by
          refine mul_le_mul_right (h1.trans ?_) _
          rw [mul_add]
          refine add_le_add (mul_le_mul_left (ENNReal.coe_le_coe.2 le_self_add) _) ?_
          exact (le_iSup (fun p => eLpNorm (covLaplacian he A f) 1 (poleMeasure e C ρ (D p)))
            p).trans (le_mul_of_one_le_left' (ENNReal.coe_le_coe.2 le_add_self))
      _ ≤ _ := by
          rw [← mul_assoc, ← ENNReal.coe_mul]
          exact mul_le_mul_left (ENNReal.coe_le_coe.2 le_add_self) _
  · refine ((hP p).eLpNorm_covForm_sq_le hC hρ hCρ hA hA0 hf hs).trans ?_
    refine (mul_le_mul_right (c := (b + (d + 1) + c⁻¹ * (a + 1) : ℝ≥0) * (s +
      eLpNorm (covLaplacian he A f) 1 (poleMeasure e C ρ (D p)))) ?_ _).trans_eq (by ring)
    have hd : d + 1 ≤ b + (d + 1) + c⁻¹ * (a + 1) := le_add_right le_add_self
    rw [mul_add]
    refine add_le_add (mul_le_mul_left (ENNReal.coe_le_coe.2 (le_self_add.trans hd)) _) ?_
    exact le_mul_of_one_le_left' (ENNReal.coe_le_coe.2 (le_add_self.trans hd))

end FurtherProofs.PropertyP
