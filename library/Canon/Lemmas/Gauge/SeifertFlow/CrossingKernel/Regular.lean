/-
Invariant sections of lines across the cores of Seifert blocks.
-/
import Canon.Lemmas.Gauge.SeifertFlow.LineKernel

/-!
# Sections and forms across the cores

The solid torus `(t, w)` lies at the `i`-th cusp over the coordinate `conj w ^ β e^(-i b t)`, and a
section `S` of the line with the integer `n` is there `(conj w / |w|) ^ n` times `S` at this point.
The sections of the line kernels are smooth across the core, and so are the forms `q dz` of those
with the exponents of the cone metric. Conversely a section that stays continuous at the core is
bounded at the cusp, and so are the two parts of a continuous form in the cone metric. The
antiholomorphic sections are the conjugates of the holomorphic ones of the opposite line.

* `Gauge.SeifertFlow.coreCoordinate`, `Gauge.SeifertFlow.coreFrame`: the passage to the torus.
* `Gauge.SeifertFlow.exists_contDiffAt_section`: smooth sections.
* `Gauge.SeifertFlow.exists_contDiffAt_form`: smooth forms.
* `Gauge.SeifertFlow.isBigO_section`, `Gauge.SeifertFlow.isBigO_form`: the bounds.
-/

open Filter Topology Asymptotics Manifold3.SeifertBlocks
open scoped ComplexConjugate ContDiff

noncomputable section

namespace Gauge.SeifertFlow

/-- The cusp coordinate of the point `(t, w)` of a solid torus. -/
def coreCoordinate (β b : ℤ) (p : ℝ × ℂ) : ℂ :=
  conj p.2 ^ β * Complex.exp (-((b : ℝ) * p.1 : ℝ) * Complex.I)

/-- The phase of the line with the integer `n` on a solid torus. -/
def coreFrame (n : ℤ) (w : ℂ) : ℂ :=
  (conj w / (‖w‖ : ℂ)) ^ n

/-- The coordinate in the polar parameters of the torus. -/
theorem coreCoordinate_exp (β b : ℤ) (t u θ : ℝ) :
    coreCoordinate β b (t, Complex.exp ((u : ℂ) + θ * Complex.I)) =
      Complex.exp ((((β : ℝ) * u : ℝ) : ℂ) -
        (((β : ℝ) * θ + (b : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
  rw [coreCoordinate, ← Complex.exp_conj, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The phase in the polar parameters of the torus. -/
theorem coreFrame_exp (n : ℤ) (u θ : ℝ) :
    coreFrame n (Complex.exp ((u : ℂ) + θ * Complex.I)) =
      Complex.exp (-((n : ℝ) * θ : ℝ) * Complex.I) := by
  rw [coreFrame, ← Complex.exp_conj, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub,
    ← Complex.exp_int_mul]
  congr 1
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
  push_cast
  ring

/-- The conjugate phase is that of the opposite line. -/
theorem conj_coreFrame (n : ℤ) (w : ℂ) : conj (coreFrame n w) = coreFrame (-n) w := by
  rcases eq_or_ne w 0 with rfl | hw
  · rcases eq_or_ne n 0 with rfl | hn
    · simp [coreFrame]
    · simp [coreFrame, zero_zpow _ hn, zero_zpow _ (neg_ne_zero.mpr hn)]
  · have hn : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
    rw [coreFrame, coreFrame, map_zpow₀, zpow_neg, ← inv_zpow, map_div₀, Complex.conj_conj,
      Complex.conj_ofReal, inv_div]
    congr 1
    rw [div_eq_div_iff hn (by simpa using hw), Complex.mul_conj', ← sq]

/-- The coordinate has the radius to the power `β`. -/
theorem norm_coreCoordinate (β b : ℤ) (p : ℝ × ℂ) :
    ‖coreCoordinate β b p‖ = ‖p.2‖ ^ β := by
  simp [coreCoordinate, Complex.norm_exp, norm_zpow]

/-- The coordinate tends to the cusp at the core. -/
theorem tendsto_coreCoordinate {β : ℤ} (hβ : 0 < β) (b : ℤ) (t : ℝ) :
    Tendsto (coreCoordinate β b) (𝓝[{p | p.2 ≠ 0}] (t, 0)) (𝓝[≠] 0) := by
  obtain ⟨B, rfl⟩ := Int.eq_ofNat_of_zero_le hβ.le
  refine tendsto_nhdsWithin_iff.mpr ⟨(Continuous.tendsto' ?_ _ _ ?_).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun p hp => mul_ne_zero ?_ (Complex.exp_ne_zero _)⟩
  · unfold coreCoordinate
    simp only [zpow_natCast]
    fun_prop
  · simp [coreCoordinate, (show B ≠ 0 by simpa using hβ.ne')]
  · exact zpow_ne_zero _ (by simpa using hp)

/-- Every small cusp coordinate comes from the slice `t = 0` of the torus. -/
theorem exists_coreCoordinate_eq {β : ℤ} (hβ : 0 < β) (b : ℤ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < r ∧ coreCoordinate β b (0, w) = ξ := by
  obtain ⟨B, rfl⟩ := Int.eq_ofNat_of_zero_le hβ.le
  have hB : B ≠ 0 := by simpa using hβ.ne'
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (pow_pos hr B)),
    self_mem_nhdsWithin] with ξ hξ hξ0
  obtain ⟨v, hv⟩ : ∃ v : ℂ, v ^ B = ξ := ⟨ξ ^ (B : ℂ)⁻¹, Complex.cpow_nat_inv_pow ξ hB⟩
  refine ⟨conj v, fun h => hξ0 ?_, ?_, by simp [coreCoordinate, hv]⟩
  · rw [Set.mem_singleton_iff, ← hv, show v = 0 by simpa using h, zero_pow hB]
  · rw [Complex.norm_conj]
    refine lt_of_pow_lt_pow_left₀ B hr.le ?_
    rw [← norm_pow, hv]
    exact mem_ball_zero_iff.mp hξ

/-- The derivative of the coordinate off the core. -/
theorem hasFDerivAt_coreCoordinate (β b : ℤ) {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    HasFDerivAt (coreCoordinate β b)
      (coreCoordinate β b p • (((β : ℂ) * (conj p.2)⁻¹) •
          Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ ℂ) +
        (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (-(b : ℂ) * Complex.I))) p := by
  have hw : conj p.2 ≠ 0 := by simpa using hp
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => conj q.2 ^ β) _ p :=
    (hasDerivAt_zpow β (conj p.2) (Or.inl hw)).comp_hasFDerivAt (f := fun q : ℝ × ℂ => conj q.2) p
      (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
  have h2 := ((((Complex.ofRealCLM.hasFDerivAt.comp p
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (b : ℝ))).neg).mul_const Complex.I).cexp)
  refine (h1.mul h2).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [coreCoordinate, zpow_sub_one₀ hw, Complex.real_smul]
  ring

/-- The factor of `d ξ` in `dz` at a cusp, times `ξ`. -/
private theorem fderiv_cusp_comp_coreCoordinate (β b : ℤ) (i : Fin 3) {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    fderiv ℝ (fun q => cusp i (coreCoordinate β b q)) p =
      ((cusp i (coreCoordinate β b p) - puncture i) * cuspSign i) •
        (((β : ℂ) * (conj p.2)⁻¹) •
          Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ ℂ) +
        (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (-(b : ℂ) * Complex.I)) := by
  have h0 : coreCoordinate β b p ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ (by simpa using hp)) (Complex.exp_ne_zero _)
  have h : HasFDerivAt (fun q => cusp i (coreCoordinate β b q)) _ p :=
    (hasDerivAt_cusp h0 i).comp_hasFDerivAt p (hasFDerivAt_coreCoordinate β b hp)
  rw [h.fderiv, smul_smul, div_mul_cancel₀ _ h0]

variable {n β : Fin 3 → ℤ} {S : ℂ → ℂ}

/-- Near a cusp a section of a line kernel is a holomorphic function with a bounded pole times the
power of the radius. -/
private theorem exists_poleSpace_eq (hβ : ∀ i, 0 < β i) (m : Fin 3 → ℤ)
    (hS : S ∈ lineKernel n β fun i => (m i : ℝ) / β i) (i : Fin 3) :
    ∃ (C : ℝ) (F : ℂ → ℂ),
      (∀ᶠ ξ in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ F ξ) ∧
      (F =O[𝓝[≠] 0] fun ξ => ξ ^ (-((n i + m i) / β i))) ∧
      ∀ᶠ ξ in 𝓝[≠] (0 : ℂ),
        S (cusp i ξ) = ((C * ‖ξ‖ ^ ((n i : ℝ) / β i) : ℝ) : ℂ) * F ξ := by
  rw [← map_poleSpace_weightMul hβ n m] at hS
  obtain ⟨F, hF, rfl⟩ := hS
  obtain ⟨hd, -, -, hO⟩ := (mem_poleSpace_iff_cusp (k := fun i => (n i + m i) / β i)).mp hF
  have hfun : (fun ξ : ℂ => F (![4 / ξ, ξ / 4, 1 + ξ / 4] i)) = fun ξ => F (cusp i ξ) := by
    fin_cases i <;> rfl
  have hmem : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), cusp i ξ ∈ puncturedPlane ∧ ξ ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with ξ hξ hξ1
    exact ⟨mem_puncturedPlane.mpr (cusp_ne hξ (mem_ball_zero_iff.mp hξ1) i), hξ⟩
  refine ⟨Real.exp ((n i : ℝ) / β i * (cuspPotential (1 / 2) - Real.log (1 / 2))),
    fun ξ => F (cusp i ξ), ?_, hfun ▸ hO i, ?_⟩
  · filter_upwards [hmem] with ξ hξ
    exact (hd.differentiableAt (isOpen_puncturedPlane.mem_nhds hξ.1)).comp ξ
      (hasDerivAt_cusp hξ.2 i).differentiableAt
  · filter_upwards [hmem, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ)
      (one_half_pos (α := ℝ)))] with ξ hξ hξ1
    obtain ⟨g0, g1⟩ := mem_puncturedPlane.mp hξ.1
    have hr := cuspRadius_cusp (ξ := ξ) i
    have hle : cuspRadius i (cusp i ξ) ≤ 1 / 2 := hr ▸ mem_closedBall_zero_iff.mp hξ1
    change (Real.exp (lineWeight n β (cusp i ξ)) : ℂ) * F _ = _
    rw [lineWeight_eq n β g0 g1 hle, hr, Real.rpow_def_of_pos (norm_pos_iff.mpr hξ.2),
      ← Real.exp_add]
    congr 3
    ring

/-- The radius of the cusp to the power `n / β` times the phase is `conj w ^ n`. -/
private theorem coreFrame_mul_rpow (k : ℤ) {β : ℤ} (hβ : 0 < β) (b : ℤ) {p : ℝ × ℂ}
    (hp : p.2 ≠ 0) :
    coreFrame k p.2 * ((‖coreCoordinate β b p‖ ^ ((k : ℝ) / β) : ℝ) : ℂ) = conj p.2 ^ k := by
  have hβR : (β : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hβ.ne'
  have h : ‖coreCoordinate β b p‖ ^ ((k : ℝ) / β) = ‖p.2‖ ^ k := by
    rw [norm_coreCoordinate, ← Real.rpow_intCast, ← Real.rpow_intCast _ k,
      ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hβR]
  rw [h, coreFrame, Complex.ofReal_zpow, ← mul_zpow, div_mul_cancel₀ _ (by simpa using hp)]

/-- **Sections across the core.** A section of a line kernel is smooth across the core. -/
theorem exists_contDiffAt_section (hβ : ∀ i, 0 < β i) (hS : S ∈ lineKernel n β fun _ => 0)
    (i : Fin 3) (b : ℤ) (t : ℝ) :
    ∃ T : ℝ × ℂ → ℂ, ContDiffAt ℝ ∞ T (t, 0) ∧ ∀ᶠ p in 𝓝 (t, 0), p.2 ≠ 0 →
      T p = coreFrame (n i) p.2 * S (cusp i (coreCoordinate (β i) b p)) := by
  obtain ⟨C, F, hd, hO, hSF⟩ := exists_poleSpace_eq hβ 0 (by simpa using hS) i
  obtain ⟨T, hT, hTF⟩ := exists_contDiffAt_conj_zpow_mul (b : ℝ) t (hβ i) hd (by simpa using hO)
  refine ⟨fun p => (C : ℂ) * T p, contDiffAt_const.mul hT, ?_⟩
  have h := (tendsto_coreCoordinate (hβ i) b t).eventually hSF
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [hTF, h] with p hp hp' hp0
  rw [hp' hp0, hp hp0, ← coreFrame_mul_rpow (n i) (hβ i) b hp0]
  simp only [coreCoordinate]
  push_cast
  ring

/-- **Forms across the core.** The form `q dz` of a section `q` of the line kernel with the
exponents of the cone metric is smooth across the core. -/
theorem exists_contDiffAt_form (hβ : ∀ i, 0 < β i)
    (hS : S ∈ lineKernel n β fun i => (coneExponent β i : ℝ) / β i) (i : Fin 3) (b : ℤ) (t : ℝ) :
    ∃ T : ℝ × ℂ → (ℝ × ℂ →L[ℝ] ℂ), ContDiffAt ℝ ∞ T (t, 0) ∧ ∀ᶠ p in 𝓝 (t, 0), p.2 ≠ 0 →
      T p = (coreFrame (n i) p.2 * S (cusp i (coreCoordinate (β i) b p))) •
        fderiv ℝ (fun q => cusp i (coreCoordinate (β i) b q)) p := by
  obtain ⟨C, F, hd, hO, hSF⟩ := exists_poleSpace_eq hβ (coneExponent β) hS i
  let G : ℂ → ℂ := fun ξ => F ξ * ((cusp i ξ - puncture i) * cuspSign i)
  have hdG : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ G ξ := by
    filter_upwards [hd, self_mem_nhdsWithin] with ξ hξ h0
    exact hξ.mul (((hasDerivAt_cusp h0 i).differentiableAt.sub_const _).mul_const _)
  have hOG : G =O[𝓝[≠] 0] fun ξ => ξ ^ (-((n i - 1) / β i)) := by
    set k := (n i + coneExponent β i) / β i with hk
    have hc : ∃ (c : ℂ) (e : ℤ), (n i - 1) / β i = k + e ∧ ∀ ξ : ℂ, ξ ≠ 0 →
        (cusp i ξ - puncture i) * cuspSign i = c * ξ ^ (-e) := by
      fin_cases i <;> simp only [coneExponent] at hk <;> simp only [hk] <;>
        simp [cusp, puncture, cuspSign]
      · refine ⟨-4, 1, ?_, fun ξ _ => by simp [div_eq_mul_inv]⟩
        rw [show n 0 - 1 = n 0 + (-β 0 - 1) + 1 * β 0 by ring,
          Int.add_mul_ediv_right _ _ (hβ 0).ne']
      · refine ⟨1 / 4, -1, ?_, fun ξ _ => by simp [div_eq_mul_inv, mul_comm]⟩
        rw [show n 1 - 1 = n 1 + (β 1 - 1) + (-1) * β 1 by ring,
          Int.add_mul_ediv_right _ _ (hβ 1).ne']
      · refine ⟨1 / 4, -1, ?_, fun ξ _ => by simp [div_eq_mul_inv, mul_comm]⟩
        rw [show n 2 - 1 = n 2 + (β 2 - 1) + (-1) * β 2 by ring,
          Int.add_mul_ediv_right _ _ (hβ 2).ne']
    obtain ⟨c, e, he, hc⟩ := hc
    have h1 : (fun ξ => (cusp i ξ - puncture i) * cuspSign i) =O[𝓝[≠] 0]
        fun ξ => ξ ^ (-e) :=
      (IsBigO.const_mul_left (isBigO_refl _ _) c).congr'
        (eventually_nhdsWithin_of_forall fun ξ hξ => (hc ξ hξ).symm) EventuallyEq.rfl
    refine (hO.mul h1).congr' EventuallyEq.rfl (eventually_nhdsWithin_of_forall fun ξ hξ => ?_)
    dsimp only
    rw [he, neg_add, zpow_add₀ hξ]
  obtain ⟨T, hT, hTG⟩ := exists_contDiffAt_conj_zpow_mul (b : ℝ) t (hβ i) hdG hOG
  refine ⟨fun p => ((C : ℂ) * T p) • (((β i : ℂ) •
      Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) +
        conj p.2 • (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (-(b : ℂ) * Complex.I)), ?_, ?_⟩
  · exact (contDiffAt_const.mul hT).smul (contDiffAt_const.add
      ((Complex.conjCLE.contDiff.comp contDiff_snd).contDiffAt.smul contDiffAt_const))
  · have h := (tendsto_coreCoordinate (hβ i) b t).eventually hSF
    rw [eventually_nhdsWithin_iff] at h
    filter_upwards [hTG, h] with p hp hp' hp0
    have hw : conj p.2 ≠ 0 := by simpa using hp0
    have hf := coreFrame_mul_rpow (n i) (hβ i) b hp0
    rw [hp' hp0, hp hp0, fderiv_cusp_comp_coreCoordinate _ _ _ hp0]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [G, coreCoordinate, zpow_sub_one₀ hw, smul_apply, add_apply, smul_eq_mul,
      Complex.ofReal_mul] at hf ⊢
    rw [← hf]
    field_simp

/-- **The bound of a continuous section.** A section that is continuous at the core is bounded at
the cusp. -/
theorem isBigO_section {β b n : ℤ} (hβ : 0 < β) {i : Fin 3} {T : ℝ × ℂ → ℂ}
    (hT : ContinuousAt T (0, 0)) (h : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℂ)), p.2 ≠ 0 →
      T p = coreFrame n p.2 * S (cusp i (coreCoordinate β b p))) :
    (fun ξ => ((‖ξ‖ ^ (0 : ℝ) : ℝ) : ℂ) * S (cusp i ξ)) =O[𝓝[≠] 0] fun _ => (1 : ℂ) := by
  have hb : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℂ)), ‖T p‖ < ‖T (0, 0)‖ + 1 :=
    hT.norm.eventually_lt continuousAt_const (by linarith)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (h.and hb)
  refine IsBigO.of_bound (‖T (0, 0)‖ + 1) ?_
  filter_upwards [exists_coreCoordinate_eq hβ b hr] with ξ hξ
  obtain ⟨w, hw0, hwr, rfl⟩ := hξ
  obtain ⟨he, hlt⟩ := hball (y := ((0 : ℝ), w)) (by simpa [Prod.dist_eq, dist_eq_norm] using hwr)
  rw [he hw0] at hlt
  simpa [coreFrame, norm_zpow, hw0] using hlt.le

/-- **The bound of a continuous form.** If `q dz + q' conj dz` is continuous at the core, then both
coefficients are bounded at the cusp in the cone metric. -/
theorem isBigO_form (hβ : ∀ i, 0 < β i) {b k : ℤ} {i : Fin 3} {q q' : ℂ → ℂ}
    {T : ℝ × ℂ → (ℝ × ℂ →L[ℝ] ℂ)} (hT : ContinuousAt T (0, 0))
    (h : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℂ)), p.2 ≠ 0 →
      T p = coreFrame k p.2 •
        (q (cusp i (coreCoordinate (β i) b p)) •
            fderiv ℝ (fun y => cusp i (coreCoordinate (β i) b y)) p +
          q' (cusp i (coreCoordinate (β i) b p)) • Complex.conjCLE.toContinuousLinearMap.comp
            (fderiv ℝ (fun y => cusp i (coreCoordinate (β i) b y)) p))) :
    ((fun ξ => ((‖ξ‖ ^ ((coneExponent β i : ℝ) / β i) : ℝ) : ℂ) * q (cusp i ξ))
        =O[𝓝[≠] 0] fun _ => (1 : ℂ)) ∧
      (fun ξ => ((‖ξ‖ ^ ((coneExponent β i : ℝ) / β i) : ℝ) : ℂ) * q' (cusp i ξ))
        =O[𝓝[≠] 0] fun _ => (1 : ℂ) := by
  have hb : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℂ)), ‖T p‖ < ‖T (0, 0)‖ + 1 :=
    hT.norm.eventually_lt continuousAt_const (by linarith)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (h.and hb)
  obtain ⟨c, hc, hrate⟩ : ∃ c : ℝ, 0 < c ∧ ∀ ξ : ℂ, ξ ≠ 0 →
      ‖(cusp i ξ - puncture i) * cuspSign i‖ =
        c * ‖ξ‖ ^ ((coneExponent β i : ℝ) / β i + 1 / (β i : ℝ)) := by
    have hR : ∀ j, (β j : ℝ) ≠ 0 := fun j => Int.cast_ne_zero.mpr (hβ j).ne'
    fin_cases i
    · refine ⟨4, by norm_num, fun ξ hξ => ?_⟩
      have := hR 0
      simp [coneExponent, cusp, puncture, cuspSign]
      rw [show (-(β 0 : ℝ) - 1) / β 0 + (β 0 : ℝ)⁻¹ = -1 by field_simp; ring, Real.rpow_neg_one]
      ring
    · refine ⟨1 / 4, by norm_num, fun ξ hξ => ?_⟩
      have := hR 1
      simp [coneExponent, cusp, puncture, cuspSign]
      rw [show ((β 1 : ℝ) - 1) / β 1 + (β 1 : ℝ)⁻¹ = 1 by field_simp; ring, Real.rpow_one]
      ring
    · refine ⟨1 / 4, by norm_num, fun ξ hξ => ?_⟩
      have := hR 2
      simp [coneExponent, cusp, puncture, cuspSign]
      rw [show ((β 2 : ℝ) - 1) / β 2 + (β 2 : ℝ)⁻¹ = 1 by field_simp; ring, Real.rpow_one]
      ring
  refine ⟨IsBigO.of_bound ((‖T (0, 0)‖ + 1) / (c * β i)) ?_,
    IsBigO.of_bound ((‖T (0, 0)‖ + 1) / (c * β i)) ?_⟩
  all_goals
    filter_upwards [exists_coreCoordinate_eq (hβ i) b hr] with ξ hξ
    obtain ⟨w, hw0, hwr, hwξ⟩ := hξ
    obtain ⟨he, hlt⟩ := hball (y := ((0 : ℝ), w)) (by simpa [Prod.dist_eq, dist_eq_norm] using hwr)
    have hξ0 : ξ ≠ 0 := hwξ ▸ mul_ne_zero (zpow_ne_zero _ (by simpa using hw0))
      (Complex.exp_ne_zero _)
    have hn : ∀ η : ℂ, ‖η‖ = 1 → ‖T (0, w) (0, η)‖ ≤ ‖T (0, 0)‖ + 1 := fun η hη =>
      ((T (0, w)).le_opNorm _).trans (le_trans (mul_le_of_le_one_right (norm_nonneg _)
        (by simp [Prod.norm_def, hη])) hlt.le)
    have h1 := hn 1 (by simp)
    have hI := hn Complex.I (by simp)
    rw [he hw0, fderiv_cusp_comp_coreCoordinate _ _ _ hw0] at h1 hI
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', zero_smul, add_zero, smul_eq_mul,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, map_one, Complex.conj_I,
      map_inv₀, Complex.conj_conj, Complex.conj_ofReal, map_intCast, map_neg, hwξ] at h1 hI
    have hfr : ‖coreFrame k w‖ = 1 := by simp [coreFrame, norm_zpow, hw0]
    have hrt := hrate ξ hξ0
    set P : ℂ := (cusp i ξ - puncture i) * cuspSign i with hP
    rw [norm_mul, hfr, one_mul] at h1 hI
    have hnw : ‖w‖ = ‖ξ‖ ^ (1 / (β i : ℝ)) := by
      rw [← hwξ, norm_coreCoordinate, ← Real.rpow_intCast, ← Real.rpow_mul (norm_nonneg _),
        mul_one_div_cancel (Int.cast_ne_zero.mpr (hβ i).ne'), Real.rpow_one]
    set A : ℂ := q (cusp i ξ) * (P * ((β i : ℂ) * (conj w)⁻¹)) with hA
    set B : ℂ := q' (cusp i ξ) * (conj P * ((β i : ℂ) * w⁻¹)) with hB
    have e1 : ‖A + B‖ ≤ ‖T (0, 0)‖ + 1 := by
      refine le_trans (le_of_eq ?_) h1
      simp [hA, hB, hP]
    have e2 : ‖A - B‖ ≤ ‖T (0, 0)‖ + 1 := by
      refine le_trans (le_of_eq ?_) hI
      rw [show q (cusp i ξ) * (P * ((β i : ℂ) * (conj w)⁻¹ * -Complex.I)) +
          q' (cusp i ξ) * (conj (cusp i ξ - puncture i) * (cuspSign i : ℂ) *
            ((β i : ℂ) * w⁻¹ * - -Complex.I)) = -Complex.I * (A - B) by
        simp only [hA, hB, hP, map_mul, Complex.conj_ofReal]; ring]
      simp
    clear_value P A B
    have hβR : (0 : ℝ) < β i := Int.cast_pos.mpr (hβ i)
    have hwinv : ‖ξ‖ ^ ((coneExponent β i : ℝ) / β i + 1 / (β i : ℝ)) * ‖w‖⁻¹ =
        ‖ξ‖ ^ ((coneExponent β i : ℝ) / β i) := by
      rw [hnw, ← Real.rpow_neg (norm_nonneg _), ← Real.rpow_add (norm_pos_iff.mpr hξ0),
        add_neg_cancel_right]
    rw [norm_one, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      le_div_iff₀ (mul_pos hc hβR), ← hwinv]
  · have h2 := norm_add_le (A + B) (A - B)
    rw [show A + B + (A - B) = 2 * A by ring, norm_mul, Complex.norm_ofNat, hA, norm_mul, norm_mul,
      norm_mul, norm_inv, Complex.norm_conj, hrt, Complex.norm_intCast, abs_of_pos hβR, ← hA] at h2
    linear_combination (h2 + e1 + e2) / 2
  · have h2 := norm_sub_le (A + B) (A - B)
    rw [show A + B - (A - B) = 2 * B by ring, norm_mul, Complex.norm_ofNat, hB, norm_mul, norm_mul,
      norm_mul, norm_inv, Complex.norm_conj, hrt, Complex.norm_intCast, abs_of_pos hβR, ← hB] at h2
    linear_combination (h2 + e1 + e2) / 2

end Gauge.SeifertFlow
