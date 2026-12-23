/-
A section whose argument is constant along a Legendrian graph.
-/
import Canon.Lemmas.ContactOpenBook.Positivity
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.RidgeSection
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Turning a section along a graph

A transverse section with a ridge along a Legendrian graph is multiplied by a function of norm one
that makes it real along the graph.  The argument is extended from the graph along the Reeb field,
so the Reeb field still turns the argument of the product forward.

## Main results

* `FurtherProofs.ContactClass.exists_real_section`: the section.
-/

open scoped ContDiff ComplexConjugate Topology
open Set Metric Filter ContactOpenBook ContactOpenBook.Ambient

noncomputable section

namespace FurtherProofs.ContactClass

/-- The argument of a complex number, cut off where the real part is less than `2 m`. -/
def cutArg (m : ℝ) (s : ℂ) : ℝ := Real.smoothTransition ((s.re - m) / m) * s.arg

/-- The cut-off argument is smooth. -/
theorem contDiff_cutArg {m : ℝ} (hm : 0 < m) : ContDiff ℝ ∞ (cutArg m) := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases lt_or_ge s.re m with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Complex.continuous_re.continuousAt.eventually_lt_const h] with z hz
    rw [cutArg, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith) hm.le), zero_mul]
  · have h1 : s ∈ Complex.slitPlane := Or.inl (by linarith)
    have h2 : ContDiffAt ℝ ∞ Complex.arg s :=
      (Complex.imCLM.contDiff.contDiffAt.comp s ((Complex.contDiffAt_log (n := ∞)
        h1).restrict_scalars ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun z => (Complex.log_im z).symm)
    exact ((Real.smoothTransition.contDiff.comp ((Complex.reCLM.contDiff.sub
      contDiff_const).div_const m)).contDiffAt).mul h2

/-- Where the real part is at least `2 m` the cut-off argument is the argument. -/
theorem cutArg_eq {m : ℝ} (hm : 0 < m) {s : ℂ} (h : 2 * m ≤ s.re) : cutArg m s = s.arg := by
  rw [cutArg, Real.smoothTransition.one_of_one_le ((one_le_div hm).2 (by linarith)), one_mul]

/-- The cut-off argument is at most `π`. -/
theorem abs_cutArg_le (m : ℝ) (s : ℂ) : |cutArg m s| ≤ Real.pi := by
  rw [cutArg, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans
    (Complex.abs_arg_le_pi s)

variable {N : ℕ} {A : Ambient N} {C δ : ℝ}

/-- The differential of a function with bounds at the scale is `O(k)`. -/
theorem norm_fderiv_le_of_gauge (hB : A.Bounds C δ) {k B : ℝ} (hk : 1 ≤ k) {S : Space N → ℂ}
    (hS : Differentiable ℝ S) {y : Space N} (hy : y ∈ A.carrier)
    (hb : IsScaledBound k B (ball y (2 / √k)) (A.gauge k y S)) :
    ‖fderiv ℝ S y‖ ≤ 2 * C * B * k := by
  have hk0 : 0 < k := by linarith
  have hyb : y ∈ ball y (2 / √k) := mem_ball_self (by positivity)
  have h1 := hb.norm_fderiv_le hyb
  have h2 := hb.norm_le hyb
  rw [(A.hasFDerivAt_gauge k y (hS y)).fderiv] at h1
  simp only [gauge, phase, sub_self, map_zero, zero_div, add_zero, mul_zero, Complex.ofReal_zero,
    neg_zero, zero_mul, Complex.exp_zero, one_smul, one_mul, phaseDeriv, smul_zero] at h1 h2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans h2
  have h3 : ‖(k • A.a y).smulRight (Complex.I * S y)‖ ≤ C * B * k := by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_mul, Complex.norm_I, one_mul,
      Real.norm_of_nonneg hk0.le]
    calc k * ‖A.a y‖ * ‖S y‖ ≤ k * C * B := mul_le_mul (mul_le_mul_of_nonneg_left (hB.a_le y hy)
          hk0.le) h2 (norm_nonneg _) (mul_nonneg hk0.le (by linarith [hB.one_le]))
      _ = C * B * k := by ring
  have h4 : B * √k ≤ C * B * k := by
    calc B * √k ≤ B * k := mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.2 (Or.inr hk)) hB0
      _ ≤ C * (B * k) := le_mul_of_one_le_left (by positivity) hB.one_le
      _ = C * B * k := by ring
  linarith [norm_le_norm_sub_add (fderiv ℝ S y) ((k • A.a y).smulRight (Complex.I * S y))]

/-- A map `pr` that fixes a compact set and kills the Reeb field there is almost constant along the
Reeb field nearby. -/
theorem exists_norm_fderiv_reeb_le {G V : Set (Space N)} (hG : IsCompact G) (hGA : G ⊆ A.carrier)
    (hV : IsOpen V) (hGV : G ⊆ V) {pr : Space N → Space N} (hpr : ContDiffOn ℝ ∞ pr V)
    (hprR : ∀ y ∈ G, fderiv ℝ pr y (A.reeb y) = 0) :
    ∃ K r : ℝ, 0 ≤ K ∧ 0 < r ∧ ∀ p ∈ G, ∀ y, ‖y - p‖ ≤ r →
      y ∈ V ∧ ‖fderiv ℝ pr y (A.reeb y)‖ ≤ K * ‖y - p‖ := by
  obtain ⟨K, r, hK, hr, hsub, h⟩ := exists_taylor (hV.inter A.isOpen_nhd) hG
    (subset_inter hGV (hGA.trans A.subset_nhd)) (f := fun y => fderiv ℝ pr y (A.reeb y))
    (((hpr.fderiv_of_isOpen hV (by simp)).mono inter_subset_left).clm_apply
      (A.contDiffOn_reeb.mono inter_subset_right))
  refine ⟨K, r, hK, hr, fun p hp y hy => ⟨(hsub (mem_cthickening_of_dist_le y p r G hp
    (by rwa [dist_eq_norm]))).1, ?_⟩⟩
  have h1 := (h p hp y hy).2.1
  rwa [hprR p hp, sub_zero] at h1

/-- **A section that is real along a graph.**  Let `G` be a compact set of points of the manifold
whose phases agree to third order, but for pairs that are as far from each other as from a vertex
`w`, and let `pr` fix `G` and kill the Reeb field there.  Then there is a function near the manifold
whose differential is positive on the contact planes where the function is small, whose argument the
Reeb field turns forward where it is not, and which is a negative real number at each point of
`G`.  Its differential is real on the vectors at these points that `pr` keeps. -/
theorem exists_real_section (A : Ambient N) {G : Set (Space N)} (hG : IsCompact G)
    (hGA : G ⊆ A.carrier) {w : Space N} (hw : w ∈ G) {D : ℝ} (hD : 1 ≤ D)
    (hphase : ∀ p ∈ G, ∀ y ∈ G, |A.phase p y| ≤ D * ‖y - p‖ ^ 3 ∨
      ‖p - w‖ + ‖y - w‖ ≤ D * ‖y - p‖)
    (hphase' : ∀ y ∈ G, |A.phase w y| ≤ D * ‖y - w‖ ^ 3) {V : Set (Space N)} (hV : IsOpen V)
    (hGV : G ⊆ V) {pr : Space N → Space N} (hpr : ContDiffOn ℝ ∞ pr V)
    (hprA : MapsTo pr V A.carrier) (hprG : ∀ y ∈ G, pr y = y)
    (hprR : ∀ y ∈ G, fderiv ℝ pr y (A.reeb y) = 0) :
    ∃ (ε : ℝ) (S : Space N → ℂ), 0 < ε ∧ (∀ y ∈ A.carrier, ContDiffAt ℝ ∞ S y) ∧
      (∀ y ∈ A.carrier, ‖S y‖ < ε → 0 < A.pairing y (fderiv ℝ S y)) ∧
      (∀ y ∈ A.carrier, ε / 2 ≤ ‖S y‖ → 0 < (conj (S y) * fderiv ℝ S y (A.reeb y)).im) ∧
      (∀ y ∈ G, S y = -(‖S y‖ : ℂ) ∧ ε ≤ ‖S y‖) ∧
      ∀ y ∈ G, ∀ v, fderiv ℝ pr y v = v → (fderiv ℝ S y v).im = 0 := by
  obtain ⟨C, δ, hB⟩ := A.exists_bounds
  obtain ⟨B, η, m, R, hη, hm, hev⟩ := exists_ridge_section A hG hGA hw hD hphase hphase'
  obtain ⟨K, r, hK, hr, hkill⟩ := exists_norm_fderiv_reeb_le hG hGA hV hGV hpr hprR
  -- bounds on the cut-offs
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) B).exists_bound_of_continuousOn
    ((contDiff_cutArg hm).continuous_fderiv (by simp)).continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := -(B ^ 2 / m ^ 2 + 1)) (b := B ^ 2 / m ^ 2 + 1)
    ).exists_bound_of_continuousOn
    (Real.smoothTransition.contDiff.continuous_deriv (n := ∞) (by simp)).continuousOn
  set ε := min η m with hε
  have hε0 : 0 < ε := lt_min hη hm
  set L := |M₂| * (2 * B * (C * B)) / (3 * m ^ 2) * Real.pi + |M₁| * (2 * C * B) * (K * R) with hL
  obtain ⟨k, ⟨S, hS, hbound, htrans, hreal, hfar⟩, hk, hk'⟩ := (hev.and
    ((eventually_ge_atTop (1 : ℝ)).and (Real.tendsto_sqrt_atTop.eventually_ge_atTop
      (|R| / r + 2 * C * B / ε + |L| + 1)))).exists
  have hk0 : 0 < k := by linarith
  have hs : 0 < √k := Real.sqrt_pos.2 hk0
  have hsk : √k * √k = k := Real.mul_self_sqrt hk0.le
  have hC := hB.one_le
  have hC0 : (0 : ℝ) ≤ C := by linarith
  have hSd : Differentiable ℝ S := hS.differentiable (by simp)
  have hval := fun y (hy : y ∈ A.carrier) => hB.norm_values_le hk0 hS hy (hbound y hy)
  have hB0 : 0 ≤ B := (hval w (hGA hw)).1
  have hRk : ∀ y ∈ A.carrier, m ≤ ‖S y‖ → ∃ p ∈ G, ‖y - p‖ ≤ R / √k ∧ ‖y - p‖ ≤ r := by
    intro y hy h
    obtain ⟨p, hp, h1⟩ := hfar y hy h
    refine ⟨p, hp, h1, h1.trans ?_⟩
    rw [div_le_iff₀ hs, ← div_le_iff₀' hr]
    linarith [div_nonneg (mul_nonneg (mul_nonneg zero_le_two hC0) hB0) hε0.le, abs_nonneg L,
      div_le_div_of_nonneg_right (le_abs_self R) hr.le]
  let h : ℂ → ℝ := fun s => Real.smoothTransition ((3 * m ^ 2)⁻¹ * (‖s‖ ^ 2 - m ^ 2))
  have hh : ContDiff ℝ ∞ h := Real.smoothTransition.contDiff.comp
    (contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const))
  let ψ : Space N → ℝ := fun y => h (S y) * cutArg m (S (pr y))
  have hψ0 : ∀ y, ‖S y‖ < m → ψ =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    filter_upwards [hS.continuous.norm.continuousAt.eventually_lt_const hy] with z hz
    simp only [ψ, h]
    rw [Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.2 (pow_le_pow_left₀ (norm_nonneg _) hz.le 2))), zero_mul]
  have hψ : ∀ y ∈ A.carrier, ContDiffAt ℝ ∞ ψ y ∧ |fderiv ℝ ψ y (A.reeb y)| ≤ |L| * √k := by
    intro y hy
    rcases lt_or_ge ‖S y‖ m with hlt | hge
    · refine ⟨contDiffAt_const.congr_of_eventuallyEq (hψ0 y hlt), ?_⟩
      rw [(hψ0 y hlt).fderiv_eq]
      simp
      positivity
    obtain ⟨p, hp, hpR, hpr'⟩ := hRk y hy hge
    obtain ⟨hyV, hy2⟩ := hkill p hp y hpr'
    have hprd : ContDiffAt ℝ ∞ pr y := hpr.contDiffAt (hV.mem_nhds hyV)
    have hq := hprA hyV
    refine ⟨(hh.comp hS).contDiffAt.mul ((contDiff_cutArg hm).contDiffAt.comp y
      (hS.contDiffAt.comp y hprd)), ?_⟩
    -- the two derivatives along the Reeb field
    have e1 : HasFDerivAt (fun z => h (S z)) _ y :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        _).hasDerivAt.comp_hasFDerivAt y
          (((hSd y).hasFDerivAt.norm_sq.sub_const (m ^ 2)).const_mul (3 * m ^ 2)⁻¹)
    have e2 : HasFDerivAt (fun z => cutArg m (S (pr z))) _ y :=
      ((contDiff_cutArg hm).differentiable (by simp) _).hasFDerivAt.comp y
        ((hSd _).hasFDerivAt.comp y (hprd.differentiableAt (by simp)).hasFDerivAt)
    have e3 : HasFDerivAt ψ _ y := e1.mul e2
    rw [e3.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    have t1 : |h (S y) * fderiv ℝ (cutArg m) (S (pr y)) (fderiv ℝ S (pr y)
        (fderiv ℝ pr y (A.reeb y)))| ≤ |M₁| * (2 * C * B) * (K * R) * √k := by
      have a1 : |h (S y)| ≤ 1 := by
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      have a2 : ‖fderiv ℝ (cutArg m) (S (pr y))‖ ≤ |M₁| :=
        (hM₁ _ (mem_closedBall_zero_iff.2 (hval _ hq).2.1)).trans (le_abs_self M₁)
      have a3 := norm_fderiv_le_of_gauge hB hk hSd hq (hbound _ hq)
      have a4 : ‖fderiv ℝ pr y (A.reeb y)‖ ≤ K * (R / √k) :=
        hy2.trans (mul_le_mul_of_nonneg_left hpR hK)
      rw [abs_mul, ← Real.norm_eq_abs (fderiv ℝ (cutArg m) _ _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) a1).trans ?_
      refine ((fderiv ℝ (cutArg m) (S (pr y))).le_of_opNorm_le_of_le a2
        ((fderiv ℝ S (pr y)).le_of_opNorm_le_of_le a3 a4)).trans (le_of_eq ?_)
      calc _ = |M₁| * (2 * C * B) * (K * R) * (k / √k) := by ring
        _ = _ := by rw [Real.div_sqrt]
    have t2 : |cutArg m (S (pr y)) * (deriv Real.smoothTransition ((3 * m ^ 2)⁻¹ *
        (‖S y‖ ^ 2 - m ^ 2)) * ((3 * m ^ 2)⁻¹ * 2 • inner ℝ (S y) (fderiv ℝ S y (A.reeb y))))| ≤
        |M₂| * (2 * B * (C * B)) / (3 * m ^ 2) * Real.pi * √k := by
      have a1 : |inner ℝ (S y) (fderiv ℝ S y (A.reeb y))| ≤ B * (C * B * √k) := by
        have a2 : inner ℝ (S y) (fderiv ℝ S y (A.reeb y)) = inner ℝ (S y) (A.rate k S y) := by
          rw [rate, inner_sub_right, sub_eq_self.2]
          simp only [Complex.inner, Complex.mul_re, Complex.mul_im]
          simp
          ring
        rw [a2]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hval y hy).2.1 (hval y hy).2.2.1
          (norm_nonneg _) hB0)
      have a3 : |deriv Real.smoothTransition ((3 * m ^ 2)⁻¹ * (‖S y‖ ^ 2 - m ^ 2))| ≤ |M₂| := by
        rw [← Real.norm_eq_abs]
        refine (hM₂ _ ?_).trans (le_abs_self M₂)
        have b1 : ‖S y‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hval y hy).2.1 2
        have b2 : (3 * m ^ 2)⁻¹ * (‖S y‖ ^ 2 - m ^ 2) = ‖S y‖ ^ 2 / m ^ 2 / 3 - 1 / 3 := by
          field_simp
        have b3 : ‖S y‖ ^ 2 / m ^ 2 ≤ B ^ 2 / m ^ 2 := div_le_div_of_nonneg_right b1 (sq_nonneg m)
        have b4 : 0 ≤ ‖S y‖ ^ 2 / m ^ 2 := by positivity
        rw [b2]
        constructor <;> linarith
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (3 * m ^ 2)⁻¹), nsmul_eq_mul,
        abs_mul, Nat.cast_ofNat, abs_two]
      calc _ ≤ Real.pi * (|M₂| * ((3 * m ^ 2)⁻¹ * (2 * (B * (C * B * √k))))) := by
            gcongr
            exact abs_cutArg_le _ _
        _ = _ := by
            field_simp
    refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (le_abs_self L)) hs.le
    rw [hL]
    ring
  -- the turned section
  let u : Space N → ℂ := fun y => Complex.exp (-(ψ y : ℂ) * Complex.I)
  have hu : ∀ y, ‖u y‖ = 1 := fun y => by
    simp only [u]
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have hn : ∀ y, ‖-(u y * S y)‖ = ‖S y‖ := fun y => by rw [norm_neg, norm_mul, hu, one_mul]
  have hone : ∀ s : ℂ, 2 * m ≤ s.re →
      Complex.exp (-((h s * cutArg m s : ℝ) : ℂ) * Complex.I) * s = ‖s‖ := fun s h1 => by
    have h2 : 2 * m ≤ ‖s‖ := h1.trans (Complex.re_le_norm _)
    have h4 : 1 ≤ (3 * m ^ 2)⁻¹ * (‖s‖ ^ 2 - m ^ 2) := by
      rw [le_inv_mul_iff₀ (by positivity)]
      linarith [pow_le_pow_left₀ (by linarith) h2 2]
    simp only [h]
    rw [cutArg_eq hm h1, Real.smoothTransition.one_of_one_le h4, one_mul]
    calc _ = Complex.exp (-s.arg * Complex.I) * (‖s‖ * Complex.exp (s.arg * Complex.I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I]
      _ = ‖s‖ * (Complex.exp (-s.arg * Complex.I) * Complex.exp (s.arg * Complex.I)) := by ring
      _ = ‖s‖ := by rw [← Complex.exp_add]; simp
  refine ⟨ε, fun y => -(u y * S y), hε0, fun y hy => ?_, fun y hy h1 => ?_, fun y hy h1 => ?_,
    fun y hy => ?_, fun y hy v hv => ?_⟩
  · exact ((Complex.contDiff_exp.contDiffAt.comp y ((Complex.ofRealCLM.contDiff.contDiffAt.comp y
      (hψ y hy).1).neg.mul contDiffAt_const)).mul hS.contDiffAt).neg
  · -- where the section is small it is not turned
    rw [hn] at h1
    have h2 : (fun z => -(u z * S z)) =ᶠ[𝓝 y] fun z => -S z := by
      filter_upwards [hψ0 y (h1.trans_le (min_le_right _ _))] with z hz
      simp [u, hz]
    have h3 : fderiv ℝ (fun z => -(u z * S z)) y = (-1 : ℝ) • fderiv ℝ S y := by
      rw [h2.fderiv_eq, fderiv_fun_neg]
      ext v
      simp
    rw [h3, (A.pairing_energy_smul y (-1) _).1]
    have h4 := (htrans y hy).resolve_left (not_le.2 (h1.trans_le (min_le_left _ _)))
    linarith [mul_pos (pow_pos hη 2) hk0]
  · -- the argument turns forward
    rw [hn] at h1
    have hψd : HasFDerivAt ψ (fderiv ℝ ψ y) y :=
      ((hψ y hy).1.differentiableAt (by simp)).hasFDerivAt
    have hd : HasFDerivAt (fun z => -(u z * S z)) _ y :=
      (((Complex.ofRealCLM.hasFDerivAt.comp y hψd).neg.mul_const Complex.I).cexp.mul
        (hSd y).hasFDerivAt).neg
    set t := fderiv ℝ ψ y (A.reeb y) with ht
    have h2 : fderiv ℝ (fun z => -(u z * S z)) y (A.reeb y) =
        -(u y * (A.rate k S y + Complex.I * k * S y - t * Complex.I * S y)) := by
      rw [hd.fderiv]
      simp [rate, u, ht]
      ring
    have h3 : conj (u y) * u y = 1 := by rw [Complex.conj_mul', hu]; simp
    have h4 : conj (-(u y * S y)) *
        -(u y * (A.rate k S y + Complex.I * k * S y - t * Complex.I * S y)) =
        conj (S y) * A.rate k S y + ((k - t) * ‖S y‖ ^ 2 : ℝ) * Complex.I := by
      rw [map_neg, map_mul]
      push_cast
      linear_combination (conj (S y) * (A.rate k S y + Complex.I * k * S y -
        t * Complex.I * S y)) * h3 + (k - t) * Complex.I * Complex.conj_mul' (S y)
    have h5 := (abs_le.1 ((Complex.abs_im_le_norm (conj (S y) * A.rate k S y)).trans_eq
      (by rw [norm_mul, Complex.norm_conj]))).1
    have h6 := mul_le_mul_of_nonneg_left (hval y hy).2.2.1 (norm_nonneg (S y))
    have h7 := (abs_le.1 (hψ y hy).2).2
    have h8 : 0 < ‖S y‖ := by linarith
    have h9 : C * B * √k < (k - t) * ‖S y‖ := by
      have e1 : 2 * C * B / ε * (ε / 2) ≤ 2 * C * B / ε * ‖S y‖ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have e2 : 2 * C * B / ε * (ε / 2) = C * B := by field_simp
      have e3 : (2 * C * B / ε + 1) * √k ≤ k - t := by
        have e4 := mul_le_mul_of_nonneg_right hk' hs.le
        have e5 : 0 ≤ |R| / r * √k := by positivity
        rw [hsk] at e4
        linarith
      calc C * B * √k ≤ 2 * C * B / ε * ‖S y‖ * √k := by
            rw [← e2]
            exact mul_le_mul_of_nonneg_right e1 hs.le
        _ < (2 * C * B / ε + 1) * √k * ‖S y‖ := by linarith [mul_pos hs h8]
        _ ≤ (k - t) * ‖S y‖ := mul_le_mul_of_nonneg_right e3 h8.le
    have h10 := mul_lt_mul_of_pos_left h9 h8
    rw [h2, h4, Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
    linarith
  · have h1 := hreal y hy
    refine ⟨?_, ?_⟩
    · rw [hn, neg_inj]
      simp only [u, ψ, hprG y hy]
      exact hone _ h1
    · rw [hn]
      exact (min_le_right _ _).trans (by linarith [Complex.re_le_norm (S y)])
  · -- to first order the section and its value at the projected point agree
    let F : ℂ × ℂ → ℂ := fun p =>
      -(Complex.exp (-((h p.1 * cutArg m p.2 : ℝ) : ℂ) * Complex.I) * p.1)
    have hF : DifferentiableAt ℝ F (S y, S y) := by
      have h1 : ContDiff ℝ ∞ F := ((Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
        ((hh.comp contDiff_fst).mul ((contDiff_cutArg hm).comp contDiff_snd))).neg.mul
          contDiff_const)).mul contDiff_fst).neg
      exact h1.differentiable (by simp) _
    have hprd : DifferentiableAt ℝ pr y :=
      (hpr.contDiffAt (hV.mem_nhds (hGV hy))).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun z => S (pr z)) ((fderiv ℝ S y).comp (fderiv ℝ pr y)) y := by
      have h2 := (hSd (pr y)).hasFDerivAt.comp y hprd.hasFDerivAt
      rwa [hprG y hy] at h2
    have h2 : HasFDerivAt (fun z => -(u z * S z)) _ y :=
      HasFDerivAt.comp (g := F) (f := fun z => (S z, S (pr z))) y (by
        rw [hprG y hy]
        exact hF.hasFDerivAt) ((hSd y).hasFDerivAt.prodMk h1)
    rw [h2.fderiv]
    have h3 : HasFDerivAt (fun s => (F (s, s)).im) _ (S y) := Complex.imCLM.hasFDerivAt.comp (S y)
      (HasFDerivAt.comp (g := F) (f := fun s => (s, s)) (S y) hF.hasFDerivAt
        ((hasFDerivAt_id (S y)).prodMk (hasFDerivAt_id (S y))))
    have h4 := (uniqueDiffWithinAt_convex (convex_halfSpace_re_ge (2 * m))
      (by
        rw [Complex.interior_setOfPred_le_re]
        exact ⟨((2 * m + 1 : ℝ) : ℂ), by simp⟩) (subset_closure (hreal y hy))).eq
      h3.hasFDerivWithinAt ((hasFDerivWithinAt_const (0 : ℝ) (S y) _).congr (fun s hs => by
        simp only [F, hone s hs]
        simp) (by
        simp only [F, hone _ (hreal y hy)]
        simp))
    have h5 := congrArg (fun L : ℂ →L[ℝ] ℝ => L (fderiv ℝ S y v)) h4
    simpa [hv] using h5

end FurtherProofs.ContactClass
