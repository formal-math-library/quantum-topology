/-
Integrability against Levi forms with bounded difference.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Inequality
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.QuantumDensity
import Canon.Lemmas.FurtherNotions.MongeAmpere.Cut
import Canon.Lemmas.FurtherNotions.MongeAmpere.Weights

/-!
# Levi forms of functions with bounded difference

Let `v` be an exhaustion of an open set whose Levi form is a negative multiple of that of a
plurisubharmonic function `ψ`.  If `v` is integrable against the Levi form of `ψ` and a positive
field without divergence, it is so against the Levi form of every plurisubharmonic function that
differs from `ψ` by a bounded function.

## Main result

* `FurtherNotions.MongeAmpere.IsExhaustion.integrableOn_of_levi`
-/

open FurtherTheory.Faithful Filter MeasureTheory Set Topology
open scoped ComplexConjugate ComplexOrder ContDiff

noncomputable section

namespace FurtherNotions.MongeAmpere

variable {U : Set (Fin 3 → ℂ)} {v φ ψ : (Fin 3 → ℂ) → ℝ} {G : ℝ → ℝ} {R : ℝ}
  {K : (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ}

/-- Functions that vanish off an upper level set are integrable. -/
theorem IsExhaustion.integrableOn (h : IsExhaustion U v) {q : (Fin 3 → ℂ) → ℝ}
    (hq : ContinuousOn q U) (h0 : ∀ z ∈ U, v z < -R → q z = 0) : IntegrableOn q U := by
  refine IntegrableOn.of_forall_sdiff_eq_zero (s := {z | z ∈ U ∧ -R ≤ v z})
    ((hq.mono fun z hz => hz.1).integrableOn_compact (h.isCompact R)) h.isOpen.measurableSet
    fun z hz => h0 z hz.1 (not_le.1 fun h1 => hz.2 ⟨hz.1, h1⟩)

/-- The field at the derivative of the exhaustion. -/
def gradPairing (v : (Fin 3 → ℂ) → ℝ) (K : (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ)
    (z : Fin 3 → ℂ) : ℝ :=
  (pairing (Matrix.vecMulVec (fun j => dHol (Pi.single j 1) (fun y => (v y : ℂ)) z)
    (star fun j => dHol (Pi.single j 1) (fun y => (v y : ℂ)) z)) (K z)).re

/-- The pairing of two matrices is additive in the first one. -/
theorem pairing_add_left (A A' B : Matrix (Fin 3) (Fin 3) ℂ) :
    pairing (A + A') B = pairing A B + pairing A' B := by
  simp only [pairing, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- The pairing of the zero matrix with a matrix is zero. -/
theorem pairing_zero_left (B : Matrix (Fin 3) (Fin 3) ℂ) : pairing 0 B = 0 := by
  simp [pairing]

/-- A scalar factor of the first matrix is a factor of the pairing. -/
theorem pairing_smul_left (a : ℂ) (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    pairing (a • A) B = a * pairing A B := by
  simp only [pairing, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- The Levi form of a constant. -/
theorem levi_const (r : ℝ) (z : Fin 3 → ℂ) : levi (fun _ => r) z = 0 := by
  have e : ∀ a : Fin 3, dHol (Pi.single a 1) (fun _ : Fin 3 → ℂ => (r : ℂ)) = fun _ => 0 :=
    fun a => funext fun y => by simp [wirtinger]
  ext a c
  simp only [levi, Matrix.of_apply, e]
  simp [wirtinger]

variable {k : ℝ}

/-- **Integration by parts for functions of the exhaustion.** -/
theorem IsExhaustion.integral_comp_mul (h : IsExhaustion U v) (hK : IsDivergenceFree K U)
    (hv : ∀ z ∈ U, levi v z = (-k : ℂ) • levi ψ z) (hG : ContDiff ℝ ∞ G) (h0 : ∀ s ≤ -R, G s = 0)
    (hφ : ∀ z ∈ U, ContDiffAt ℝ ∞ φ z) :
    ∫ z in U, G (v z) * (pairing (levi φ z) (K z)).re = ∫ z in U, φ z *
      (deriv (deriv G) (v z) * gradPairing v K z -
        k * deriv G (v z) * (pairing (levi ψ z) (K z)).re) := by
  have h1 := hK.integral_mul_re_pairing_levi (h.contDiff_cut hG h0) (h.hasCompactSupport_cut h0)
    (fun z hz => (h.tsupport_cut_subset h0 hz).1) hφ
  have h2 : ∀ z ∉ U, cut U v G =ᶠ[𝓝 z] 0 := fun z hz =>
    notMem_tsupport_iff_eventuallyEq.1 fun h3 => hz (h.tsupport_cut_subset h0 h3).1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun z hz => by
      rw [(h2 z hz).self_of_nhds, Pi.zero_apply, zero_mul],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      (f := fun z => φ z * (pairing (levi (cut U v G) z) (K z)).re) fun z hz => by
      rw [(levi_congr (h2 z hz) : _ = levi (fun _ => (0 : ℝ)) z), levi_const]
      simp [pairing_zero_left]] at h1
  refine (setIntegral_congr_fun h.isOpen.measurableSet fun z hz => ?_).trans
    (h1.trans (setIntegral_congr_fun h.isOpen.measurableSet fun z hz => ?_))
  · exact congrArg (· * _) (indicator_of_mem hz fun z => G (v z)).symm
  · rw [levi_congr (cut_eventuallyEq h.isOpen hz),
      levi_comp (hG.contDiffAt.of_le (by norm_cast)) (h.contDiffAt z hz), hv z hz,
      smul_smul, pairing_add_left, pairing_smul_left, pairing_smul_left, gradPairing,
      Complex.add_re, Complex.re_ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul]
    ring

/-- A rescaled function and its derivatives. -/
theorem deriv_rescale {g : ℝ → ℝ} (hg : Differentiable ℝ g) {N : ℝ} (hN : N ≠ 0) :
    deriv (fun s => N * g (s / N)) = fun s => deriv g (s / N) := funext fun s => by
  have h1 := ((hg (s / N)).hasDerivAt.comp s ((hasDerivAt_id s).div_const N)).const_mul N
  refine h1.deriv.trans ?_
  field_simp

/-- The second derivative of the rescaled function `N g(s / N)` is `g''(s / N) / N`. -/
theorem deriv_deriv_rescale {g : ℝ → ℝ} (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    {N : ℝ} (hN : N ≠ 0) : deriv (deriv fun s => N * g (s / N)) =
      fun s => deriv (deriv g) (s / N) / N := by
  rw [deriv_rescale hg hN]
  funext s
  have h1 := (hg' (s / N)).hasDerivAt.comp s ((hasDerivAt_id s).div_const N)
  refine h1.deriv.trans ?_
  field_simp

/-- **Integrability against Levi forms with bounded difference.** -/
theorem IsExhaustion.integrableOn_of_levi (h : IsExhaustion U v) (hk : 0 ≤ k)
    (hφ : ∀ z ∈ U, ContDiffAt ℝ ∞ φ z) (hψ : ∀ z ∈ U, ContDiffAt ℝ ∞ ψ z)
    (hφ0 : ∀ z ∈ U, (levi φ z).PosSemidef) (hψ0 : ∀ z ∈ U, (levi ψ z).PosSemidef)
    (hv : ∀ z ∈ U, levi v z = (-k : ℂ) • levi ψ z) {B : ℝ} (hB : ∀ z ∈ U, |φ z - ψ z| ≤ B)
    (hK : IsDivergenceFree K U)
    (hK0 : ∀ z ∈ U, ∀ A : Matrix (Fin 3) (Fin 3) ℂ, A.PosSemidef → 0 ≤ pairing A (K z))
    (hi : IntegrableOn (fun z => v z * (pairing (levi ψ z) (K z)).re) U) :
    IntegrableOn (fun z => v z * (pairing (levi φ z) (K z)).re) U := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact integrableOn_empty
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB z₀ hz₀)
  obtain ⟨g, f, C, hg, hf, hC, h0, hgf⟩ := exists_weights
  let a (z : Fin 3 → ℂ) : ℝ := (pairing (levi ψ z) (K z)).re
  let b (z : Fin 3 → ℂ) : ℝ := (pairing (levi φ z) (K z)).re
  let c := gradPairing v K
  have ha0 : ∀ z ∈ U, 0 ≤ a z := fun z hz => (Complex.le_def.1 (hK0 z hz _ (hψ0 z hz))).1
  have hb0 : ∀ z ∈ U, 0 ≤ b z := fun z hz => (Complex.le_def.1 (hK0 z hz _ (hφ0 z hz))).1
  have hc0 : ∀ z ∈ U, 0 ≤ c z := fun z hz => (Complex.le_def.1 (hK0 z hz _
    (Matrix.posSemidef_vecMulVec_self_star _))).1
  have hvc : ContinuousOn v U := fun z hz => (h.contDiffAt z hz).continuousAt.continuousWithinAt
  have hac : ContinuousOn a U := fun z hz => (Complex.continuous_re.continuousAt.comp
    (hK.contDiffAt_pairing hz (hψ z hz)).continuousAt).continuousWithinAt
  have hbc : ContinuousOn b U := fun z hz => (Complex.continuous_re.continuousAt.comp
    (hK.contDiffAt_pairing hz (hφ z hz)).continuousAt).continuousWithinAt
  have hcc : ContinuousOn c U := fun z hz => by
    have h1 : ∀ j, ContDiffAt ℝ ∞ (dHol (Pi.single j 1) fun y => (v y : ℂ)) z := fun j =>
      contDiffAt_wirtinger (Complex.ofRealCLM.contDiff.contDiffAt.comp z (h.contDiffAt z hz)) _ _
    refine (Complex.continuous_re.continuousAt.comp (ContDiffAt.continuousAt (𝕜 := ℝ) (n := ∞)
      (ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ => ContDiffAt.mul ?_
        (hK.contDiffAt z hz j k)))).continuousWithinAt
    exact (h1 j).mul (Complex.conjCLE.contDiff.contDiffAt.comp z (h1 k))
  have hai : IntegrableOn a U := by
    refine Integrable.mono' hi.norm (hac.aestronglyMeasurable h.isOpen.measurableSet)
      ((ae_restrict_iff' h.isOpen.measurableSet).2 (Eventually.of_forall fun z hz => ?_))
    rw [norm_mul, Real.norm_eq_abs (v z), abs_of_nonpos (by linarith [h.le_neg_one z hz])]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [h.le_neg_one z hz])
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have key : ∀ N : ℝ, 0 < N → ∫ z in {z | z ∈ U ∧ -N ≤ v z}, ‖v z * b z‖ ≤
      (∫ z in U, -v z * a z) + 2 * (B * k * C) * ∫ z in U, a z := by
    intro N hN
    let G (s : ℝ) : ℝ := N * g (s / N)
    let H (s : ℝ) : ℝ := N * f (s / N)
    have hGs : ContDiff ℝ ∞ G := contDiff_const.mul (hg.comp (contDiff_id.div_const N))
    have hHs : ContDiff ℝ ∞ H := contDiff_const.mul (hf.comp (contDiff_id.div_const N))
    have hdiv : ∀ s ≤ -(3 * N), s / N ≤ -3 := fun s hs => by
      rw [div_le_iff₀ hN]
      linarith
    have hG0 : ∀ s ≤ -(3 * N), G s = 0 := fun s hs => by simp [G, (h0 _ (hdiv s hs)).1]
    have hH0 : ∀ s ≤ -(3 * N), H s = 0 := fun s hs => by simp [H, (h0 _ (hdiv s hs)).2]
    have hd0 : ∀ {F : ℝ → ℝ}, (∀ s ≤ -(3 * N), F s = 0) → ∀ s < -(3 * N),
        deriv F s = 0 ∧ deriv (deriv F) s = 0 := fun {F} hF s hs => by
      have e : F =ᶠ[𝓝 s] fun _ => 0 := eventually_of_mem (Iio_mem_nhds hs) fun r hr =>
        hF r (mem_Iio.1 hr).le
      have e' : deriv F =ᶠ[𝓝 s] fun _ => 0 := by simpa using e.deriv
      exact ⟨e'.self_of_nhds, by simpa using e'.deriv_eq⟩
    have hGd : ContDiff ℝ ∞ (deriv G) := (contDiff_infty_iff_deriv.1 hGs).2
    have hHd : ContDiff ℝ ∞ (deriv H) := (contDiff_infty_iff_deriv.1 hHs).2
    have hGdd : Continuous (deriv (deriv G)) := (contDiff_infty_iff_deriv.1 hGd).2.continuous
    have hHdd : Continuous (deriv (deriv H)) := (contDiff_infty_iff_deriv.1 hHd).2.continuous
    have hpt : ∀ z ∈ U, 0 ≤ G (v z) ∧ G (v z) ≤ -v z ∧ (-N ≤ v z → -v z ≤ G (v z)) ∧
        |deriv G (v z)| ≤ C ∧ |deriv H (v z)| ≤ C ∧
          |deriv (deriv G) (v z)| ≤ deriv (deriv H) (v z) := fun z hz => by
      have hz1 := h.le_neg_one z hz
      have ht : v z / N ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hN.le
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hgf _ ht
      have e7 : N * (v z / N) = v z := mul_div_cancel₀ _ hN.ne'
      refine ⟨mul_nonneg hN.le e1, ?_, fun e8 => ?_, ?_, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left e2 hN.le
        linarith
      · have := mul_le_mul_of_nonneg_left (e3 (by rw [le_div_iff₀ hN]; linarith)) hN.le
        linarith
      · rwa [deriv_rescale (hg.differentiable (by simp)) hN.ne']
      · rwa [deriv_rescale (hf.differentiable (by simp)) hN.ne']
      · rw [deriv_deriv_rescale (hg.differentiable (by simp)) (hg'.differentiable (by simp)) hN.ne',
          deriv_deriv_rescale (hf.differentiable (by simp)) (hf'.differentiable (by simp)) hN.ne',
          abs_div, abs_of_pos hN]
        exact div_le_div_of_nonneg_right e6 hN.le
    have hcv : ∀ {w : ℝ → ℝ}, Continuous w → ContinuousOn (fun z => w (v z)) U := fun hw =>
      hw.comp_continuousOn hvc
    have E1 := h.integral_comp_mul hK hv hGs hG0 hφ
    have E2 := h.integral_comp_mul hK hv hGs hG0 hψ
    have E3 := h.integral_comp_mul hK hv hHs hH0 (φ := fun _ => 1) fun _ _ => contDiffAt_const
    simp only [levi_const, pairing_zero_left, Complex.zero_re, mul_zero, integral_zero,
      one_mul] at E3
    have hφc : ContinuousOn φ U := fun z hz => (hφ z hz).continuousAt.continuousWithinAt
    have hψc : ContinuousOn ψ U := fun z hz => (hψ z hz).continuousAt.continuousWithinAt
    let X (z : Fin 3 → ℂ) : ℝ := deriv (deriv G) (v z) * c z - k * deriv G (v z) * a z
    have hXc : ContinuousOn X U := ((hcv hGdd).mul hcc).sub
      ((continuousOn_const.mul (hcv hGd.continuous)).mul hac)
    have hX0 : ∀ z ∈ U, v z < -(3 * N) → X z = 0 := fun z _ hs => by
      simp [X, (hd0 hG0 _ hs).1, (hd0 hG0 _ hs).2]
    have hi1 : ∀ {p : (Fin 3 → ℂ) → ℝ}, ContinuousOn p U → IntegrableOn (fun z => p z * X z) U :=
      fun {p} hp => h.integrableOn (R := 3 * N) (hp.mul hXc) fun z hz hs => by
        rw [hX0 z hz hs, mul_zero]
    have hi2 : IntegrableOn (fun z => deriv (deriv H) (v z) * c z) U :=
      h.integrableOn (R := 3 * N) ((hcv hHdd).mul hcc) fun z hz hs => by
        rw [(hd0 hH0 _ hs).2, zero_mul]
    have hi3 : IntegrableOn (fun z => k * deriv H (v z) * a z) U :=
      h.integrableOn (R := 3 * N) ((continuousOn_const.mul (hcv hHd.continuous)).mul hac)
        fun z hz hs => by rw [(hd0 hH0 _ hs).1, mul_zero, zero_mul]
    have hi4 : IntegrableOn (fun z => G (v z) * a z) U :=
      h.integrableOn (R := 3 * N) ((hcv hGs.continuous).mul hac) fun z hz hs => by
        rw [hG0 _ hs.le, zero_mul]
    have hi5 : IntegrableOn (fun z => G (v z) * b z) U :=
      h.integrableOn (R := 3 * N) ((hcv hGs.continuous).mul hbc) fun z hz hs => by
        rw [hG0 _ hs.le, zero_mul]
    have hi6 : IntegrableOn (fun z => -v z * a z) U := by simpa [neg_mul] using hi.neg
    have hUm := h.isOpen.measurableSet
    have F1 : ∫ z in U, G (v z) * b z = (∫ z in U, G (v z) * a z) +
        ∫ z in U, (φ z - ψ z) * X z := by
      simp only [sub_mul]
      rw [integral_sub (hi1 hφc) (hi1 hψc)]
      linarith [E1, E2]
    have F2 : ∫ z in U, deriv (deriv H) (v z) * c z = ∫ z in U, k * deriv H (v z) * a z := by
      have e := E3.trans (integral_sub hi2 hi3)
      linarith
    have F3 : ∫ z in U, k * deriv H (v z) * a z ≤ ∫ z in U, k * C * a z :=
      setIntegral_mono_on hi3 (hai.const_mul _) hUm fun z hz =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (hpt z hz).2.2.2.2.1) hk) (ha0 z hz)
    have F4 : ∫ z in U, (φ z - ψ z) * X z ≤
        ∫ z in U, B * (deriv (deriv H) (v z) * c z + k * C * a z) := by
      refine setIntegral_mono_on (hi1 (hφc.sub hψc)) ((hi2.add (hai.const_mul _)).const_mul _) hUm
        fun z hz => ?_
      obtain ⟨-, -, -, e4, -, e6⟩ := hpt z hz
      refine (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul (hB z hz) ?_ (abs_nonneg _) hB0))
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (hc0 z hz)]
        exact mul_le_mul_of_nonneg_right e6 (hc0 z hz)
      · rw [abs_mul, abs_mul, abs_of_nonneg (ha0 z hz), abs_of_nonneg hk]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e4 hk) (ha0 z hz)
    rw [integral_const_mul, integral_add hi2 (hai.const_mul _), F2] at F4
    rw [integral_const_mul] at F3
    have F5 : ∫ z in U, G (v z) * a z ≤ ∫ z in U, -v z * a z :=
      setIntegral_mono_on hi4 hi6 hUm fun z hz =>
        mul_le_mul_of_nonneg_right (hpt z hz).2.1 (ha0 z hz)
    have hAm : MeasurableSet {z | z ∈ U ∧ -N ≤ v z} := (h.isCompact N).measurableSet
    have F6 : ∫ z in {z | z ∈ U ∧ -N ≤ v z}, ‖v z * b z‖ ≤ ∫ z in U, G (v z) * b z := by
      refine (setIntegral_mono_on (((hvc.mul hbc).norm.mono fun z hz => hz.1).integrableOn_compact
        (h.isCompact N)) (hi5.mono_set fun z hz => hz.1) hAm fun z hz => ?_).trans
        (setIntegral_mono_set hi5 ((ae_restrict_iff' hUm).2 (Eventually.of_forall fun z hz =>
          mul_nonneg (hpt z hz).1 (hb0 z hz))) (Eventually.of_forall fun z hz => hz.1))
      have hz1 := h.le_neg_one z hz.1
      rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hb0 z hz.1),
        abs_of_nonpos (by linarith)]
      exact mul_le_mul_of_nonneg_right ((hpt z hz.1).2.2.1 hz.2) (hb0 z hz.1)
    rw [integral_const_mul] at F4
    nlinarith [mul_le_mul_of_nonneg_left F3 hB0]
  have hcover : AECover (volume.restrict U) atTop fun n : ℕ => {z | z ∈ U ∧ -((n : ℝ) + 1) ≤ v z} :=
    ⟨(ae_restrict_iff' h.isOpen.measurableSet).2 (Eventually.of_forall fun z hz => by
      obtain ⟨n, hn⟩ := exists_nat_ge (-v z)
      filter_upwards [eventually_ge_atTop n] with m hm
      have : (n : ℝ) ≤ m := Nat.cast_le.2 hm
      exact ⟨hz, by linarith⟩), fun n => (h.isCompact _).measurableSet⟩
  refine hcover.integrable_of_integral_norm_bounded _ (fun n => ?_) (Eventually.of_forall fun n =>
    (le_of_eq ?_).trans (key (n + 1) (by positivity)))
  · exact (((hvc.mul hbc).mono fun z hz => hz.1).integrableOn_compact
      (h.isCompact _)).mono_measure Measure.restrict_le_self
  · rw [Measure.restrict_restrict (h.isCompact _).measurableSet]
    congr 2
    exact inter_eq_left.2 fun z hz => hz.1

end FurtherNotions.MongeAmpere

end
