/-
Bounded solutions of a Cauchy-Riemann equation with a large antilinear term on the plane.
-/
import Canon.Lemmas.Analysis.LaplacianDecay
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.UniformLimit
import Canon.Lemmas.SeibergWitten.PlaneVortex.Resolvent
import Canon.Lemmas.SeibergWitten.PlaneVortex.Uniqueness

/-!
# A massive equation on the plane

The operator `f ↦ ∂ₓ f + i ∂ᵧ f + r b f̄` with `b = 1` times its adjoint is `r² - Δ`. So it has an
inverse on the bounded functions whose size is at most a constant over `r`, and this remains true
when `b` is near one.

## Main results

* `FarFloer.Taubes.contDiffOn_of_tendstoUniformlyOn_plane`: uniform limits of solutions.
* `FarFloer.Taubes.norm_le_of_laplacian`: the maximum principle for bounded functions.
* `FarFloer.Taubes.exists_massive_solution`: bounded solutions.
-/

open Complex Filter InnerProductSpace Laplacian SchwartzMap SeibergWitten.PlaneVortex Set
open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace FarFloer.Taubes

/-- The operator on functions of two real variables and on the plane. -/
theorem cylinderOperator_plane {S : ℂ → ℂ →L[ℝ] ℂ} {u : ℂ → ℂ} {s t : ℝ}
    (hu : DifferentiableAt ℝ u (s + t * I)) :
    cylinderOperator (fun s t => S (s + t * I)) (fun s t => u (s + t * I)) s t =
      fderiv ℝ u (s + t * I) 1 + I * fderiv ℝ u (s + t * I) I + S (s + t * I) (u (s + t * I)) := by
  have h1 : HasDerivAt (fun s : ℝ => (s + t * I : ℂ)) 1 s :=
    (ofRealCLM.hasDerivAt.add_const _).congr_deriv (by simp)
  have h2 : HasDerivAt (fun t : ℝ => (s + t * I : ℂ)) I t :=
    ((ofRealCLM.hasDerivAt.mul_const I).const_add _).congr_deriv (by simp)
  have h3 : deriv (fun s : ℝ => u (s + t * I)) s = _ := (hu.hasFDerivAt.comp_hasDerivAt s h1).deriv
  have h4 : deriv (fun t : ℝ => u (s + t * I)) t = _ := (hu.hasFDerivAt.comp_hasDerivAt t h2).deriv
  rw [cylinderOperator, h3, h4]

/-- Uniform limits of solutions on an open set of the plane. -/
theorem contDiffOn_of_tendstoUniformlyOn_plane {Ω : Set ℂ} (hΩ : IsOpen Ω) {S : ℂ → ℂ →L[ℝ] ℂ}
    (hS : ContDiffOn ℝ ∞ S Ω) {f : ℕ → ℂ → ℂ} (hf : ∀ n, ContDiffOn ℝ ∞ (f n) Ω) {g h : ℂ → ℂ}
    (hg : TendstoUniformlyOn f g atTop Ω)
    (hh : TendstoUniformlyOn
      (fun n z => fderiv ℝ (f n) z 1 + I * fderiv ℝ (f n) z I + S z (f n z)) h atTop Ω)
    (hsm : ContDiffOn ℝ ∞ h Ω) :
    ContDiffOn ℝ ∞ g Ω ∧ ∀ z ∈ Ω, fderiv ℝ g z 1 + I * fderiv ℝ g z I + S z (g z) = h z := by
  let e : ℝ × ℝ → ℂ := fun q => q.1 + q.2 * I
  have he : ContDiff ℝ ∞ e := (ofRealCLM.contDiff.comp contDiff_fst).add
    ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  have hee (z : ℂ) : e (z.re, z.im) = z := re_add_im z
  have hd {u : ℂ → ℂ} (hu : ContDiffOn ℝ ∞ u Ω) (q : ℝ × ℝ) (hq : e q ∈ Ω) :=
    cylinderOperator_plane (S := S) ((hu.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp))
  have h1 := contDiffOn_of_tendstoUniformlyOn (hΩ.preimage he.continuous)
    (S := fun s t => S (s + t * I)) (hS.comp he.contDiffOn fun q hq => hq)
    (f := fun n s t => f n (s + t * I)) (fun n => (hf n).comp he.contDiffOn fun q hq => hq)
    (g := fun s t => g (s + t * I)) (h := fun s t => h (s + t * I)) (hg.comp e)
    ((hh.comp e).congr (Eventually.of_forall fun n q hq => (hd (hf n) q hq).symm))
    (hsm.comp he.contDiffOn fun q hq => hq)
  have h2 : ContDiffOn ℝ ∞ g Ω := (h1.1.comp
    (reCLM.contDiff.prodMk imCLM.contDiff).contDiffOn fun z hz => show e (z.re, z.im) ∈ Ω by
      rwa [hee]).congr fun z _ => congrArg g (hee z).symm
  refine ⟨h2, fun z hz => ?_⟩
  have h3 := (hd h2 (z.re, z.im) (by rwa [hee])).symm.trans
    (h1.2 (z.re, z.im) (show e (z.re, z.im) ∈ Ω by rwa [hee]))
  simpa only [re_add_im] using h3

/-- **Maximum principle** for bounded solutions of a massive equation. -/
theorem norm_le_of_laplacian {u : ℂ → ℂ} {m B F : ℝ} (hu : ContDiff ℝ 2 u) (hm : 0 < m)
    (hF : ∀ z, ‖u z‖ ≤ F) (hB : ∀ z, ‖Δ u z - m * u z‖ ≤ B) (z : ℂ) : m * ‖u z‖ ≤ B := by
  -- the real part of a multiple
  suffices h : ∀ c : ℂ, ‖c‖ = 1 → ∀ δ > 0, m * (c * u z).re ≤ B + δ * (m * ‖z‖ ^ 2 + 4) by
    have h1 (c : ℂ) (hc : ‖c‖ = 1) : m * (c * u z).re ≤ B := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have h2 : 0 < m * ‖z‖ ^ 2 + 4 := by positivity
      exact (h c hc (ε / (m * ‖z‖ ^ 2 + 4)) (by positivity)).trans_eq (by field_simp)
    by_cases hz : u z = 0
    · simpa [hz] using (norm_nonneg _).trans (hB z)
    · have h2 := h1 (conj (u z) / ‖u z‖) (by simp [hz])
      rwa [div_mul_eq_mul_div, conj_mul', sq, mul_div_assoc, div_self (by simpa using hz), mul_one,
        ofReal_re] at h2
  intro c hc δ hδ
  -- with a barrier it has a maximum
  let w : ℂ → ℝ := fun z => (c * u z).re - δ * ‖z‖ ^ 2
  have hw : ContDiff ℝ 2 w := (reCLM.contDiff.comp (contDiff_const.mul hu)).sub
    (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hre (v : ℂ) : |(c * v).re| ≤ ‖v‖ :=
    (abs_re_le_norm _).trans_eq (by rw [norm_mul, hc, one_mul])
  have h0 : Tendsto (fun z : ℂ => ‖z‖ ^ 2) (cocompact ℂ) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop
  have h1 (z : ℂ) : w z ≤ F + -(δ * ‖z‖ ^ 2) :=
    sub_le_sub_right ((le_abs_self _).trans ((hre _).trans (hF z))) _
  obtain ⟨z₀, hz₀⟩ := hw.continuous.exists_forall_ge (tendsto_atBot_mono h1
    (tendsto_atBot_add_const_left _ F (tendsto_neg_atTop_atBot.comp (h0.const_mul_atTop hδ))))
  have h2 := laplacian_nonpos_of_isLocalMax hw.contDiffAt (Eventually.of_forall hz₀)
  have h3 : Δ w z₀ = (c * Δ u z₀).re - δ * 4 := by
    have h4 : Δ (fun z => (c * u z).re) z₀ = (c * Δ u z₀).re :=
      hu.contDiffAt.laplacian_CLM_comp_left (l := reCLM.comp (ContinuousLinearMap.mul ℝ ℂ c))
    refine ((reCLM.contDiff.comp (contDiff_const.mul hu)).contDiffAt.laplacian_sub
      (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffAt).trans
        (congrArg₂ (· - ·) h4 ?_)
    exact (laplacian_smul δ (contDiff_norm_sq ℝ).contDiffAt).trans
      (congrArg (δ * ·) (laplacian_norm_sq_self z₀))
  have h4 := (neg_le_of_abs_le ((hre _).trans (hB z₀)))
  have h5 := mul_le_mul_of_nonneg_left (hz₀ z) hm.le
  have h6 : (c * (Δ u z₀ - m * u z₀)).re = (c * Δ u z₀).re - m * (c * u z₀).re := by
    rw [mul_sub, sub_re, mul_left_comm, re_ofReal_mul]
  have h7 : 0 ≤ m * (δ * ‖z₀‖ ^ 2) := by positivity
  simp only [w] at h5
  linarith

/-- The massive equation with constant coefficient. -/
private theorem exists_massive_one {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧
      (∀ z, fderiv ℝ f z 1 + I * fderiv ℝ f z I + conj (f z) = g z) ∧
      ∀ B : ℝ, (∀ z, ‖g z‖ ≤ B) → ∀ z, ‖f z‖ ≤ 13 * B := by
  obtain ⟨u, hu⟩ := exists_smul_sub_laplacian_eq one_pos (-(hc.toSchwartzMap hg))
  have hus : ContDiff ℝ ∞ u := u.smooth'
  have hu2 : ContDiff ℝ 2 u := contDiff_infty.1 hus 2
  have hu' (z : ℂ) : Δ (u : ℂ → ℂ) z = u z + g z := by
    have h1 : (1 : ℝ) • u z - (Δ u) z = -g z := DFunLike.congr_fun hu z
    rw [← laplacian_apply, ← sub_eq_iff_eq_add', ← neg_sub, ← one_smul ℝ (u z), h1, neg_neg]
  have hw := contDiff_wirtinger hus
  have hcu : ContDiff ℝ ∞ fun z => conj (u z) := conjCLE.contDiff.comp hus
  refine ⟨fun z => 2 * wirtinger u z + -1 * conj (u z),
    (contDiff_const.mul hw.1).add (contDiff_const.mul hcu), fun z => ?_, fun B hB z => ?_⟩
  · have hd {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) := hf.differentiable (by simp) z
    have h1 := (wirtinger_add ((hd hw.1).const_mul 2) ((hd hcu).const_mul (-1))).2
    rw [(wirtinger_const_mul 2 (hd hw.1)).2, (wirtinger_const_mul (-1) (hd hcu)).2,
      (wirtinger_conj (hd hus)).2, wirtingerBar] at h1
    have h2 := laplacian_eq_wirtinger (f := u) (z := z) hu2.contDiffAt
    simp only [map_add, map_mul, map_neg, map_one, Complex.conj_ofNat, conj_conj]
    rw [hu'] at h2
    linear_combination 2 * h1 - h2
  · have h1 (w : ℂ) : ‖u w‖ ≤ B := by
      simpa using norm_le_of_laplacian (m := 1) hu2 one_pos (u.norm_le_seminorm ℝ)
        (fun z => by rw [hu', ofReal_one, one_mul, add_sub_cancel_left]; exact hB z) w
    have h2 := LaplacianDecay.norm_fderiv_le (z := z) (N := 2 * B) hu2 (fun w _ => h1 w)
      fun w _ => by
        rw [hu']
        linarith [norm_add_le (u w) (g w), h1 w, hB w]
    have h3 : ‖2 * wirtinger u z‖ ≤ 12 * B := by
      rw [wirtinger, mul_div_cancel₀ _ two_ne_zero]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul]
      have h4 := (fderiv ℝ u z).le_of_opNorm_le h2 1
      have h5 := (fderiv ℝ u z).le_of_opNorm_le h2 I
      rw [norm_one] at h4
      rw [norm_I] at h5
      linarith
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul (-1), norm_neg, norm_one, one_mul, norm_conj]
    linarith [h1 z]

/-- The massive equation with a coefficient near one. -/
private theorem exists_massive_near_one {b g : ℂ → ℂ} (hb : ContDiff ℝ ∞ b)
    (hb1 : HasCompactSupport fun z => b z - 1) (hb2 : ∀ z, ‖b z - 1‖ ≤ 26⁻¹)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧
      (∀ z, fderiv ℝ f z 1 + I * fderiv ℝ f z I + b z * conj (f z) = g z) ∧
      ∀ B : ℝ, (∀ z, ‖g z‖ ≤ B) → ∀ z, ‖f z‖ ≤ 26 * B := by
  choose! R hR1 hR2 hR3 using fun (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g ∧ HasCompactSupport g) =>
    exists_massive_one hg.1 hg.2
  let G : ℕ → ℂ → ℂ := fun n => Nat.rec g (fun _ G z => -((b z - 1) * conj (R G z))) n
  have hG (n : ℕ) : ContDiff ℝ ∞ (G n) ∧ HasCompactSupport (G n) := by
    induction n with
    | zero => exact ⟨hg, hc⟩
    | succ n ih =>
      exact ⟨((hb.sub contDiff_const).mul (conjCLE.contDiff.comp (hR1 _ ih))).neg,
        hb1.mul_right.neg⟩
  have hGB {B : ℝ} (hB : ∀ z, ‖g z‖ ≤ B) (n : ℕ) (z : ℂ) : ‖G n z‖ ≤ B * (1 / 2) ^ n := by
    induction n generalizing z with
    | zero => exact (hB z).trans_eq (by rw [pow_zero, mul_one])
    | succ n ih =>
      change ‖-((b z - 1) * conj (R (G n) z))‖ ≤ _
      rw [norm_neg, norm_mul, norm_conj, pow_succ]
      have h1 := mul_le_mul (hb2 z) (hR3 _ (hG n) _ ih z) (norm_nonneg _) (by norm_num)
      linarith
  have hRB {B : ℝ} (hB : ∀ z, ‖g z‖ ≤ B) (n : ℕ) (z : ℂ) : ‖R (G n) z‖ ≤ 13 * B * (1 / 2) ^ n :=
    (hR3 _ (hG n) _ (hGB hB n) z).trans_eq (mul_assoc _ _ _).symm
  -- the equation of the partial sums
  have hF (N : ℕ) : ContDiff ℝ ∞ fun z => ∑ n ∈ Finset.range N, R (G n) z :=
    ContDiff.sum fun n _ => hR1 _ (hG n)
  have hFe (N : ℕ) (z : ℂ) : fderiv ℝ (fun z => ∑ n ∈ Finset.range N, R (G n) z) z 1 +
      I * fderiv ℝ (fun z => ∑ n ∈ Finset.range N, R (G n) z) z I +
        b z * conj (∑ n ∈ Finset.range N, R (G n) z) = g z - G N z := by
    induction N with
    | zero => simp [show G 0 z = g z from rfl]
    | succ N ih =>
      have h1 : fderiv ℝ (fun z => ∑ n ∈ Finset.range (N + 1), R (G n) z) z =
          fderiv ℝ (fun z => ∑ n ∈ Finset.range N, R (G n) z) z + fderiv ℝ (R (G N)) z := by
        simp only [Finset.sum_range_succ]
        exact fderiv_fun_add ((hF N).differentiable (by simp) z)
          ((hR1 _ (hG N)).differentiable (by simp) z)
      have h2 := hR2 _ (hG N) z
      have h3 : G (N + 1) z = -((b z - 1) * conj (R (G N) z)) := rfl
      rw [h1, Finset.sum_range_succ, map_add, h3, add_apply, add_apply]
      linear_combination ih + h2
  obtain ⟨B, hB⟩ := hg.continuous.bounded_above_of_compact_support hc
  have hs : Summable fun n : ℕ => 13 * B * (1 / 2 : ℝ) ^ n := summable_geometric_two.mul_left _
  have h0 : TendstoUniformlyOn (fun N z => g z - G N z) g atTop univ := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    have h2 : Tendsto (fun n : ℕ => B * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul B
    filter_upwards [h2.eventually_lt_const hε] with N hN z _
    rw [dist_eq_norm, sub_sub_cancel]
    exact (hGB hB N z).trans_lt hN
  have h1 := contDiffOn_of_tendstoUniformlyOn_plane isOpen_univ
    (S := fun z => b z • (conjCLE : ℂ →L[ℝ] ℂ)) (hb.smul contDiff_const).contDiffOn
    (fun N => (hF N).contDiffOn) (tendstoUniformly_tsum_nat hs (hRB hB)).tendstoUniformlyOn
    (h0.congr (Eventually.of_forall fun N z _ => (hFe N z).symm)) hg.contDiffOn
  refine ⟨_, contDiffOn_univ.1 h1.1, fun z => h1.2 z (mem_univ z), fun B' hB' z => ?_⟩
  refine (tsum_of_norm_bounded (hasSum_geometric_two.mul_left (13 * B'))
    fun n => hRB hB' n z).trans_eq (by ring)

/-- **The massive equation on the plane** has bounded solutions. Their size is at most a constant
times that of the right side over the mass. -/
theorem exists_massive_solution : ∃ ε C : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → ∀ b : ℂ → ℂ,
    ContDiff ℝ ∞ b → (HasCompactSupport fun z => b z - 1) → (∀ z, ‖b z - 1‖ ≤ ε) →
      ∀ g : ℂ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g → ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧
        (∀ z, fderiv ℝ f z 1 + I * fderiv ℝ f z I + r * b z * conj (f z) = g z) ∧
        ∀ B : ℝ, (∀ z, ‖g z‖ ≤ B) → ∀ z, r * ‖f z‖ ≤ C * B := by
  refine ⟨26⁻¹, 26, by norm_num, fun r hr b hb hb1 hb2 g hg hc => ?_⟩
  have hr' : r⁻¹ ≠ 0 := inv_ne_zero hr.ne'
  have hs (c : ℝ) : ContDiff ℝ ∞ fun z : ℂ => c • z := contDiff_const_smul c
  obtain ⟨f, hf, hf1, hf2⟩ := exists_massive_near_one (b := fun z => b (r⁻¹ • z))
    (g := fun z => r⁻¹ • g (r⁻¹ • z)) (hb.comp (hs _))
    (hb1.comp_homeomorph (Homeomorph.smulOfNeZero r⁻¹ hr')) (fun z => hb2 _)
    ((hg.comp (hs _)).const_smul _)
    ((hc.comp_homeomorph (Homeomorph.smulOfNeZero r⁻¹ hr')).smul_left (f := fun _ => r⁻¹))
  refine ⟨fun z => f (r • z), hf.comp (hs r), fun z => ?_, fun B hB z => ?_⟩
  · have h1 := hf1 (r • z)
    have h2 : fderiv ℝ (fun z => f (r • z)) z = r • fderiv ℝ f (r • z) := fderiv_comp_smul r
    rw [inv_smul_smul₀ hr.ne', real_smul] at h1
    rw [h2, smul_apply, smul_apply]
    simp only [real_smul] at h1 ⊢
    have h3 : (r : ℂ) * (r⁻¹ : ℝ) = 1 := by rw [← ofReal_mul, mul_inv_cancel₀ hr.ne', ofReal_one]
    linear_combination r * h1 + g z * h3
  · have h1 := hf2 (r⁻¹ * B) (fun z => by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hr).le]
      exact mul_le_mul_of_nonneg_left (hB _) (inv_pos.2 hr).le) (r • z)
    refine (mul_le_mul_of_nonneg_left h1 hr.le).trans_eq ?_
    field_simp

end FarFloer.Taubes
