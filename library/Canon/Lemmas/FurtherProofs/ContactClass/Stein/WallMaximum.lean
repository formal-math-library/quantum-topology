/-
Nearly holomorphic functions on a Stein domain have no maximum of `ρ` on their fibres.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.FibreMaximum
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Jets

/-!
# Maxima on the fibres of nearly holomorphic functions

A strictly plurisubharmonic function has no local maximum on a fibre of a function that differs from
a holomorphic one by a small remainder, where the derivative of the function is not too small.

## Main results

* `FurtherProofs.ContactClass.Stein.not_isLocalMaxOn_fibre_add`: the second order test for the sum
  of a holomorphic function and a small remainder.
* `FurtherProofs.ContactClass.Stein.exists_not_isLocalMaxOn_of_hasGauge`: the same for functions
  on a Stein domain in their local form.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter ContactOpenBook

noncomputable section

namespace FurtherProofs.ContactClass.Stein

/-- A quadratic form is Lipschitz on bounded sets. -/
theorem norm_apply_self_sub_le {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (Q : E →L[ℝ] E →L[ℝ] W) (v w : E) :
    ‖Q v v - Q w w‖ ≤ ‖Q‖ * ‖v - w‖ * (‖v‖ + ‖w‖) := by
  have h : Q v v - Q w w = Q (v - w) v + Q w (v - w) := by
    simp only [map_sub, sub_apply]
    abel
  rw [h, mul_add, mul_right_comm _ _ ‖w‖]
  exact (norm_add_le _ _).trans (add_le_add (Q.le_opNorm₂ _ _) (Q.le_opNorm₂ _ _))

/-- **The second order test for nearly holomorphic functions.**  The function `G + E` with `G`
holomorphic and `E` small is regular at `b`, and a strictly plurisubharmonic function `r` has no
local maximum at `b` on its fibre, if the derivative along some vector is not too small. -/
theorem not_isLocalMaxOn_fibre_add {r : ℂ × ℂ → ℝ} {G E : ℂ × ℂ → ℂ} {b v₀ : ℂ × ℂ}
    {B K κ η s l : ℝ} (hr : ContDiffAt ℝ 2 r b) (hG : ContDiffAt ℂ 2 G b) (hE : ContDiffAt ℝ 2 E b)
    (hl : ∀ v : ℂ × ℂ, 2 * l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ r) b v v +
      fderiv ℝ (fderiv ℝ r) b (Complex.I • v) (Complex.I • v))
    (hr1 : ‖fderiv ℝ r b‖ ≤ B) (hr2 : ‖fderiv ℝ (fderiv ℝ r) b‖ ≤ B)
    (hG2 : ‖fderiv ℝ (fderiv ℝ G) b‖ ≤ K) (hE1 : ‖fderiv ℝ E b‖ ≤ η)
    (hE2 : ‖fderiv ℝ (fderiv ℝ E) b‖ ≤ κ) (hv₀ : ‖v₀‖ ≤ 1) (hs0 : 0 < s)
    (hs : s ≤ ‖fderiv ℝ (fun z => G z + E z) b v₀‖) (hηs : 4 * η ≤ s)
    (hsmall : 2 * B / s * (3 * K * (4 * η / s) + 5 * κ) + 3 * B * (4 * η / s) < 2 * l) :
    Function.Surjective (fderiv ℝ (fun z => G z + E z) b) ∧
      ¬IsLocalMaxOn r ((fun z => G z + E z) ⁻¹' {G b + E b}) b := by
  have hGr : ContDiffAt ℝ 2 G b := hG.restrict_scalars ℝ
  have hf : ContDiffAt ℝ 2 (fun z => G z + E z) b := hGr.add hE
  set L := fderiv ℝ (fun z => G z + E z) b with hL
  have hLv : ∀ v, L v = fderiv ℂ G b v + fderiv ℝ E b v := fun v => by
    rw [hL, fderiv_fun_add (hGr.differentiableAt two_ne_zero) (hE.differentiableAt two_ne_zero),
      ((hG.differentiableAt two_ne_zero).hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl
  have hη : 0 ≤ η := (norm_nonneg _).trans hE1
  have hB : 0 ≤ B := (norm_nonneg _).trans hr1
  have hK : 0 ≤ K := (norm_nonneg (fderiv ℝ (fderiv ℝ G) b)).trans hG2
  have hκ : 0 ≤ κ := (norm_nonneg (fderiv ℝ (fderiv ℝ E) b)).trans hE2
  have hlin : ∀ (c : ℂ) (v : ℂ × ℂ), ‖L (c • v) - c * L v‖ ≤ 2 * η * (‖c‖ * ‖v‖) := fun c v => by
    have h1 : L (c • v) - c * L v = fderiv ℝ E b (c • v) - c * fderiv ℝ E b v := by
      rw [hLv, hLv, map_smul, smul_eq_mul]
      ring
    have h2 : ‖fderiv ℝ E b (c • v)‖ ≤ η * (‖c‖ * ‖v‖) := by
      rw [← norm_smul]
      exact (fderiv ℝ E b).le_of_opNorm_le hE1 _
    have h3 : ‖c * fderiv ℝ E b v‖ ≤ η * (‖c‖ * ‖v‖) := by
      rw [norm_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((fderiv ℝ E b).le_of_opNorm_le hE1 _) (norm_nonneg _)
    rw [h1]
    exact (norm_sub_le _ _).trans (by linarith)
  have hlow : ∀ c : ℂ, s / 2 * ‖c‖ ≤ ‖L (c • v₀)‖ := fun c => by
    have h1 := hlin c v₀
    have h2 : 2 * η * (‖c‖ * ‖v₀‖) ≤ s / 2 * ‖c‖ := by
      calc 2 * η * (‖c‖ * ‖v₀‖) ≤ s / 2 * (‖c‖ * 1) := by gcongr; linarith
        _ = _ := by rw [mul_one]
    have h3 : s * ‖c‖ ≤ ‖c * L v₀‖ := by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    have h4 := norm_sub_norm_le (c * L v₀) (L (c • v₀))
    rw [norm_sub_rev] at h4
    linarith
  have hsolve : ∀ w : ℂ, ∃ c : ℂ, L (c • v₀) = w ∧ ‖c‖ ≤ 2 / s * ‖w‖ := fun w => by
    let T : ℂ →ₗ[ℝ] ℂ :=
      L.toLinearMap ∘ₗ (LinearMap.toSpanSingleton ℂ (ℂ × ℂ) v₀).restrictScalars ℝ
    have hT : Function.Injective T := by
      refine (injective_iff_map_eq_zero T).2 fun c hc => ?_
      have h1 := hlow c
      rw [show L (c • v₀) = 0 from hc, norm_zero] at h1
      exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 (by positivity))
    obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.1 hT w
    have hc : L (c • v₀) = w := hc
    refine ⟨c, hc, ?_⟩
    have h1 := hlow c
    rw [hc] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hs0]
    linarith
  have hsurj : Function.Surjective L := fun w => by
    obtain ⟨c, hc, -⟩ := hsolve w
    exact ⟨_, hc⟩
  refine ⟨hsurj, ?_⟩
  obtain ⟨a, ha, ha1⟩ : ∃ a, L a = 0 ∧ ‖a‖ = 1 := by
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := L.toLinearMap) (by simp))
    refine ⟨‖a‖⁻¹ • a, ?_, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by simpa)]⟩
    rw [map_smul, show L a = 0 from ha, smul_zero]
  obtain ⟨c, hc, hcn⟩ := hsolve (L (Complex.I • a))
  have hcδ : ‖c‖ ≤ 4 * η / s := by
    have h1 := hlin Complex.I a
    rw [ha, mul_zero, sub_zero, Complex.norm_I, ha1, one_mul, mul_one] at h1
    refine hcn.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_))
    ring
  set δ := 4 * η / s with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := (div_le_one hs0).2 hηs
  set b' := Complex.I • a - c • v₀ with hb'
  have hIa : ‖Complex.I • a‖ = 1 := by rw [norm_smul, Complex.norm_I, ha1, one_mul]
  have hdiff : ‖b' - Complex.I • a‖ ≤ δ := by
    rw [hb', sub_sub_cancel_left, norm_neg, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv₀).trans hcδ
  have hb'n : ‖b'‖ ≤ 1 + δ := by
    have := norm_le_norm_add_norm_sub' b' (Complex.I • a)
    linarith
  have hquad : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      (Q : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] W) {q : ℝ}, ‖Q‖ ≤ q →
      ‖Q b' b' - Q (Complex.I • a) (Complex.I • a)‖ ≤ 3 * q * δ := fun {W} _ _ Q {q} hq => by
    have hq0 : 0 ≤ q := (norm_nonneg Q).trans hq
    refine (norm_apply_self_sub_le Q _ _).trans ?_
    calc ‖Q‖ * ‖b' - Complex.I • a‖ * (‖b'‖ + ‖Complex.I • a‖) ≤ q * δ * 3 := by
          gcongr
          linarith
      _ = _ := by ring
  refine not_isLocalMaxOn_fibre hr hf hsurj (a := a) (b := b') ha (by
    rw [hb', map_sub, hc, sub_self]) fun m hm => ?_
  have hmn : ∀ w, |m w| ≤ 2 * B / s * ‖w‖ := fun w => by
    obtain ⟨c, hc, hcw⟩ := hsolve w
    have h1 : m w = fderiv ℝ r b (c • v₀) := by rw [hm, ContinuousLinearMap.comp_apply, hc]
    rw [h1, ← Real.norm_eq_abs]
    refine ((fderiv ℝ r b).le_of_opNorm_le hr1 _).trans ?_
    rw [norm_smul]
    calc B * (‖c‖ * ‖v₀‖) ≤ B * (2 / s * ‖w‖ * 1) := by gcongr
      _ = _ := by ring
  have hsum : ∀ v w, fderiv ℝ (fderiv ℝ fun z => G z + E z) b v w =
      fderiv ℝ (fderiv ℝ G) b v w + fderiv ℝ (fderiv ℝ E) b v w := fun v w => by
    have h1 : (fderiv ℝ fun z => G z + E z) =ᶠ[𝓝 b] fun z => fderiv ℝ G z + fderiv ℝ E z := by
      filter_upwards [hGr.eventually (by simp), hE.eventually (by simp)] with z h1 h2
      exact fderiv_fun_add (h1.differentiableAt two_ne_zero) (h2.differentiableAt two_ne_zero)
    rw [h1.fderiv_eq, fderiv_fun_add
      ((hGr.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
      ((hE.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)]
    rfl
  have hG0 := fderiv_fderiv_add_fderiv_fderiv_smul_I hG a
  have htot : ‖fderiv ℝ (fderiv ℝ fun z => G z + E z) b a a +
      fderiv ℝ (fderiv ℝ fun z => G z + E z) b b' b'‖ ≤ 3 * K * δ + 5 * κ := by
    have h1 : fderiv ℝ (fderiv ℝ fun z => G z + E z) b a a +
        fderiv ℝ (fderiv ℝ fun z => G z + E z) b b' b' =
        (fderiv ℝ (fderiv ℝ G) b b' b' -
          fderiv ℝ (fderiv ℝ G) b (Complex.I • a) (Complex.I • a)) +
        (fderiv ℝ (fderiv ℝ E) b a a + fderiv ℝ (fderiv ℝ E) b b' b') := by
      rw [hsum, hsum]
      linear_combination hG0
    have h2 : ‖fderiv ℝ (fderiv ℝ E) b a a‖ ≤ κ := by
      refine ((fderiv ℝ (fderiv ℝ E) b).le_opNorm₂ a a).trans ?_
      rw [ha1, mul_one, mul_one]
      exact hE2
    have h3 : ‖fderiv ℝ (fderiv ℝ E) b b' b'‖ ≤ 4 * κ := by
      refine ((fderiv ℝ (fderiv ℝ E) b).le_opNorm₂ b' b').trans ?_
      calc ‖fderiv ℝ (fderiv ℝ E) b‖ * ‖b'‖ * ‖b'‖ ≤ κ * 2 * 2 := by gcongr <;> linarith
        _ = _ := by ring
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add (hquad _ hG2) ((norm_add_le _ _).trans ?_))
    linarith
  have h1 := (le_abs_self _).trans ((hmn _).trans
    (mul_le_mul_of_nonneg_left htot (by positivity)))
  have h2 := (abs_le.1 ((Real.norm_eq_abs _).symm.le.trans (hquad _ hr2))).1
  have h3 := hl a
  rw [ha1, one_pow, mul_one] at h3
  linarith

/-- A bound at a scale is a bound at each finer scale. -/
theorem isScaledBound_of_le {k k' B : ℝ} {U : Set (ℂ × ℂ)} {f : ℂ × ℂ → ℂ}
    (hf : IsScaledBound k B U f) (hk : k ≤ k') : IsScaledBound k' B U f :=
  ⟨hf.contDiffOn, fun y hy j hj => (hf.bound y hy j hj).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hk) j)
      ((norm_nonneg _).trans (hf.norm_le hy)))⟩

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {ρ : V → ℝ} {c : ℝ}
  {A : PotentialAtlas ρ c}

/-- A smooth function in a chart. -/
theorem contDiffAt_comp_chart_symm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : V → W}
    (hF : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, W) ∞ F) (i : Fin A.card) {b : ℂ × ℂ}
    (hb : b ∈ (A.chart i).target) : ContDiffAt ℝ ∞ (F ∘ (A.chart i).symm) b :=
  ContMDiffAt.contDiffAt (hF.contMDiffAt.comp b ((contMDiffOn_symm_of_mem_maximalAtlas
    (mem_maximalAtlas_real (A.mem_maximalAtlas i))).contMDiffAt
      ((A.chart i).open_target.mem_nhds hb)))

/-- The size of the peak function at its point. -/
theorem norm_peak_self (i : Fin A.card) (k : ℝ) (b : ℂ × ℂ) :
    ‖peak k (A.convexPart i) (A.pot i) b b‖ = Real.exp (k / 2 * ρ ((A.chart i).symm b)) := by
  rw [norm_peak, remainder, PotentialAtlas.convexPart]
  congr 1
  simp

/-- A strictly plurisubharmonic function in a chart with a potential. -/
theorem le_hessian_add_hessian (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) (i : Fin A.card)
    {b : ℂ × ℂ} (hb : b ∈ closedBall (0 : ℂ × ℂ) 4) (v : ℂ × ℂ) : 2 * A.bound⁻¹ * ‖v‖ ^ 2 ≤
      fderiv ℝ (fderiv ℝ (ρ ∘ (A.chart i).symm)) b v v +
        fderiv ℝ (fderiv ℝ (ρ ∘ (A.chart i).symm)) b (Complex.I • v) (Complex.I • v) := by
  have hh : ContDiffAt ℂ 2 (A.pot i) b := ((StableMappingClass.Moduli.contDiffOn_of_differentiableOn
    isOpen_univ (A.differentiable_pot i).differentiableOn).contDiffAt univ_mem).of_le
      ENat.LEInfty.out
  have hr : ContDiffAt ℝ 2 (ρ ∘ (A.chart i).symm) b :=
    (contDiffAt_comp_chart_symm hρ i (A.subset_target i hb)).of_le ENat.LEInfty.out
  have h1 : ∀ w : ℂ × ℂ, A.bound⁻¹ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (ρ ∘ (A.chart i).symm)) b w w -
      ((2 : ℝ) • Complex.reCLM) (fderiv ℝ (fderiv ℝ (A.pot i)) b w w) := fun w => by
    rw [← fderiv_fderiv_sub_comp_apply hr (hh.restrict_scalars ℝ)]
    exact A.le_hessian i b hb w
  have h2 := h1 (Complex.I • v)
  rw [norm_smul, Complex.norm_I, one_mul] at h2
  have h3 := congrArg ((2 : ℝ) • Complex.reCLM) (fderiv_fderiv_add_fderiv_fderiv_smul_I hh v)
  rw [map_add, map_zero] at h3
  linarith [h1 v]

section Smooth

variable (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ)
include hρ

/-- The peak function near its point. -/
theorem norm_peak_le (i : Fin A.card) {R : ℝ} (hR : 1 ≤ R) {b z : ℂ × ℂ} (hb : ‖b‖ ≤ 1)
    (hz : ‖z - b‖ ≤ 1 / R ^ 2) : ‖peak (R ^ 2) (A.convexPart i) (A.pot i) b z‖ ≤
      Real.exp A.bound * ‖peak (R ^ 2) (A.convexPart i) (A.pot i) b b‖ := by
  have hB := A.one_le_bound
  have h1 : 1 / R ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ hR)
  have hz4 : z ∈ closedBall (0 : ℂ × ℂ) 4 := by
    have := norm_le_norm_add_norm_sub' z b
    exact mem_closedBall_zero_iff.2 (by linarith)
  have hb4 : b ∈ closedBall (0 : ℂ × ℂ) 4 := mem_closedBall_zero_iff.2 (hb.trans (by norm_num))
  have h2 := (convex_closedBall (0 : ℂ × ℂ) 4).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun w hw => (contDiffAt_comp_chart_symm hρ i (A.subset_target i hw)).differentiableAt
      (by simp)) (fun w hw => (A.norm_fderiv_le i w hw).1) hb4 hz4
  have h3 := (remainder_convexPart_mem_Icc hρ i hb4 hz4).1
  have h4 : 0 ≤ A.bound⁻¹ / 2 * ‖z - b‖ ^ 2 := by positivity
  have h5 : 2 * (A.pot i z).re + A.convexPart i z = ρ ((A.chart i).symm z) := by
    rw [PotentialAtlas.convexPart]
    exact add_sub_cancel _ _
  rw [norm_peak_self, norm_peak, ← Real.exp_add, Real.exp_le_exp, h5]
  have h6 : ρ ((A.chart i).symm z) - ρ ((A.chart i).symm b) ≤ A.bound * (1 / R ^ 2) :=
    (Real.le_norm_self _).trans (h2.trans (by gcongr))
  calc R ^ 2 / 2 * (ρ ((A.chart i).symm z) - remainder (A.convexPart i) b z)
      ≤ R ^ 2 / 2 * (ρ ((A.chart i).symm b) + A.bound * (1 / R ^ 2)) := by gcongr; linarith
    _ = A.bound / 2 + R ^ 2 / 2 * ρ ((A.chart i).symm b) := by field_simp; exact add_comm _ _
    _ ≤ _ := add_le_add (half_le_self (zero_le_one.trans hB)) le_rfl

variable (A) in
/-- **No maximum on the fibres near the walls.**  A function that is nearly holomorphic near a
point, with a derivative that is not too small, is regular there and `ρ` has no local maximum on its
fibre. -/
theorem exists_not_isLocalMaxOn_of_hasGauge :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {R M ε θ : ℝ}, C ≤ R → 1 ≤ M → 0 ≤ ε → 0 < θ → θ ≤ 1 →
      C * (R ^ 4 * M * ε) ≤ θ ^ 2 → ∀ {F : V → ℂ}, ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ F →
      ∀ (i : Fin A.card) {x : V}, x ∈ (A.chart i).source → ‖A.chart i x‖ ≤ 1 →
      HasGauge A R M ε i (A.chart i x) F →
      θ ≤ ‖![jet A R i (A.chart i x) F 0 (1, 0), jet A R i (A.chart i x) F 0 (0, 1)]‖ →
      Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x) ∧
        ¬IsLocalMaxOn ρ (F ⁻¹' {F x}) x := by
  have hB := A.one_le_bound
  set B := A.bound with hBdef
  set E₀ := Real.exp B with hE₀
  have hE1 : 1 ≤ E₀ := Real.one_le_exp (zero_le_one.trans hB)
  have hBE : 1 ≤ B ^ 2 * E₀ ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ hE1)
  refine ⟨26000 * (B ^ 2 * E₀ ^ 2), hBE.trans
      (le_mul_of_one_le_left (zero_le_one.trans hBE) (by norm_num)), ?_⟩
  intro R M ε θ hR hM hε hθ hθ1 hq F hF i x hx hx1 ⟨g, e, hg, hgM, heε, hFg⟩ hjet
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := (mul_pos (by norm_num) (zero_lt_one.trans_le hBE)).trans_le hR
  set b := A.chart i x with hb
  have hbt : b ∈ (A.chart i).target := (A.chart i).map_source hx
  have hbx : (A.chart i).symm b = x := (A.chart i).left_inv hx
  have hb4 : b ∈ closedBall (0 : ℂ × ℂ) 4 := mem_closedBall_zero_iff.2 (hx1.trans (by norm_num))
  set p := peak (R ^ 2) (A.convexPart i) (A.pot i) b b with hp
  have hp0 : p ≠ 0 := Complex.exp_ne_zero _
  have hpn : ‖p‖ = Real.exp (R ^ 2 / 2 * ρ ((A.chart i).symm b)) := norm_peak_self i _ _
  set P : ℂ × ℂ → ℂ := fun z => p⁻¹ * peak (R ^ 2) (A.convexPart i) (A.pot i) b z with hP
  have hPd : Differentiable ℂ P := (differentiable_peak (A.differentiable_pot i) _).const_mul _
  set U := ball b (1 / (2 * R ^ 2)) with hU
  have hbU : b ∈ U := mem_ball_self (by positivity)
  have hUR : U ⊆ ball b (1 / R) := ball_subset_ball (by
    gcongr
    nlinarith)
  have hscale : (2 / (1 / (2 * R ^ 2))) ^ 2 = (4 * R ^ 2) ^ 2 := by
    field_simp
    norm_num
  have hPs : IsScaledBound ((4 * R ^ 2) ^ 2) E₀ U P := by
    rw [← hscale]
    refine isScaledBound_of_differentiableOn (O := ball b (1 / R ^ 2)) isOpen_ball
      hPd.differentiableOn (by positivity) (fun y hy => closedBall_subset_ball' ?_) fun y hy => ?_
    · have := mem_ball.1 hy
      calc 1 / (2 * R ^ 2) + dist y b < 1 / (2 * R ^ 2) + 1 / (2 * R ^ 2) := by gcongr
        _ = 1 / R ^ 2 := by field_simp; norm_num
    · rw [hP, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hp0), mul_comm]
      exact norm_peak_le hρ i hR1 hx1 (mem_ball_iff_norm.1 hy).le
  have hk : R ^ 2 ≤ (4 * R ^ 2) ^ 2 := by nlinarith [sq_nonneg (R ^ 2), one_le_pow₀ hR1 (n := 2)]
  have hGs := hPs.mul isOpen_ball ((isScaledBound_of_le hgM hk).mono_set hUR)
  have hEs := hPs.mul isOpen_ball ((isScaledBound_of_le heε hk).mono_set hUR)
  have hsqrt : √((4 * R ^ 2) ^ 2) = 4 * R ^ 2 := Real.sqrt_sq (by positivity)
  have hG : ContDiffAt ℂ 2 (fun z => P z * g z) b :=
    ((StableMappingClass.Moduli.contDiffOn_of_differentiableOn isOpen_ball
      (hPd.differentiableOn.mul (hg.mono hUR))).contDiffAt (isOpen_ball.mem_nhds hbU)).of_le
        ENat.LEInfty.out
  have hE : ContDiffAt ℝ 2 (fun z => P z * e z) b :=
    (hEs.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hbU)).of_le ENat.LEInfty.out
  have hFU : ∀ z ∈ U, F ((A.chart i).symm z) = p * (P z * g z + P z * e z) := fun z hz => by
    rw [hFg z (hUR hz), hP]
    field_simp
  have hFb : F ∘ (A.chart i).symm =ᶠ[𝓝 b] fun z => p * (P z * g z + P z * e z) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hbU) hFU
  have hd : DifferentiableAt ℝ (fun z => P z * g z + P z * e z) b :=
    ((hG.restrict_scalars ℝ).add hE).differentiableAt two_ne_zero
  have hFd : fderiv ℝ (F ∘ (A.chart i).symm) b =
      p • fderiv ℝ (fun z => P z * g z + P z * e z) b := by
    rw [hFb.fderiv_eq, fderiv_const_mul hd]
  have hjn : ∀ v, ‖jet A R i b F 0 v‖ = R⁻¹ * ‖fderiv ℝ (fun z => P z * g z + P z * e z) b v‖ :=
    fun v => by
      rw [jet, hFd, zero_mul, zero_add, smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hpn, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg hR0.le]
      have := Real.exp_ne_zero (R ^ 2 / 2 * ρ ((A.chart i).symm b))
      rw [Real.exp_neg]
      field_simp
  obtain ⟨v₀, hv₀, hs⟩ : ∃ v₀ : ℂ × ℂ, ‖v₀‖ ≤ 1 ∧
      R * θ ≤ ‖fderiv ℝ (fun z => P z * g z + P z * e z) b v₀‖ := by
    by_contra! h
    have h1 : ∀ v₀ : ℂ × ℂ, ‖v₀‖ ≤ 1 → ‖jet A R i b F 0 v₀‖ < θ := fun v₀ hv => by
      rw [hjn, inv_mul_lt_iff₀ hR0]
      exact h v₀ hv
    refine hjet.not_gt ((pi_norm_lt_iff hθ).2 fun j => ?_)
    fin_cases j
    · exact h1 _ (by simp [Prod.norm_def])
    · exact h1 _ (by simp [Prod.norm_def])
  have hpow : ∀ n ≤ 4, R ^ n * ε ≤ R ^ 4 * M * ε := fun n hn => by
    refine mul_le_mul_of_nonneg_right ?_ hε
    calc R ^ n = R ^ n * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hR1 hn) hM zero_le_one (by positivity)
  have hEB : E₀ ≤ B ^ 2 * E₀ ^ 2 := by nlinarith [one_le_pow₀ hB (n := 2)]
  have hq0 : 0 ≤ R ^ 4 * M * ε := by positivity
  have hη : 4 * (4 * E₀ * ε * √((4 * R ^ 2) ^ 2)) ≤ R * θ := by
    rw [hsqrt]
    calc 4 * (4 * E₀ * ε * (4 * R ^ 2)) = 64 * (E₀ * (R ^ 2 * ε)) := by ring
      _ ≤ 26000 * (B ^ 2 * E₀ ^ 2 * (R ^ 4 * M * ε)) := by
          have := mul_le_mul hEB (hpow 2 (by norm_num)) (by positivity) (by positivity)
          linarith [show 0 ≤ E₀ * (R ^ 2 * ε) by positivity]
      _ ≤ θ ^ 2 := by linarith
      _ ≤ 1 * θ := by rw [sq]; gcongr
      _ ≤ R * θ := by gcongr
  have hsmall : 2 * B / (R * θ) * (3 * (4 * E₀ * M * (4 * R ^ 2) ^ 2) *
      (4 * (4 * E₀ * ε * √((4 * R ^ 2) ^ 2)) / (R * θ)) + 5 * (4 * E₀ * ε * (4 * R ^ 2) ^ 2)) +
      3 * B * (4 * (4 * E₀ * ε * √((4 * R ^ 2) ^ 2)) / (R * θ)) < 2 * B⁻¹ := by
    have h1 : 2 * B / (R * θ) * (3 * (4 * E₀ * M * (4 * R ^ 2) ^ 2) *
        (4 * (4 * E₀ * ε * (4 * R ^ 2)) / (R * θ)) + 5 * (4 * E₀ * ε * (4 * R ^ 2) ^ 2)) +
        3 * B * (4 * (4 * E₀ * ε * (4 * R ^ 2)) / (R * θ)) =
        B * (24576 * (E₀ ^ 2 * (R ^ 4 * M * ε)) + 640 * (E₀ * (R ^ 3 * ε) * θ) +
          192 * (E₀ * (R ^ 1 * ε) * θ)) / θ ^ 2 := by
      field_simp
      ring
    have hE2 : E₀ ≤ E₀ ^ 2 := le_self_pow₀ hE1 two_ne_zero
    have h2 : ∀ n ≤ 4, E₀ * (R ^ n * ε) * θ ≤ E₀ ^ 2 * (R ^ 4 * M * ε) * 1 := fun n hn =>
      mul_le_mul (mul_le_mul hE2 (hpow n hn) (by positivity) (by positivity)) hθ1 hθ.le
        (by positivity)
    rw [hsqrt, h1, div_lt_iff₀ (by positivity), show 2 * B⁻¹ * θ ^ 2 = 2 * θ ^ 2 / B by ring,
      lt_div_iff₀ (zero_lt_one.trans_le hB)]
    have h4 : B * (24576 * (E₀ ^ 2 * (R ^ 4 * M * ε)) + 640 * (E₀ * (R ^ 3 * ε) * θ) +
        192 * (E₀ * (R ^ 1 * ε) * θ)) * B ≤ 26000 * (B ^ 2 * E₀ ^ 2) * (R ^ 4 * M * ε) := by
      calc _ ≤ B * (26000 * (E₀ ^ 2 * (R ^ 4 * M * ε))) * B := by
            gcongr
            linarith [h2 3 (by norm_num), h2 1 (by norm_num),
              show 0 ≤ E₀ ^ 2 * (R ^ 4 * M * ε) by positivity]
        _ = _ := by ring
    have : 0 < θ ^ 2 := by positivity
    exact (lt_add_of_le_of_pos (h4.trans hq) this).trans_eq (two_mul _).symm
  obtain ⟨hsurj, hmax⟩ := not_isLocalMaxOn_fibre_add (l := B⁻¹)
    ((contDiffAt_comp_chart_symm hρ i hbt).of_le ENat.LEInfty.out) hG hE
    (le_hessian_add_hessian hρ i hb4) (A.norm_fderiv_le i b hb4).1 (A.norm_fderiv_le i b hb4).2
    (hGs.norm_fderiv_fderiv_le (by positivity) hbU) (hEs.norm_fderiv_le hbU)
    (hEs.norm_fderiv_fderiv_le (by positivity) hbU) hv₀ (mul_pos hR0 hθ) hs hη hsmall
  have hsymm : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (A.chart i).symm b :=
    (contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas_real
      (A.mem_maximalAtlas i))).contMDiffAt ((A.chart i).open_target.mem_nhds hbt)
  refine ⟨fun (w : ℂ) => ?_, fun h => hmax ?_⟩
  · obtain ⟨v, hv⟩ := hsurj (p⁻¹ * w)
    have h1 : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (F ∘ (A.chart i).symm) b v = w := by
      rw [mfderiv_eq_fderiv, hFd]
      change p * fderiv ℝ (fun z => P z * g z + P z * e z) b v = w
      rw [hv, mul_inv_cancel_left₀ hp0]
    rw [mfderiv_comp b (hF.mdifferentiableAt (by simp)) (hsymm.mdifferentiableAt (by simp))] at h1
    rw [← hbx]
    exact ⟨_, h1⟩
  · have hto : Tendsto (A.chart i).symm (𝓝[(fun z => P z * g z + P z * e z) ⁻¹'
        {P b * g b + P b * e b}] b) (𝓝[F ⁻¹' {F x}] x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := hsymm.continuousAt.tendsto
        rw [hbx] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hbU)] with z hz hzU
        have hz : P z * g z + P z * e z = P b * g b + P b * e b := hz
        rw [mem_preimage, mem_singleton_iff, hFU z hzU, hz, ← hFU b hbU, hbx]
    filter_upwards [hto.eventually h] with z hz
    simpa [hbx] using hz

end Smooth

end FurtherProofs.ContactClass.Stein
