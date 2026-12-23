/-
Functions on the double cover of the three-sphere divided by the root.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.LinkFrame

/-!
# Quotients by the root

A smooth function on the three-sphere which vanishes on the branch set of the double cover is
divisible by the root there: the quotient is bounded, and so are its derivatives, although it need
not be smooth.

## Main result

* `FurtherProofs.Orbifold.DoubleCover.exists_quotient`: the quotient.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

/-- Near each point a smooth function and its derivative are bounded. -/
theorem exists_norm_fderiv_le {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {f : P → Q} {t : P} (hf : ContDiffAt ℝ 1 f t) :
    ∃ C : ℝ, ∀ᶠ q in 𝓝 t, ‖f q‖ ≤ C ∧ DifferentiableAt ℝ f q ∧ ‖fderiv ℝ f q‖ ≤ C := by
  refine ⟨max (‖f t‖ + 1) (‖fderiv ℝ f t‖ + 1), ?_⟩
  filter_upwards [hf.continuousAt.norm.eventually_lt_const (lt_add_one _),
    (hf.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually_lt_const (lt_add_one _),
    hf.eventually (by simp)] with q hq1 hq2 hq3
  exact ⟨hq1.le.trans (le_max_left _ _), hq3.differentiableAt (by simp),
    hq2.le.trans (le_max_right _ _)⟩

/-- A function on a product which vanishes along the first factor, and its derivative. -/
private theorem exists_norm_le_mul_norm_snd {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : P × ℂ → ℂ} {t : P} (hG : ContDiffAt ℝ 2 G (t, 0)) (h0 : ∀ᶠ s in 𝓝 t, G (s, 0) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q in 𝓝 (t, (0 : ℂ)), ‖G q‖ ≤ C * ‖q.2‖ ∧
      ∀ v, ‖fderiv ℝ G q v‖ ≤ C * (‖q.2‖ * ‖v.1‖ + ‖v.2‖) := by
  obtain ⟨K, U, hU, hK⟩ := (hG.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith
  obtain ⟨L, W, hW, hL⟩ := (hG.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have h1 : Tendsto (fun q : P × ℂ => (q.1, (0 : ℂ))) (𝓝 (t, 0)) (𝓝 (t, 0)) :=
    (continuous_fst.prodMk continuous_const).tendsto' _ _ rfl
  have h2 : ∀ᶠ q in 𝓝 (t, (0 : ℂ)), fderiv ℝ G (q.1, 0) ∘L .inl ℝ P ℂ = 0 := by
    have h3 : ∀ᶠ q in 𝓝 (t, (0 : ℂ)), DifferentiableAt ℝ G q :=
      (hG.eventually (by simp)).mono fun q hq => hq.differentiableAt (by simp)
    filter_upwards [h1.eventually h3, continuous_fst.continuousAt.eventually h0.eventually_nhds]
      with q hq hq0
    have h4 := HasFDerivAt.comp (f := fun s => (s, (0 : ℂ))) q.1 hq.hasFDerivAt
      (hasFDerivAt_prodMk_left q.1 0)
    exact h4.unique ((hasFDerivAt_const (0 : ℂ) q.1).congr_of_eventuallyEq hq0)
  obtain ⟨B, hB⟩ := exists_norm_fderiv_le (hG.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  refine ⟨K + L + |B|, by positivity, ?_⟩
  filter_upwards [hU, hW, h1 hU, h1 hW, h2, continuous_fst.continuousAt.eventually h0, hB]
    with q hq hq' hqU hqW hq2 hq0 ⟨_, _, hqB⟩
  have h5 : dist q (q.1, 0) = ‖q.2‖ := by rw [Prod.dist_eq]; simp
  refine ⟨?_, fun v => ?_⟩
  · have h6 := hK.dist_le_mul q hq (q.1, 0) hqU
    rw [hq0, dist_zero_right, h5] at h6
    exact h6.trans (by gcongr; linarith [L.coe_nonneg, abs_nonneg B])
  · have h6 : fderiv ℝ G q v = (fderiv ℝ G q - fderiv ℝ G (q.1, 0)) (v.1, 0) +
        fderiv ℝ G q (0, v.2) := by
      have h7 : fderiv ℝ G (q.1, 0) (v.1, 0) = 0 := DFunLike.congr_fun hq2 v.1
      rw [_root_.sub_apply, h7, sub_zero, ← map_add]
      simp
    have h8 := hL.dist_le_mul q hq' (q.1, 0) hqW
    rw [h5, dist_eq_norm] at h8
    have h9 : ‖(v.1, (0 : ℂ))‖ = ‖v.1‖ := by simp [Prod.norm_def]
    have h10 : ‖((0 : P), v.2)‖ = ‖v.2‖ := by simp [Prod.norm_def]
    rw [h6, mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (ContinuousLinearMap.le_opNorm_of_le _ le_rfl).trans ?_
      rw [h9, ← mul_assoc]
      gcongr
      refine h8.trans ?_
      gcongr
      linarith [K.coe_nonneg, abs_nonneg B]
    · refine (ContinuousLinearMap.le_opNorm_of_le _ le_rfl).trans ?_
      rw [h10]
      gcongr
      linarith [K.coe_nonneg, L.coe_nonneg, le_abs_self B]

open DoubleCover

/-- **Quotients by the root.**  A smooth function which vanishes on the branch set, divided by the
root, is bounded and has bounded derivatives. -/
theorem DoubleCover.exists_quotient {ζ : SimpleFunction} {g : ℍ[ℝ] → ℂ} (y : DoubleCover ζ)
    (hg : ContDiffAt ℝ ∞ g y.point) (h0 : ∀ x, ‖x‖ = 1 → ζ.toFun x = 0 → g x = 0) :
    ∃ (h : ℍ[ℝ] × ℂ → ℂ) (C : ℝ), ∀ᶠ q in 𝓝 y.pair, q.2 ≠ 0 → ‖h q‖ ≤ C ∧
      DifferentiableAt ℝ h q ∧ ‖fderiv ℝ h q‖ ≤ C ∧
        (q ∈ ζ.rootSet → h q = g q.1 / (2 * q.2)) := by
  by_cases hy : y.root = 0
  · have hζ0 : ζ.toFun y.point = 0 := by rw [← y.root_sq, hy, zero_pow two_ne_zero]
    obtain ⟨η, Ψ, hx, hΨ, hΨs⟩ := ζ.exists_coordinates y.norm_point hζ0
    obtain ⟨e, he, he', hes⟩ := exists_chart hΨ y
    have hΨx : Ψ y.point = (η y.point, 0, 0) := by
      rw [hΨ, y.norm_point, ζ.extension_apply y.norm_point, hζ0]
      simp
    let G (q : EuclideanSpace ℝ (Fin 1) × ℂ) : ℂ := g (Ψ.symm (q.1, 0, q.2))
    have hΨt : (η y.point, 0, 0) ∈ Ψ.target := hΨx ▸ Ψ.map_source hx
    have hΨ0 : Ψ.symm (η y.point, 0, 0) = y.point := by rw [← hΨx, Ψ.left_inv hx]
    have hG : ContDiffAt ℝ ∞ G (η y.point, 0) := by
      have h1 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 1) × ℂ => Ψ.symm (q.1, 0, q.2))
          (η y.point, 0) :=
        (hΨs.contDiffAt (Ψ.open_target.mem_nhds hΨt)).comp (η y.point, (0 : ℂ))
          (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
      exact ContDiffAt.comp (g := g) (η y.point, (0 : ℂ)) (by rwa [hΨ0]) h1
    have hG0 : ∀ᶠ t in 𝓝 (η y.point), G (t, 0) = 0 := by
      have h1 : (η y.point, (0 : ℂ)) ∈ e.target := by
        rw [← hy, ← he']
        exact e.map_source (by rw [he]; exact hx)
      have h2 : Tendsto (fun t : EuclideanSpace ℝ (Fin 1) => (t, (0 : ℂ))) (𝓝 (η y.point))
          (𝓝 (η y.point, 0)) := (continuous_id.prodMk continuous_const).tendsto _
      filter_upwards [h2 (e.open_target.mem_nhds h1)] with t ht
      have h3 := (hes _ ht).2
      have h4 : (e.symm (t, 0)).root = 0 := congrArg Prod.snd ((he' _).symm.trans (e.right_inv ht))
      simp only [zero_pow two_ne_zero] at h3
      exact (congrArg g h3).symm.trans (h0 _ (norm_point _) (by
        rw [← root_sq, h4, zero_pow two_ne_zero]))
    obtain ⟨C, hC, hGC⟩ := exists_norm_le_mul_norm_snd (hG.of_le (by norm_cast)) hG0
    let A (q : ℍ[ℝ] × ℂ) : EuclideanSpace ℝ (Fin 1) × ℂ := (η q.1, q.2 ^ 2)
    have hA : Tendsto A (𝓝 y.pair) (𝓝 (η y.point, 0)) := by
      have h1 : Continuous A := by fun_prop
      exact h1.tendsto' _ _ (Prod.ext rfl (by
        show y.root ^ 2 = 0
        rw [hy, zero_pow two_ne_zero]))
    have hw : ∀ᶠ q in 𝓝 y.pair, ‖q.2‖ < 1 :=
      continuous_snd.norm.continuousAt.eventually_lt_const (by
        show ‖y.root‖ < 1
        simp [hy])
    refine ⟨fun q => G (A q) * (2 * q.2)⁻¹, C * (‖η‖ + 2), ?_⟩
    filter_upwards [hA.eventually hGC, hA.eventually ((hG.of_le (m := 1) (by simp)).eventually
      (by simp)), hw, continuous_fst.continuousAt.eventually (Ψ.open_source.eventually_mem hx)]
      with q ⟨hq1, hq2⟩ hq3 hq4 hq5 hq0
    have h1 : HasFDerivAt A ((η ∘L .fst ℝ ℍ[ℝ] ℂ).prod ((2 * q.2) • .snd ℝ ℍ[ℝ] ℂ)) q :=
      (η.hasFDerivAt.comp q (hasFDerivAt_fst (p := q))).prodMk
        ((((hasDerivAt_pow 2 q.2).hasFDerivAt.restrictScalars ℝ).comp q
          (hasFDerivAt_snd (p := q))).congr_fderiv (by ext v <;> simp [mul_comm]))
    have h2 : HasFDerivAt (fun q : ℍ[ℝ] × ℂ => (2 * q.2)⁻¹)
        (-(2 * q.2 ^ 2)⁻¹ • .snd ℝ ℍ[ℝ] ℂ) q := by
      have h3 : HasDerivAt (fun w : ℂ => (2 * w)⁻¹) (-(2 * q.2 ^ 2)⁻¹) q.2 := by
        refine (((hasDerivAt_id' q.2).const_mul 2).inv (mul_ne_zero two_ne_zero hq0)).congr_deriv ?_
        field_simp
      exact ((h3.hasFDerivAt.restrictScalars ℝ).comp q (hasFDerivAt_snd (p := q))).congr_fderiv
        (by ext v <;> simp [mul_comm])
    have h3 : HasFDerivAt (fun q => G (A q) * (2 * q.2)⁻¹) _ q :=
      (HasFDerivAt.comp (g := G) q (hq3.differentiableAt (by simp)).hasFDerivAt h1).mul h2
    have hr : 0 < ‖q.2‖ := norm_pos_iff.2 hq0
    have hq1' : ‖G (A q)‖ ≤ C * ‖q.2‖ ^ 2 := hq1.trans_eq (by rw [norm_pow])
    have hr2 : ‖(2 * q.2)⁻¹‖ = (2 * ‖q.2‖)⁻¹ := by rw [norm_inv, norm_mul, Complex.norm_two]
    refine ⟨?_, h3.differentiableAt, ?_, fun hq => ?_⟩
    · rw [norm_mul, hr2, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      refine hq1'.trans ?_
      have h4 : ‖q.2‖ ^ 2 ≤ ‖q.2‖ := by nlinarith
      have h5 : (0 : ℝ) ≤ ‖η‖ := norm_nonneg η
      have h6 : C * (‖η‖ + 2) * (2 * ‖q.2‖) - C * ‖q.2‖ = C * ‖q.2‖ * (2 * ‖η‖ + 3) := by ring
      have h7 : 0 ≤ C * ‖q.2‖ * (2 * ‖η‖ + 3) := by positivity
      exact (mul_le_mul_of_nonneg_left h4 hC).trans (by linarith)
    · rw [h3.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have h4 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
      have h5 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
      have h6 : ‖fderiv ℝ G (A q) (η v.1, 2 * q.2 * v.2)‖ ≤
          C * (‖q.2‖ ^ 2 * (‖η‖ * ‖v‖) + 2 * ‖q.2‖ * ‖v‖) := by
        refine (hq2 _).trans ?_
        show C * (‖q.2 ^ 2‖ * ‖η v.1‖ + ‖2 * q.2 * v.2‖) ≤ _
        rw [norm_pow, norm_mul, norm_mul, Complex.norm_two]
        gcongr
        exact (η.le_opNorm _).trans (by gcongr)
      have h7 : ‖G (A q)‖ * ((2 * ‖q.2‖ ^ 2)⁻¹ * ‖v.2‖) ≤ C * ‖v‖ := by
        have h8 : (2 * ‖q.2‖ ^ 2)⁻¹ * ‖v.2‖ ≤ (‖q.2‖ ^ 2)⁻¹ * ‖v‖ := by
          gcongr
          nlinarith [sq_nonneg ‖q.2‖]
        refine (mul_le_mul hq1' h8 (by positivity) (by positivity)).trans_eq ?_
        field_simp
      have h8 : (2 * ‖q.2‖)⁻¹ * ‖fderiv ℝ G (A q) (η v.1, 2 * q.2 * v.2)‖ ≤
          C * (‖η‖ + 1) * ‖v‖ := by
        refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans ?_
        rw [inv_mul_le_iff₀ (by positivity)]
        have h9 : 0 ≤ C * ‖q.2‖ * ‖η‖ * ‖v‖ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hq4.le h9]
      show ‖G (A q) * (-(2 * q.2 ^ 2)⁻¹ * v.2) +
        (2 * q.2)⁻¹ * fderiv ℝ G (A q) (η v.1, 2 * q.2 * v.2)‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, hr2, norm_neg, norm_inv, norm_mul, norm_pow,
        Complex.norm_two]
      linarith
    · have h4 : Ψ q.1 = (η q.1, 0, q.2 ^ 2) := by
        rw [hΨ, hq.1, ζ.extension_apply hq.1, hq.2]
        norm_num
      show g (Ψ.symm (η q.1, 0, q.2 ^ 2)) * (2 * q.2)⁻¹ = _
      rw [← h4, Ψ.left_inv hq5, div_eq_mul_inv]
  · have h1 : ContDiffAt ℝ 1 (fun q : ℍ[ℝ] × ℂ => g q.1 * (2 * q.2)⁻¹) y.pair :=
      ((hg.of_le (by simp)).comp y.pair contDiffAt_fst).mul
        ((contDiffAt_const.mul contDiffAt_snd).inv (mul_ne_zero two_ne_zero hy))
    obtain ⟨C, hC⟩ := exists_norm_fderiv_le h1
    exact ⟨_, C, hC.mono fun q ⟨hq1, hq2, hq3⟩ _ =>
      ⟨hq1, hq2, hq3, fun _ => (div_eq_mul_inv _ _).symm⟩⟩

end FurtherProofs.Orbifold
