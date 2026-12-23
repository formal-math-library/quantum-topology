/-
Two sheets of holes in the collar of a surface, in normal form.
-/
import Canon.Lemmas.Analysis.RescalingAdjust
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.QuickAngle
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Splitting
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Sheets

/-!
# Two sheets in normal form

In the collar of the fibre of a map `A` let a map `G` have one more sheet than a map `B`.  With
other coordinates of the collar, `B` turns there with speed one.  A map `E`, which turns quickly in
the middle of the collar and is constant elsewhere, is homotopic to `A`, with the same fibre, and
`-(E B)` is homotopic to `G`, with regular fibres.

## Main results

* `FurtherProofs.PropertyP.IsCircleMap.contMDiff_comp_arg`: functions of the angle.
* `FurtherProofs.PropertyP.HasMoreSheet.exists_isSheetPair`: the normal form.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Complex

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- **Functions of the angle** of a map to the circle are smooth if they fit together at `-1`. -/
theorem IsCircleMap.contMDiff_comp_arg {A : N → ℂ} (hA : IsCircleMap A) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {u v : ℝ → V} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) {ρ : ℝ} (hρ : ρ < Real.pi) (h1 : ∀ t, ρ ≤ t → u t = v (t - Real.pi))
    (h2 : ∀ t ≤ -ρ, u t = v (t + Real.pi)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ fun y => u (arg (A y)) := by
  have key : ∀ z : ℂ, ‖z‖ = 1 → ContDiffAt ℝ ∞ (fun z => u (arg z)) z := fun z hz => by
    by_cases hz' : z ∈ slitPlane
    · exact hu.contDiffAt.comp z (Manifold.contDiffAt_arg hz')
    have h3 : z = -1 := by
      by_contra h
      refine hz' ?_
      have := neg_mem_slitPlane (z := -z) (by rwa [norm_neg]) fun h' => h (neg_eq_iff_eq_neg.1 h')
      rwa [neg_neg] at this
    have h4 : -z ∈ slitPlane := by rw [h3, neg_neg]; exact one_mem_slitPlane
    have h5 : ContDiffAt ℝ ∞ (fun w : ℂ => arg (-w)) z :=
      (Manifold.contDiffAt_arg h4).comp z contDiffAt_id.neg
    refine (hv.contDiffAt.comp z h5).congr_of_eventuallyEq ?_
    have h6 : ∀ᶠ w in 𝓝 z, |arg (-w)| < Real.pi - ρ := h5.continuousAt.abs.eventually_lt
      continuousAt_const (by simpa [h3] using hρ)
    have h7 : ∀ᶠ w in 𝓝 z, w.re < 0 := continuous_re.continuousAt.eventually_lt continuousAt_const
      (by simp [h3])
    filter_upwards [h6, h7] with w hw hw'
    rw [abs_lt] at hw
    show u (arg w) = v (arg (-w))
    rcases lt_trichotomy w.im 0 with h8 | h8 | h8
    · rw [arg_neg_eq_arg_add_pi_of_im_neg h8] at hw ⊢
      exact h2 _ (by linarith)
    · rw [arg_eq_pi_iff.2 ⟨hw', h8⟩, arg_eq_zero_iff.2 ⟨by simpa using hw'.le, by simp [h8]⟩,
        h1 _ hρ.le, sub_self]
    · rw [arg_neg_eq_arg_sub_pi_of_im_pos h8] at hw ⊢
      exact h1 _ (by linarith)
  exact fun y => (key _ (hA.norm_eq_one y)).contMDiffAt.comp y hA.contMDiff.contMDiffAt

/-- Angles with value one. -/
private theorem exp_mul_I_eq_one_iff {r : ℝ} (h : |r| ≤ Real.pi) : exp (r * I) = 1 ↔ r = 0 := by
  refine ⟨fun h1 => ?_, fun h1 => by simp [h1]⟩
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h1
  have h2 : r = n * (2 * Real.pi) := by
    have := congrArg im hn
    simpa using this
  have h3 : |(n : ℝ)| < 1 := by
    rw [h2, abs_mul, abs_of_pos Real.two_pi_pos] at h
    nlinarith [Real.pi_pos]
  have h4 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  rw [h2, h4, Int.cast_zero, zero_mul]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {b A B G : N → ℂ} {J : S × ℝ → N} {ρ : ℝ} {g : S → ℂ} {μ ν : ℝ → ℝ}

/-- **Two sheets in normal form.** -/
theorem HasMoreSheet.exists_isSheetPair (h : HasMoreSheet b A B G J ρ g μ ν) (hA : IsCircleMap A)
    (hB : IsCircleMap B) (hG : IsCircleMap G) :
    ∃ (J' : S × ℝ → N) (E : N → ℂ), IsSheetPair 12 g J' B E ∧ (∀ s, J' (s, 0) = J (s, 0)) ∧
      (∃ φ : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ ∧
        (∀ y, A y = E y * exp (φ y * I)) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, E y * exp ((t * φ y : ℝ) * I) = 1 ↔ E y = 1) ∧
      ∃ (φ : N → ℝ) (K : Set N), ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ ∧
        (∀ y, -(E y * B y) = G y * exp (φ y * I)) ∧ IsClosed K ∧
        (∀ y ∉ K, φ y = 0) ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
          mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => G y * exp ((t * φ y : ℝ) * I)) y ≠ 0 := by
  have hρ0 := h.isCollar.pos
  have hρπ := h.lt_pi
  have hπ := Real.pi_gt_three
  have hμ : StrictMono μ := strictMono_of_deriv_pos h.deriv_pos
  -- the inverse of the angle
  obtain ⟨F₁, hF₁, hF₁', hF₁μ, -, hF₁t⟩ := RescalingAdjust.exists_adjust_left h.contDiff h.deriv_pos
    (sub_one_lt (-ρ)) (sub_one_lt (μ (-ρ)))
  obtain ⟨F, hF, hF', hFF₁, -, hFt⟩ := RescalingAdjust.exists_adjust_right hF₁ hF₁'
    (lt_add_one ρ) (lt_add_one (F₁ ρ))
  have hFμ : ∀ t ∈ Icc (-ρ) ρ, F t = μ t := fun t ht => (hFF₁ ht.2).trans (hF₁μ ht.1)
  obtain ⟨Φ, hΦ, -, hΦF, hFΦ⟩ := RescalingAdjust.exists_inverse hF hF'
    (hF₁t.congr' (by filter_upwards [eventually_le_atBot ρ] with t ht using (hFF₁ ht).symm)) hFt
  set θ : ℝ → ℝ := fun t => Φ (μ 0 + t)
  have hθs : ContDiff ℝ ∞ θ := hΦ.comp (contDiff_const.add contDiff_id)
  have hFm : StrictMono F := strictMono_of_deriv_pos hF'
  have hθm : ∀ t ∈ Ioo (-12 : ℝ) 12, θ t ∈ Ioo (-ρ) ρ ∧ μ (θ t) = μ 0 + t := fun t ht => by
    have h1 : F (θ t) = μ 0 + t := hFΦ _
    have h2 : θ t ∈ Ioo (-ρ) ρ := by
      rw [mem_Ioo, ← hFm.lt_iff_lt, ← hFm.lt_iff_lt (a := θ t), h1,
        hFμ _ ⟨le_rfl, by linarith⟩, hFμ _ ⟨by linarith, le_rfl⟩]
      exact ⟨by linarith [h.lt_left, ht.1], by linarith [h.lt_right, ht.2]⟩
    exact ⟨h2, by rw [← h1, hFμ _ (Ioo_subset_Icc_self h2)]⟩
  have hθ0 : θ 0 = 0 := by
    have h1 := hΦF 0
    rwa [hFμ 0 ⟨by linarith, by linarith⟩, ← add_zero (μ 0)] at h1
  have hθμ : ∀ t ∈ Icc (-ρ) ρ, θ (μ t - μ 0) = t := fun t ht => by
    show Φ (μ 0 + (μ t - μ 0)) = t
    rw [add_sub_cancel, ← hFμ t ht, hΦF]
  -- the angle of the new map
  set q : ℝ → ℝ := fun t => quickAngle (μ t - μ 0)
  have hqs : ContDiff ℝ ∞ q := contDiff_quickAngle.comp (h.contDiff.sub contDiff_const)
  obtain ⟨ρ₁, hρ₁, hρ₁', hq1, hq2⟩ : ∃ ρ₁, ρ / 2 ≤ ρ₁ ∧ ρ₁ < ρ ∧ (∀ t, ρ₁ ≤ t → 1 ≤ μ t - μ 0) ∧
      ∀ t ≤ -ρ₁, 1 ≤ -(μ t - μ 0) := by
    obtain ⟨h1, h1'⟩ := hθm 1 (by norm_num)
    obtain ⟨h2, h2'⟩ := hθm (-1) (by norm_num)
    refine ⟨max (ρ / 2) (max (θ 1) (-θ (-1))), le_max_left _ _,
      max_lt (by linarith) (max_lt h1.2 (by linarith [h2.1])), fun t ht => ?_, fun t ht => ?_⟩
    · have h3 := hμ.monotone (((le_max_left _ _).trans (le_max_right _ _)).trans ht)
      linarith
    · have h3 := hμ.monotone (le_neg.1 (((le_max_right (θ 1) _).trans (le_max_right _ _)).trans
        (le_neg.1 ht)))
      rw [neg_neg] at h3
      linarith
  have hq0 : ∀ t, 1 ≤ |μ t - μ 0| → exp (q t * I) = -1 := fun t ht => by
    rcases le_abs.1 ht with h1 | h1
    · have h2 : q t = Real.pi := quickAngle_eq_pi h1
      rw [h2, exp_pi_mul_I]
    · have h2 : q t = -Real.pi := by
        rw [← quickAngle_eq_pi h1, quickAngle_neg, neg_neg]
      rw [h2, ofReal_neg, neg_mul, exp_neg, exp_pi_mul_I, inv_neg, inv_one]
  have hqr : ∀ t, ρ₁ ≤ t → q t = Real.pi := fun t ht => quickAngle_eq_pi (hq1 t ht)
  have hql : ∀ t ≤ -ρ₁, q t = -Real.pi := fun t ht => by
    have h1 := quickAngle_eq_pi (hq2 t ht)
    rw [quickAngle_neg] at h1
    linarith
  set E : N → ℂ := fun y => exp (q (arg (A y)) * I)
  set φ : N → ℝ := fun y => arg (A y) - q (arg (A y))
  set ψ : N → ℝ := fun y => μ (arg (A y)) + q (arg (A y)) + Real.pi - ν (arg (A y))
  have hEs : IsCircleMap E := by
    refine ⟨hA.contMDiff_comp_arg (u := fun t => exp (q t * I)) (v := fun _ => -1) ?_ contDiff_const
      (hρ₁'.trans hρπ) (fun t ht => ?_) fun t ht => ?_, fun y => norm_exp_ofReal_mul_I _⟩
    · exact contDiff_exp.comp ((ofRealCLM.contDiff.comp hqs).mul contDiff_const)
    · exact hq0 t (le_abs.2 (.inl (hq1 t ht)))
    · exact hq0 t (le_abs.2 (.inr (hq2 t ht)))
  have hφs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ := by
    refine hA.contMDiff_comp_arg (u := fun t => t - q t) (v := id) (contDiff_id.sub hqs) contDiff_id
      (hρ₁'.trans hρπ) (fun t ht => ?_) fun t ht => ?_
    · rw [hqr t ht, id]
    · rw [hql t ht, id, sub_neg_eq_add]
  have hψ0 : ∀ t, ρ₁ ≤ t ∨ t ≤ -ρ₁ → μ t + q t + Real.pi - ν t = 0 := fun t ht => by
    rcases ht with ht | ht
    · rw [hqr t ht, h.eq_of_ge (hρ₁.trans ht)]
      ring
    · rw [hql t ht, h.eq_of_le (by linarith)]
      ring
  have hψs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ψ := by
    refine hA.contMDiff_comp_arg (u := fun t => μ t + q t + Real.pi - ν t) (v := fun _ => 0)
      (((h.contDiff.add hqs).add contDiff_const).sub h.contDiff_more) contDiff_const
      (hρ₁'.trans hρπ) (fun t ht => hψ0 t (.inl ht)) fun t ht => hψ0 t (.inr ht)
  have harg : ∀ s, ∀ t ∈ Ioo (-ρ) ρ, arg (A (J (s, t))) = t := fun s t ht => by
    rw [h.isCollar.apply_eq s t ht, arg_exp_mul_I, toIocMod_eq_self]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨fun p => J (p.1, θ p.2), E, ⟨by norm_num, ?_, ?_, fun s t ht => ?_, hEs, hB,
    fun s t ht => ?_, fun s t ht => ?_, fun y => ?_⟩, fun s => ?_,
    ⟨φ, hφs, fun y => ?_, fun t ht y => ?_⟩, ψ, {y | |arg (A y)| ≤ ρ₁}, hψs, fun y => ?_, ?_,
    fun y hy => ?_, fun t ht y hy => ?_⟩
  · exact h.isCollar.contMDiff.comp (contMDiff_fst.prodMk (hθs.contMDiff.comp contMDiff_snd))
  · intro p hp p' hp' hpp
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (h.isCollar.injOn (x₁ := (p.1, θ p.2))
      ⟨mem_univ _, (hθm _ hp.2).1⟩ (x₂ := (p'.1, θ p'.2)) ⟨mem_univ _, (hθm _ hp'.2).1⟩ hpp)
    replace h2 : θ p.2 = θ p'.2 := h2
    refine Prod.ext h1 (add_left_cancel (a := μ 0) ?_)
    rw [← (hθm _ hp.2).2, ← (hθm _ hp'.2).2, h2]
  · let e : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
      { toFun := θ
        invFun := fun t => F t - μ 0
        left_inv := fun t => by
          show F (Φ (μ 0 + t)) - μ 0 = t
          rw [hFΦ, add_sub_cancel_left]
        right_inv := fun t => by
          show Φ (μ 0 + (F t - μ 0)) = t
          rw [add_sub_cancel, hΦF]
        contMDiff_toFun := hθs.contMDiff
        contMDiff_invFun := (hF.sub contDiff_const).contMDiff }
    exact IsLocalDiffeomorphAt.comp (𝓡 3) N
      (((Diffeomorph.refl (𝓡 2) S ∞).prodCongr e).isLocalDiffeomorph (s, t))
      (h.isCollar.isLocalDiffeomorphAt s _ (hθm t ht).1)
  · show exp (quickAngle (μ (arg (A (J (s, θ t)))) - μ 0) * I) = _
    rw [harg s _ (hθm t ht).1, (hθm t ht).2, add_sub_cancel_left]
  · show B (J (s, θ t)) = _
    rw [h.apply_collar s (hθm t ht).1, (hθm t ht).2, ofReal_add, add_mul, exp_add, h.apply_zero]
    ring
  · by_cases h1 : |μ (arg (A y)) - μ 0| < 1
    · have h2 := abs_lt.1 h1
      have h3 : arg (A y) ∈ Ioo (-ρ) ρ := by
        rw [mem_Ioo, ← hμ.lt_iff_lt, ← hμ.lt_iff_lt (a := arg (A y))]
        exact ⟨by linarith [h.lt_left], by linarith [h.lt_right]⟩
      obtain ⟨s, hs⟩ := h.isCollar.exists_eq y (abs_lt.2 h3)
      exact .inr ⟨s, _, h2, by rw [hθμ _ (Ioo_subset_Icc_self h3), hs]⟩
    · exact .inl (hq0 _ (not_lt.1 h1))
  · show J (s, θ 0) = _
    rw [hθ0]
  · rw [← exp_add, ← add_mul, ← ofReal_add, add_sub_cancel]
    have h1 := norm_mul_exp_arg_mul_I (A y)
    rwa [hA.norm_eq_one, ofReal_one, one_mul, eq_comm] at h1
  · show exp (q (arg (A y)) * I) * exp ((t * (arg (A y) - q (arg (A y))) : ℝ) * I) = 1 ↔
      exp (q (arg (A y)) * I) = 1
    have h1 := abs_arg_le_pi (A y)
    have h2 : |q (arg (A y))| ≤ Real.pi := abs_quickAngle_le _
    rw [← exp_add, ← add_mul, ← ofReal_add, exp_mul_I_eq_one_iff h2, exp_mul_I_eq_one_iff]
    · have h3 : ∀ a, 0 < a → 0 < q a := fun a ha => quickAngle_pos (sub_pos.2 (hμ ha))
      have h4 : ∀ a < 0, q a < 0 := fun a ha => by
        have h5 := quickAngle_pos (neg_pos.2 (sub_neg.2 (hμ ha)))
        rw [quickAngle_neg] at h5
        exact neg_pos.1 h5
      have h5 := sub_nonneg.2 ht.2
      generalize arg (A y) = a
      rcases lt_trichotomy a 0 with ha | rfl | ha
      · have h6 := h4 a ha
        have h7 : q a + t * (a - q a) ≤ max a (q a) := by
          nlinarith [mul_le_mul_of_nonneg_left (le_max_left a (q a)) ht.1,
            mul_le_mul_of_nonneg_left (le_max_right a (q a)) h5]
        exact iff_of_false (h7.trans_lt (max_lt ha h6)).ne h6.ne
      · have h6 : q 0 = 0 := (congrArg quickAngle (sub_self _)).trans quickAngle_zero
        rw [h6, sub_zero, mul_zero, add_zero]
      · have h6 := h3 a ha
        have h7 : min a (q a) ≤ q a + t * (a - q a) := by
          nlinarith [mul_le_mul_of_nonneg_left (min_le_left a (q a)) ht.1,
            mul_le_mul_of_nonneg_left (min_le_right a (q a)) h5]
        exact iff_of_false ((lt_min ha h6).trans_le h7).ne' h6.ne'
    · rw [abs_le] at h1 h2 ⊢
      constructor <;> nlinarith [ht.1, ht.2]
  · by_cases h1 : |arg (A y)| < ρ
    · obtain ⟨s, hs⟩ := h.isCollar.exists_eq y h1
      have h2 := h.apply_collar s (abs_lt.1 h1)
      have h3 := h.more_collar s (abs_lt.1 h1)
      rw [hs] at h2 h3
      show -(exp (q (arg (A y)) * I) * B y) = G y * exp ((μ (arg (A y)) + q (arg (A y)) + Real.pi -
        ν (arg (A y)) : ℝ) * I)
      have h4 : exp (q (arg (A y)) * I) * exp (μ (arg (A y)) * I) * exp (Real.pi * I) =
          exp (ν (arg (A y)) * I) * exp ((μ (arg (A y)) + q (arg (A y)) + Real.pi -
            ν (arg (A y)) : ℝ) * I) := by
        rw [← exp_add, ← exp_add, ← exp_add]
        congr 1
        push_cast
        ring
      rw [exp_pi_mul_I] at h4
      rw [h2, h3]
      linear_combination g s * h4
    · have h2 : ρ₁ ≤ |arg (A y)| := by linarith
      have h3 : ψ y = 0 := hψ0 _ ((le_abs.1 h2).imp id fun h => by linarith)
      have h4 : E y = -1 := hq0 _ ((le_abs.1 h2).elim (fun h => le_abs.2 (.inl (hq1 _ h)))
        fun h => le_abs.2 (.inr (hq2 _ (by linarith))))
      rw [h3, h4, h.eq_off y (by linarith), ofReal_zero, zero_mul, exp_zero]
      ring
  · exact isClosed_le hA.continuous_abs_arg continuous_const
  · rcases lt_abs.1 (show ρ₁ < |arg (A y)| from not_le.1 hy) with h1 | h1
    · exact hψ0 _ (.inl h1.le)
    · exact hψ0 _ (.inr (by linarith))
  · refine h.isCollar.mfderiv_ne_zero_of_lt (g := g) (μ := fun a => ν a + t * (μ a + q a + Real.pi -
      ν a)) h.isCrossing.norm_eq_one (hG.mul (.exp (contMDiff_const.mul hψs))) ?_ (fun a => ?_)
      (fun s a ha => ?_) (lt_of_le_of_lt hy hρ₁')
    · exact h.contDiff_more.add (contDiff_const.mul (((h.contDiff.add hqs).add contDiff_const).sub
        h.contDiff_more))
    · have h1 := (h.contDiff.differentiable (by simp) a).hasDerivAt
      have h2 := (h.contDiff_more.differentiable (by simp) a).hasDerivAt
      have h3 : HasDerivAt q (deriv quickAngle (μ a - μ 0) * deriv μ a) a :=
        (contDiff_quickAngle.differentiable (by simp) _).hasDerivAt.comp a (h1.sub_const (μ 0))
      have h8 : deriv (fun a => ν a + t * (μ a + q a + Real.pi - ν a)) a = deriv ν a + t *
          (deriv μ a + deriv quickAngle (μ a - μ 0) * deriv μ a - deriv ν a) :=
        (h2.add ((((h1.add h3).add_const Real.pi).sub h2).const_mul t)).deriv
      rw [h8]
      have h4 := deriv_quickAngle_nonneg (μ a - μ 0)
      have h5 := h.deriv_pos a
      have h6 := h.deriv_more_pos a
      have h7 := mul_nonneg h4 h5.le
      rcases ht.1.eq_or_lt with h9 | h9
      · rw [← h9, zero_mul, add_zero]
        exact h6
      · nlinarith [mul_pos h9 h5, mul_nonneg h9.le h7, mul_nonneg (sub_nonneg.2 ht.2) h6.le]
    · show G (J (s, a)) * exp ((t * (μ (arg (A (J (s, a)))) + q (arg (A (J (s, a)))) + Real.pi -
        ν (arg (A (J (s, a))))) : ℝ) * I) = _
      rw [harg s a ha, h.more_collar s ha, mul_assoc, ← exp_add, ← add_mul, ← ofReal_add]

end FurtherProofs.PropertyP
