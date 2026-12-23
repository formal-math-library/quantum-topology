/-
Knots with a straight piece.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.Spliced
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Lines
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.SimpleLines
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Knots with a straight piece

A short arc of a knot, off the ends of its chords, is replaced by a piece of its tangent.  The
change is small with its derivative.  So the new knot is isotopic to the old one and no new chords
arise.

## Main results

* `KnotContact.exists_isotopicB_isStraightIn`
-/

open Filter Function Set Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

variable (K : SpaceKnot) (s₀ : ℝ)

/-- The difference of the knot and the line that touches it at `s₀`, run through by a sine. -/
private def lineGap (s : ℝ) : Space :=
  K 0 s₀ + Real.sin (s - s₀) • deriv (K 0) s₀ - K 0 s

private theorem contDiff_lineGap : ContDiff ℝ ∞ (lineGap K s₀) :=
  (contDiff_const.add ((Real.contDiff_sin.comp (contDiff_id.sub contDiff_const)).smul
    contDiff_const)).sub (K.contDiff 0)

private theorem deriv_lineGap (s : ℝ) :
    deriv (lineGap K s₀) s = Real.cos (s - s₀) • deriv (K 0) s₀ - deriv (K 0) s := by
  have h1 := ((((hasDerivAt_id s).sub_const s₀).sin.smul_const (deriv (K 0) s₀)).const_add
    (K 0 s₀)).sub ((K.contDiff 0).differentiable (by simp) s).hasDerivAt
  exact (h1.deriv : deriv (lineGap K s₀) s = _).trans (by simp)

/-- The line touches the knot. -/
private theorem exists_norm_lineGap_le : ∃ C, 0 ≤ C ∧ ∀ s, |s - s₀| ≤ Real.pi →
    ‖deriv (lineGap K s₀) s‖ ≤ C * |s - s₀| ∧ ‖lineGap K s₀ s‖ ≤ C * |s - s₀| ^ 2 := by
  have hw := contDiff_lineGap K s₀
  have hw' : ContDiff ℝ ∞ (deriv (lineGap K s₀)) := (contDiff_infty_iff_deriv.1 hw).2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (s₀ - Real.pi) (s₀ + Real.pi)) (hw'.continuous_deriv (by simp)).continuousOn
  have h0 : s₀ ∈ Icc (s₀ - Real.pi) (s₀ + Real.pi) := by
    constructor <;> linarith [Real.pi_pos]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC s₀ h0)
  have h1 {s : ℝ} (hs : |s - s₀| ≤ Real.pi) : ‖deriv (lineGap K s₀) s‖ ≤ C * |s - s₀| := by
    rw [abs_le] at hs
    have h2 := (convex_Icc (s₀ - Real.pi) (s₀ + Real.pi)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hw'.differentiable (by simp) x) hC h0 (y := s) ⟨by linarith, by linarith⟩
    rwa [deriv_lineGap K s₀ s₀, sub_self, Real.cos_zero, one_smul, sub_self, sub_zero] at h2
  refine ⟨C, hC0, fun s hs => ⟨h1 hs, ?_⟩⟩
  have h2 := (convex_uIcc s₀ s).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hw.differentiable (by simp) x) (C := C * |s - s₀|) (fun x hx => ?_)
      left_mem_uIcc right_mem_uIcc
  · rw [lineGap, lineGap, sub_self, Real.sin_zero, zero_smul, add_zero, sub_self, sub_zero] at h2
    rw [lineGap, sq, ← mul_assoc]
    exact h2
  · have h3 := abs_sub_left_of_mem_uIcc hx
    exact (h1 (h3.trans hs)).trans (mul_le_mul_of_nonneg_left h3 hC0)

/-- **A short arc made straight**: the change is small with its derivative. -/
private theorem exists_flattening {η : ℝ} (hη : 0 < η) : ∃ q : ℝ → Space, ContDiff ℝ ∞ q ∧
    Periodic q (2 * Real.pi) ∧ (∀ s, ‖q s‖ ≤ η ∧ ‖deriv q s‖ ≤ η) ∧
    (∀ s, |s - s₀| ≤ Real.pi → η < |s - s₀| → q =ᶠ[𝓝 s] 0) ∧
    ∃ δ > 0, ∀ s, |s - s₀| < δ → q s = lineGap K s₀ s := by
  have hπ := Real.pi_pos
  obtain ⟨C, hC0, hC⟩ := exists_norm_lineGap_le K s₀
  obtain ⟨B, hB⟩ := FloerAnalysis.GLUA.exists_bound_deriv_smoothTransition
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set A := C * Real.pi ^ 2 + B * C * Real.pi ^ 3 + C * Real.pi + Real.pi
  have hA : 0 < A := by positivity
  set ε := min 1 (η / A)
  have hε : 0 < ε := lt_min one_pos (div_pos hη hA)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεA : A * ε ≤ η := (mul_le_mul_of_nonneg_left (min_le_right _ _) hA.le).trans_eq
    (mul_div_cancel₀ _ hA.ne')
  let θ (s : ℝ) : ℝ := 2 - (1 - Real.cos (s - s₀)) / ε ^ 2
  let q (s : ℝ) : Space := Real.smoothTransition (θ s) • lineGap K s₀ s
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.sub ((contDiff_const.sub
    (Real.contDiff_cos.comp (contDiff_id.sub contDiff_const))).div_const _)
  have hq : ContDiff ℝ ∞ q := (Real.smoothTransition.contDiff.comp hθ).smul (contDiff_lineGap K s₀)
  have hper : Periodic q (2 * Real.pi) := fun s => by
    simp only [q, θ, lineGap, add_sub_right_comm, Real.cos_add_two_pi, Real.sin_add_two_pi,
      (K.periodic 0) s]
  -- the support
  have hd {s : ℝ} (hs : |s - s₀| ≤ Real.pi) (h : 0 ≤ θ s) : |s - s₀| ≤ Real.pi * ε := by
    have h1 := Real.cos_le_one_sub_mul_cos_sq hs
    rw [sub_nonneg, div_le_iff₀ (by positivity)] at h
    have h2 : 2 / Real.pi ^ 2 * (s - s₀) ^ 2 ≤ 2 * ε ^ 2 := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2
    exact abs_le_of_sq_le_sq (by nlinarith) (by positivity)
  have h0 {s : ℝ} (h : θ s < 0) : q =ᶠ[𝓝 s] 0 := by
    filter_upwards [hθ.continuous.continuousAt.eventually_lt_const h] with t ht
    simp [q, Real.smoothTransition.zero_of_nonpos ht.le]
  refine ⟨q, hq, hper, fun s => ?_, fun s hs h => h0 (not_le.1 fun h' => ?_), ε, hε, fun s hs => ?_⟩
  · obtain ⟨t, ht, h1⟩ := Periodic.exists_mem_Ico (f := fun s => (q s, deriv q s))
      (fun s => Prod.ext (hper s) (Knot.Perturbation.periodic_deriv hper s)) Real.two_pi_pos s
      (s₀ - Real.pi)
    obtain ⟨h1 : q s = q t, h2 : deriv q s = deriv q t⟩ := Prod.ext_iff.1 h1
    have h3 : |t - s₀| ≤ Real.pi := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [h1, h2]
    rcases lt_or_ge (θ t) 0 with h | h
    · rw [(h0 h).eq_of_nhds, (h0 h).deriv_eq]
      simp [hη.le]
    have h4 := hd h3 h
    obtain ⟨h5, h6⟩ := hC t h3
    have h7 : |t - s₀| ^ 2 ≤ Real.pi ^ 2 * ε ^ 2 := by
      rw [← mul_pow]
      gcongr
    have hσ := Real.smoothTransition.le_one (θ t)
    have hσ0 := Real.smoothTransition.nonneg (θ t)
    have h8 : ε ^ 2 ≤ ε := by nlinarith
    constructor
    · rw [norm_smul, Real.norm_of_nonneg hσ0]
      calc _ ≤ 1 * (C * (Real.pi ^ 2 * ε)) := by
            gcongr
            exact h6.trans (by gcongr; exact h7.trans (by gcongr))
        _ ≤ A * ε := by
          rw [one_mul, ← mul_assoc]
          gcongr
          simp only [A]
          have : 0 ≤ B * C * Real.pi ^ 3 + C * Real.pi + Real.pi := by positivity
          linarith
        _ ≤ η := hεA
    · have h9 : HasDerivAt θ (-(Real.sin (t - s₀) / ε ^ 2)) t := by
        simpa using ((((hasDerivAt_id t).sub_const s₀).cos.const_sub 1).div_const
          (ε ^ 2)).const_sub 2
      have h10 := ((Real.smoothTransition.contDiff.differentiable (n := 1) (by simp)
        (θ t)).hasDerivAt.comp t h9).smul ((contDiff_lineGap K s₀).differentiable (by simp)
          t).hasDerivAt
      rw [show deriv q t = _ from h10.deriv]
      have h11 : |Real.sin (t - s₀)| ≤ |t - s₀| := Real.abs_sin_le_abs
      calc _ ≤ 1 * (C * (Real.pi * ε)) +
            B * (Real.pi * ε / ε ^ 2) * (C * (Real.pi ^ 2 * ε ^ 2)) := by
            refine norm_add_le_of_le ?_ ?_
            · rw [norm_smul, Real.norm_eq_abs]
              simp only [Function.comp_apply, abs_of_nonneg hσ0]
              gcongr
              exact h5.trans (by gcongr)
            · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_of_pos (pow_pos hε 2)]
              gcongr
              · exact hB _
              · exact h11.trans h4
              · exact h6.trans (by gcongr)
        _ = (C * Real.pi + B * C * Real.pi ^ 3) * ε := by field_simp
        _ ≤ A * ε := by
          gcongr
          simp only [A]
          have : 0 ≤ C * Real.pi ^ 2 + Real.pi := by positivity
          linarith
        _ ≤ η := hεA
  · have h1 := hd hs h'
    have h2 : Real.pi * ε ≤ A * ε := by
      gcongr
      simp only [A]
      have : 0 ≤ C * Real.pi ^ 2 + B * C * Real.pi ^ 3 + C * Real.pi := by positivity
      linarith
    linarith
  · have h1 := Real.one_sub_sq_div_two_le_cos (x := s - s₀)
    have h2 : (s - s₀) ^ 2 ≤ ε ^ 2 := sq_le_sq' (by linarith [(abs_lt.1 hs).1]) (abs_lt.1 hs).2.le
    have h3 : 1 ≤ θ s := by
      have h3 : (1 - Real.cos (s - s₀)) / ε ^ 2 ≤ 1 :=
        div_le_one_of_le₀ (by nlinarith) (by positivity)
      simp only [θ]
      linarith
    simp only [q, Real.smoothTransition.one_of_one_le h3, one_smul]

/-- A short secant of a curve is not orthogonal to it where its velocity is almost constant. -/
private theorem inner_sub_ne_zero {γ : ℝ → Space} (hγ : Differentiable ℝ γ) {v : Space} (hv : v ≠ 0)
    {s t : ℝ} (h : ∀ x ∈ uIcc s t, ‖deriv γ x - v‖ ≤ ‖v‖ / 4) (hst : s ≠ t) :
    ⟪γ s - γ t, deriv γ s⟫ ≠ 0 := by
  intro h0
  have ha := norm_pos_iff.2 hv
  have hd (x : ℝ) : HasDerivAt (fun x => γ x - x • v) (deriv γ x - v) x :=
    ((hγ x).hasDerivAt.sub ((hasDerivAt_id x).smul_const v)).congr_deriv (by rw [one_smul])
  have h1 := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt) h right_mem_uIcc left_mem_uIcc
  have h2 := h s left_mem_uIcc
  have h3 : ‖deriv γ s‖ ≤ 5 / 4 * ‖v‖ := by
    have := norm_le_norm_add_norm_sub' (deriv γ s) v
    linarith
  have h4 : 3 / 4 * ‖v‖ ^ 2 ≤ ⟪v, deriv γ s⟫ := by
    have h5 := (abs_le.1 (abs_real_inner_le_norm v (deriv γ s - v))).1
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at h5
    nlinarith
  have h5 : γ s - s • v - (γ t - t • v) = (γ s - γ t) - (s - t) • v := by module
  have h6 := abs_real_inner_le_norm (γ s - s • v - (γ t - t • v)) (deriv γ s)
  rw [h5, inner_sub_left, h0, zero_sub, abs_neg, real_inner_smul_left, abs_mul, ← h5] at h6
  have h7 : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hst)
  rw [Real.norm_eq_abs] at h1
  have h8 := mul_le_mul h1 h3 (norm_nonneg _) (by positivity)
  have h9 := mul_le_mul_of_nonneg_left (h4.trans (le_abs_self _)) h7.le
  have h10 : 0 < |s - t| * ‖v‖ ^ 2 := by positivity
  nlinarith

variable {K s₀}

private theorem eq_of_abs_sub_le {s t : ℝ} (h : K 0 s = K 0 t) (hst : |s - t| ≤ Real.pi) :
    s = t := by
  obtain ⟨-, k, hk⟩ := K.injective h
  rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at hst
  have h1 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  simpa [sub_eq_zero] using hk

/-- Near a parameter that is no end of a chord there is none for near knots. -/
private theorem exists_pos_chordEquations_ne_zero
    (h₀ : ∀ t, K 0 s₀ ≠ K 0 t → chordEquations (K 0) (s₀, t) ≠ 0) : ∃ η > 0, ∀ q : ℝ → Space,
      ContDiff ℝ ∞ q → Periodic q (2 * Real.pi) → (∀ s, ‖q s‖ ≤ η ∧ ‖deriv q s‖ ≤ η) →
        ∀ s t, |s - s₀| ≤ η → K 0 s + q s ≠ K 0 t + q t →
          chordEquations (fun s => K 0 s + q s) (s, t) ≠ 0 := by
  have hK := K.contDiff 0
  by_contra! H
  have H1 (n : ℕ) : ∃ (q : ℝ → Space) (s t : ℝ), ContDiff ℝ ∞ q ∧
      (∀ s, ‖q s‖ ≤ 1 / ((n : ℝ) + 1) ∧ ‖deriv q s‖ ≤ 1 / ((n : ℝ) + 1)) ∧
      t ∈ Icc (s₀ - Real.pi) (s₀ + Real.pi) ∧ |s - s₀| ≤ 1 / ((n : ℝ) + 1) ∧
      K 0 s + q s ≠ K 0 t + q t ∧ chordEquations (fun s => K 0 s + q s) (s, t) = 0 := by
    obtain ⟨q, hq, hper, hb, s, t, hs, hne, h⟩ := H _ (Nat.one_div_pos_of_nat (n := n))
    have hper' : Periodic (fun s => K 0 s + q s) (2 * Real.pi) := fun s => by
      simp only [(K.periodic 0) s, hper s]
    obtain ⟨t', ht', h1⟩ := Periodic.exists_mem_Ico (f := fun s => (K 0 s + q s,
      deriv (fun s => K 0 s + q s) s)) (fun s => Prod.ext (hper' s)
        (Knot.Perturbation.periodic_deriv hper' s)) Real.two_pi_pos t (s₀ - Real.pi)
    obtain ⟨h1 : K 0 t + q t = K 0 t' + q t', h2 : deriv (fun s => K 0 s + q s) t = _⟩ :=
      Prod.ext_iff.1 h1
    refine ⟨q, s, t', hq, hb, ⟨ht'.1, by linarith [ht'.2]⟩, hs, h1 ▸ hne, ?_⟩
    simpa only [chordEquations, h1, h2] using h
  choose q s t hq hb ht hs hne h using H1
  obtain ⟨t₁, ht₁, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq ht
  have h1 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hs' : Tendsto (fun n => s (φ n)) atTop (𝓝 s₀) :=
    tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => hs (φ n)) h1)
  have hγ {x : ℕ → ℝ} {x₁ : ℝ} (hx : Tendsto x atTop (𝓝 x₁)) :
      Tendsto (fun n => K 0 (x n) + q (φ n) (x n)) atTop (𝓝 (K 0 x₁)) ∧
        Tendsto (fun n => deriv (fun s => K 0 s + q (φ n) s) (x n)) atTop (𝓝 (deriv (K 0) x₁)) := by
    have h2 := ((hK.continuous.tendsto x₁).comp hx).add
      (squeeze_zero_norm (fun n => (hb (φ n) (x n)).1) h1)
    have h3 := (((hK.continuous_deriv (by simp)).tendsto x₁).comp hx).add
      (squeeze_zero_norm (fun n => (hb (φ n) (x n)).2) h1)
    rw [add_zero] at h2 h3
    exact ⟨h2, h3.congr fun n => (deriv_fun_add (hK.differentiable (by simp) _)
      ((hq _).differentiable (by simp) _)).symm⟩
  have h2 := (hγ hs').1.sub (hγ hlim).1
  have h3 : chordEquations (K 0) (s₀, t₁) = 0 :=
    tendsto_nhds_unique ((h2.inner (hγ hs').2).prodMk_nhds (h2.inner (hγ hlim).2).neg)
      (tendsto_const_nhds.congr fun n => (h (φ n)).symm)
  obtain rfl : s₀ = t₁ := eq_of_abs_sub_le (not_imp_not.1 (h₀ t₁) h3)
    (abs_le.2 ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩)
  have hv := K.deriv_ne_zero 0 s₀
  have hv' : 0 < ‖deriv (K 0) s₀‖ / 8 := by positivity
  obtain ⟨ε, hε, h4⟩ := Metric.continuousAt_iff.1
    (hK.continuous_deriv (by simp)).continuousAt _ hv'
  obtain ⟨n, h5, h6, h7⟩ := ((hs'.eventually (Metric.ball_mem_nhds s₀ hε)).and
    ((hlim.eventually (Metric.ball_mem_nhds s₀ hε)).and (h1.eventually_le_const hv'))).exists
  refine inner_sub_ne_zero ((hK.differentiable (by simp)).add ((hq (φ n)).differentiable (by simp)))
    hv (s := s (φ n)) (t := t (φ n)) (fun x hx => ?_) (fun h => hne (φ n) (by rw [h]))
      (congrArg Prod.fst (h (φ n)))
  have h8 : x ∈ Metric.ball s₀ ε := (convex_ball s₀ ε).ordConnected.uIcc_subset h5 h6 hx
  rw [deriv_add (hK.differentiable (by simp) _) ((hq _).differentiable (by simp) _),
    add_sub_right_comm]
  have h9 := h4 h8
  rw [dist_eq_norm] at h9
  linarith [norm_add_le (deriv (K 0) x - deriv (K 0) s₀) (deriv (q (φ n)) x), (hb (φ n) x).2]

/-- **Every knot is isotopic to one with a straight piece**, with nondegenerate chords and simple
lines.  The knot meets a neighbourhood `U` of a point in this piece only. -/
theorem exists_isotopicB_isStraightIn (K : SpaceKnot) : ∃ (K' : SpaceKnot) (s₀ : ℝ) (U : Set Space),
    K'.IsotopicB K ∧ HasMorseChords K' ∧ HasSimpleLines (unitConormal K') ∧ IsOpen U ∧
      K' 0 s₀ ∈ U ∧ ∀ s, K' 0 s ∈ U → ∃ r m l : ℝ, K' 0 s = K' 0 s₀ + r • deriv (K' 0) s₀ ∧
        deriv (K' 0) s = m • deriv (K' 0) s₀ ∧ deriv (deriv (K' 0)) s = l • deriv (K' 0) s := by
  obtain ⟨K₁, hi, h, hl⟩ := exists_isotopicB_hasMorseChords K
  have hπ := Real.pi_pos
  obtain ⟨s₀, hs₀⟩ := ((Ioo_infinite Real.two_pi_pos).sdiff (h.finite_parameters.image
    Prod.fst)).nonempty
  obtain ⟨η₁, hη₁, H₁⟩ := exists_pos_chordEquations_ne_zero (K := K₁) (s₀ := s₀) fun t ht h0 => by
    obtain ⟨t', ht', h1, h2⟩ := exists_mem_Icc_eq K₁ t
    refine hs₀.2 ⟨(s₀, t'), ⟨⟨Ioo_subset_Icc_self hs₀.1, ht'⟩, h1 ▸ ht, ?_⟩, rfl⟩
    simpa only [chordEquations, h1, h2] using h0
  obtain ⟨η₂, hη₂, H₂⟩ := K₁.exists_pos_forall_isotopic_add
  obtain ⟨q, hq, hper, hb, h0, δ, hδ, hqδ⟩ := exists_flattening K₁ s₀ (lt_min hη₁ hη₂)
  obtain ⟨K₂, hK₂, hi'⟩ := H₂ (fun _ => q) (fun _ => hq) (fun _ => hper)
    (fun _ s => (hb s).1.trans (min_le_right _ _)) fun _ s => (hb s).2.trans (min_le_right _ _)
  have hK : K₂ 0 = fun s => K₁ 0 s + q s := funext (hK₂ 0)
  have hd := K₂.contDiff 0
  have hmod (s : ℝ) : ∃ n : ℤ, |s - n * (2 * Real.pi) - s₀| ≤ Real.pi := by
    obtain ⟨n, hn⟩ := Knot.Perturbation.exists_int_sub_mul_mem_Ico Real.two_pi_pos
      (s - s₀ + Real.pi)
    exact ⟨n, abs_le.2 ⟨by linarith [hn.1], by linarith [hn.2]⟩⟩
  -- near the ends of a chord nothing changes
  have hfar {s t : ℝ} (hst : K₂ 0 s ≠ K₂ 0 t) (hc : chordEquations (K₂ 0) (s, t) = 0) :
      K₂ 0 =ᶠ[𝓝 s] K₁ 0 := by
    obtain ⟨n, hn⟩ := hmod s
    rcases le_or_gt |s - n * (2 * Real.pi) - s₀| (min η₁ η₂) with h1 | h1
    · refine absurd ?_ (H₁ q hq hper (fun s => (hb s).imp (·.trans (min_le_left _ _))
        (·.trans (min_le_left _ _))) _ t (h1.trans (min_le_left _ _)) ?_)
      · rw [← hK]
        simpa only [chordEquations, (K₂.periodic 0).sub_int_mul_eq,
          (Knot.Perturbation.periodic_deriv (K₂.periodic 0)).sub_int_mul_eq] using hc
      · rwa [← hK₂ 0, ← hK₂ 0, (K₂.periodic 0).sub_int_mul_eq]
    · have h2 : Tendsto (fun x => x - n * (2 * Real.pi)) (𝓝 s) (𝓝 (s - n * (2 * Real.pi))) :=
        (continuous_id.sub continuous_const).tendsto s
      filter_upwards [h2.eventually (h0 _ hn h1)] with x hx
      rw [← (K₂.periodic 0).sub_int_mul_eq n, hK₂, hx, Pi.zero_apply, add_zero,
        (K₁.periodic 0).sub_int_mul_eq]
  have hfar' {s t : ℝ} (hst : K₂ 0 s ≠ K₂ 0 t) (hc : chordEquations (K₂ 0) (s, t) = 0) :
      K₂ 0 =ᶠ[𝓝 t] K₁ 0 := by
    refine hfar hst.symm ?_
    rw [chordEquations, Prod.mk_eq_zero, neg_eq_zero] at hc ⊢
    rw [← neg_sub, inner_neg_left, inner_neg_left, neg_eq_zero, neg_eq_zero]
    exact hc.symm
  refine ⟨K₂, s₀, (K₂ 0 '' (Icc (s₀ - Real.pi) (s₀ + Real.pi) ∩ {s | δ ≤ |s - s₀|}))ᶜ,
    hi'.symm.trans hi, ?_, ?_, ?_, ?_, ?_⟩
  · refine hasMorseChords_iff.2 fun s t hst hc => ?_
    have h1 := hfar hst hc
    have h2 := hfar' hst hc
    simp only [chordEquations, h1.eq_of_nhds, h1.deriv_eq, h2.eq_of_nhds, h2.deriv_eq] at hst hc
    simpa only [chordDet, h1.eq_of_nhds, h1.deriv_eq, h1.deriv.deriv_eq, h2.eq_of_nhds,
      h2.deriv_eq, h2.deriv.deriv_eq] using hasMorseChords_iff.1 h s t hst hc
  · rintro x ⟨s, hs, hx, hs'⟩ σ τ hσ hτ ⟨t, ht, htn, ht'⟩ ⟨r, hr, hrn, hr'⟩
    have hx0 : x.2 ≠ 0 := norm_ne_zero_iff.1 (hx ▸ one_ne_zero)
    have key {σ t : ℝ} (hσ : 0 < σ) (ht : K₂ 0 t = x.1 + σ • x.2)
        (ht' : ⟪x.2, deriv (K₂ 0) t⟫ = 0) : K₂ 0 =ᶠ[𝓝 s] K₁ 0 ∧ K₂ 0 =ᶠ[𝓝 t] K₁ 0 := by
      have hst : K₂ 0 s ≠ K₂ 0 t := fun h => by simp [hs, ht, hσ.ne', hx0] at h
      have hc : chordEquations (K₂ 0) (s, t) = 0 := by
        simp [chordEquations, hs, ht, hs', ht', inner_smul_left]
      exact ⟨hfar hst hc, hfar' hst hc⟩
    obtain ⟨h1, h2⟩ := key hσ ht ht'
    obtain ⟨-, h3⟩ := key hτ hr hr'
    exact hl x ⟨s, h1.eq_of_nhds ▸ hs, hx, h1.deriv_eq ▸ hs'⟩ σ τ hσ hτ
      ⟨t, h2.eq_of_nhds ▸ ht, htn, h2.deriv_eq ▸ ht'⟩
      ⟨r, h3.eq_of_nhds ▸ hr, hrn, h3.deriv_eq ▸ hr'⟩
  · exact ((isCompact_Icc.inter_right (isClosed_le continuous_const
      (continuous_id.sub continuous_const).abs)).image hd.continuous).isClosed.isOpen_compl
  · rintro ⟨s, ⟨hs, hs'⟩, h1⟩
    rw [eq_of_abs_sub_le h1 (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)] at hs'
    simp [hδ.not_ge] at hs'
  · intro s hs
    obtain ⟨n, hn⟩ := hmod s
    have h1 : |s - n * (2 * Real.pi) - s₀| < δ := by
      by_contra! h1
      refine hs ⟨_, ⟨⟨by linarith [(abs_le.1 hn).1], by linarith [(abs_le.1 hn).2]⟩, h1⟩, ?_⟩
      rw [(K₂.periodic 0).sub_int_mul_eq]
    have hline {s : ℝ} (hs : |s - s₀| < δ) :
        K₂ 0 s = K₁ 0 s₀ + Real.sin (s - s₀) • deriv (K₁ 0) s₀ := by
      rw [hK₂, hqδ s hs, lineGap, add_sub_cancel]
    have hd1 {s : ℝ} (hs : |s - s₀| < δ) :
        HasDerivAt (K₂ 0) (Real.cos (s - s₀) • deriv (K₁ 0) s₀) s := by
      have h2 := ((((hasDerivAt_id s).sub_const s₀).sin.smul_const (deriv (K₁ 0) s₀)).const_add
        (K₁ 0 s₀)).congr_of_eventuallyEq (f₁ := K₂ 0) ?_
      · simpa using h2
      · filter_upwards [((continuous_id.sub continuous_const).abs.continuousAt
          (x := s)).eventually_lt_const hs] with x hx using hline hx
    have hd2 {s : ℝ} (hs : |s - s₀| < δ) :
        HasDerivAt (deriv (K₂ 0)) (-Real.sin (s - s₀) • deriv (K₁ 0) s₀) s := by
      have h2 := (((hasDerivAt_id s).sub_const s₀).cos.smul_const
        (deriv (K₁ 0) s₀)).congr_of_eventuallyEq (f₁ := deriv (K₂ 0)) ?_
      · simpa using h2
      · filter_upwards [((continuous_id.sub continuous_const).abs.continuousAt
          (x := s)).eventually_lt_const hs] with x hx using (hd1 hx).deriv
    have hs₀' : |s₀ - s₀| < δ := by simpa using hδ
    have h2 := K₂.deriv_ne_zero 0 (s - n * (2 * Real.pi))
    have hp := Knot.Perturbation.periodic_deriv (K₂.periodic 0)
    rw [← (K₂.periodic 0).sub_int_mul_eq (x := s) n, ← hp.sub_int_mul_eq (x := s) n,
      ← (Knot.Perturbation.periodic_deriv hp).sub_int_mul_eq (x := s) n]
    generalize s - n * (2 * Real.pi) = s' at h1 h2 ⊢
    rw [hline h1, (hd2 h1).deriv, (hd1 h1).deriv, hline hs₀', (hd1 hs₀').deriv]
    rw [(hd1 h1).deriv] at h2
    refine ⟨Real.sin (s' - s₀), Real.cos (s' - s₀), -Real.sin (s' - s₀) / Real.cos (s' - s₀), ?_,
      ?_, ?_⟩
    · simp
    · simp
    · rw [smul_smul, div_mul_cancel₀ _ (smul_ne_zero_iff.1 h2).1]

end KnotContact

end
