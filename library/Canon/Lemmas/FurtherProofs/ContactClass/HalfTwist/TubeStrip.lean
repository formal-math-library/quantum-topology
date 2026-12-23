/-
A strip of a page inside the tube about one component of the binding.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Strips
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Strips inside a tube

In the tube about a component of the binding a page is a half plane.  A strip that leaves the edge
of the half plane, turns around and comes back to the edge is a strip of the page with both ends on
this component.

## Main results

* `HalfTwist.exists_isStripSystem_tube`: the strip.
-/

open Set Function Filter Topology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

/-- An odd smooth step from `-1` to `1`. -/
theorem exists_oddStep : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ x, σ (-x) = -σ x) ∧ Monotone σ ∧
    (∀ x, 0 < x → 0 < σ x) ∧ 0 < deriv σ 0 ∧ ∀ x, 1 / 4 ≤ x → σ x = 1 := by
  let f : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hi : ∀ u v, IntervalIntegrable f MeasureTheory.volume u v := fun u v =>
    f.continuous.intervalIntegrable u v
  let B : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, f t
  have hB : ∀ x, HasDerivAt B (f x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hi _ _)
      (f.continuous.stronglyMeasurableAtFilter _ _) f.continuous.continuousAt
  have hBs : ContDiff ℝ ∞ B := contDiff_infty_iff_deriv.2
    ⟨fun x => (hB x).differentiableAt, by
      rw [show deriv B = f from funext fun x => (hB x).deriv]
      exact f.contDiff⟩
  have hBm : Monotone B := monotone_of_deriv_nonneg (fun x => (hB x).differentiableAt) fun x => by
    rw [(hB x).deriv]
    exact f.nonneg
  have hB0 : B 0 = 0 := intervalIntegral.integral_same
  have hpos : ∀ x, 0 < x → 0 < B x := fun x hx => by
    have h1 : StrictMonoOn B (Icc 0 (min x (1 / 8))) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hBs.continuous.continuousOn fun y hy => by
        rw [interior_Icc] at hy
        rw [(hB y).deriv]
        refine f.pos_of_mem_ball (mem_ball_zero_iff.2 ?_)
        rw [Real.norm_eq_abs, abs_of_pos hy.1]
        exact (hy.2.trans_le (min_le_right _ _)).trans (by norm_num [f])
    have h0 : 0 < min x (1 / 8) := lt_min hx (by norm_num)
    have h2 := h1 (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) h0
    rw [hB0] at h2
    exact h2.trans_le (hBm (min_le_left _ _))
  have hC : 0 < B (1 / 4) := hpos _ (by norm_num)
  refine ⟨fun x => B x / B (1 / 4), hBs.div_const _, fun x => ?_,
    fun x y h => div_le_div_of_nonneg_right (hBm h) hC.le, fun x hx => div_pos (hpos x hx) hC, ?_,
    fun x hx => ?_⟩
  · show B (-x) / B (1 / 4) = -(B x / B (1 / 4))
    rw [← neg_div]
    congr 1
    show (∫ t in (0 : ℝ)..-x, f t) = -∫ t in (0 : ℝ)..x, f t
    have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := x) f
    rw [neg_zero, intervalIntegral.integral_symm 0 (-x)] at h1
    rw [← neg_eq_iff_eq_neg, ← h1]
    exact intervalIntegral.integral_congr fun t _ => f.neg t
  · rw [((hB 0).div_const _).deriv]
    exact div_pos (f.pos_of_mem_ball (Metric.mem_ball_self f.rOut_pos)) hC
  · rw [div_eq_one_iff_eq hC.ne']
    have h1 : (∫ t in (1 / 4 : ℝ)..x, f t) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
      · simp
      · rw [uIcc_of_le hx] at ht
        refine f.zero_of_le_dist ?_
        rw [Real.dist_eq, sub_zero]
        exact ht.1.trans (le_abs_self t)
    show (∫ t in (0 : ℝ)..x, f t) = ∫ t in (0 : ℝ)..1 / 4, f t
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 4)) (hi (1 / 4) x), h1,
      add_zero]

/-- **A turning strip.**  A strip of the upper half plane that leaves the edge, turns around and
comes back to the edge. -/
theorem exists_turningStrip : ∃ A R : ℝ × ℝ → ℝ, ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ R ∧
    (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, |A p| < 2) ∧
    (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, 0 < R p) ∧
    (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      A p = A q → R p = R q → p = q) ∧
    (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, ∀ v, fderiv ℝ A p v = 0 → fderiv ℝ R p v = 0 →
      v = 0) ∧
    (∀ s ∈ Icc (3 / 4 : ℝ) 1, ∀ u, A (s, u) = 1 + 1 / 4 * u ∧ R (s, u) = 1 - s) ∧
    ∀ s ∈ Icc (0 : ℝ) (1 / 4), ∀ u, A (s, u) = -1 - 1 / 4 * u ∧ R (s, u) = s := by
  obtain ⟨σ, hσ, hodd, hmono, hpos, hd0, hone⟩ := exists_oddStep
  let β : ℝ → ℝ := fun r => Real.smoothTransition (4 * r - 1)
  have hβ : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hβm : Monotone β := fun x y h => Real.smoothTransition.monotone (by linarith)
  have hβ0 : ∀ x, 0 ≤ β x := fun x => Real.smoothTransition.nonneg _
  let ρ : ℝ → ℝ := fun x => 1 / 2 - x * σ x
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.sub (contDiff_id.mul hσ)
  have hσ0 : σ 0 = 0 := by linarith [neg_zero (G := ℝ) ▸ hodd 0]
  have hle : ∀ x, |σ x| ≤ 1 := fun x => by
    have h1 : ∀ x, σ x ≤ 1 := fun x =>
      (hmono (le_max_left x (1 / 4))).trans_eq (hone _ (le_max_right _ _))
    exact abs_le.2 ⟨by linarith [hodd x, h1 (-x)], h1 x⟩
  have habs : ∀ x, |σ x| = σ |x| := fun x => by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (hσ0 ▸ hmono hx)]
    · rw [abs_of_nonpos hx, hodd, abs_of_nonpos (hσ0 ▸ hmono hx)]
  have hmul : ∀ x, x * σ x = |x| * σ |x| := fun x => by
    rw [← habs, ← abs_mul, abs_of_nonneg]
    rcases le_total 0 x with hx | hx
    · exact mul_nonneg hx (hσ0 ▸ hmono hx)
    · exact mul_nonneg_of_nonpos_of_nonpos hx (hσ0 ▸ hmono hx)
  have hρe : ∀ x, ρ x = 1 / 2 - |x| * σ |x| := fun x => by rw [← hmul]
  have hρlt : ∀ x y, |x| < |y| → ρ y < ρ x := fun x y h => by
    rw [hρe, hρe]
    have h1 := hpos _ ((abs_nonneg x).trans_lt h)
    nlinarith [mul_pos (sub_pos.2 h) h1, mul_nonneg (abs_nonneg x) (sub_nonneg.2 (hmono h.le))]
  have hhalf : ρ 0 = 1 / 2 ∧ β (1 / 2) = 1 :=
    ⟨by simp [ρ], Real.smoothTransition.one_of_one_le (by norm_num)⟩
  have hne : ∀ x y u v : ℝ, u ∈ Icc (-1 : ℝ) 1 → v ∈ Icc (-1 : ℝ) 1 → u < v →
      σ x * (1 + 1 / 4 * u) = σ y * (1 + 1 / 4 * v) →
      ρ x + (u + 1) * β (ρ x) ≠ ρ y + (v + 1) * β (ρ y) := by
    intro x y u v hu hv huv hA hR
    have hu' : (0 : ℝ) < 1 + 1 / 4 * u := by linarith [hu.1]
    have hv' : (0 : ℝ) < 1 + 1 / 4 * v := by linarith [hv.1]
    rcases lt_or_ge |y| |x| with hxy | hxy
    · have h1 := hρlt y x hxy
      have h2 := mul_le_mul_of_nonneg_left (hβm h1.le) (by linarith [hu.1] : 0 ≤ u + 1)
      nlinarith [mul_nonneg (sub_nonneg.2 huv.le) (hβ0 (ρ y))]
    · have h1 := congrArg abs hA
      rw [abs_mul, abs_mul, abs_of_pos hu', abs_of_pos hv', habs, habs] at h1
      have hy : |y| = 0 := by
        by_contra h0
        have h2 := hpos _ (lt_of_le_of_ne (abs_nonneg y) (Ne.symm h0))
        nlinarith [mul_le_mul_of_nonneg_right (hmono hxy) hu'.le]
      have hx : |x| = 0 := le_antisymm (hy ▸ hxy) (abs_nonneg x)
      rw [abs_eq_zero.1 hx, abs_eq_zero.1 hy, hhalf.1, hhalf.2] at hR
      linarith
  refine ⟨fun p => σ (p.1 - 1 / 2) * (1 + 1 / 4 * p.2),
    fun p => ρ (p.1 - 1 / 2) + (p.2 + 1) * β (ρ (p.1 - 1 / 2)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hσ.comp (contDiff_fst.sub contDiff_const)).mul
      (contDiff_const.add (contDiff_const.mul contDiff_snd))
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ (p.1 - 1 / 2) :=
      hρ.comp (contDiff_fst.sub contDiff_const)
    exact h1.add ((contDiff_snd.add contDiff_const).mul (hβ.comp h1))
  · rintro ⟨s, u⟩ ⟨-, hu : u ∈ Icc (-1 : ℝ) 1⟩
    dsimp only
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 + 1 / 4 * u by linarith [hu.1])]
    nlinarith [hle (s - 1 / 2), hu.1, hu.2, abs_nonneg (σ (s - 1 / 2))]
  · rintro ⟨s, u⟩ ⟨hs : s ∈ Ioo (0 : ℝ) 1, hu : u ∈ Icc (-1 : ℝ) 1⟩
    dsimp only
    have h1 : 0 < ρ (s - 1 / 2) := by
      have h2 : |s - 1 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [hρe]
      nlinarith [hle |s - 1 / 2|, le_abs_self (σ |s - 1 / 2|), abs_nonneg (s - 1 / 2)]
    nlinarith [mul_nonneg (by linarith [hu.1] : 0 ≤ u + 1) (hβ0 (ρ (s - 1 / 2)))]
  · rintro ⟨s, u⟩ ⟨-, hu : u ∈ Icc (-1 : ℝ) 1⟩ ⟨t, v⟩ ⟨-, hv : v ∈ Icc (-1 : ℝ) 1⟩ hA hR
    dsimp only at hA hR
    obtain rfl : u = v := by
      by_contra h
      rcases lt_or_gt_of_ne h with h | h
      · exact hne _ _ u v hu hv h hA hR
      · exact hne _ _ v u hv hu h hA.symm hR.symm
    have hu' : (0 : ℝ) < 1 + 1 / 4 * u := by linarith [hu.1]
    have hσe := mul_right_cancel₀ hu'.ne' hA
    have hlt : ∀ x y, |x| < |y| → ρ y + (u + 1) * β (ρ y) < ρ x + (u + 1) * β (ρ x) :=
      fun x y h => add_lt_add_of_lt_of_le (hρlt x y h)
        (mul_le_mul_of_nonneg_left (hβm (hρlt x y h).le) (by linarith [hu.1]))
    have h1 : |s - 1 / 2| = |t - 1 / 2| := by
      by_contra h
      rcases lt_or_gt_of_ne h with h | h
      · exact (hlt _ _ h).ne' hR
      · exact (hlt _ _ h).ne hR
    rcases abs_eq_abs.1 h1 with h2 | h2
    · rw [show s = t by linarith]
    · rw [h2, hodd] at hσe
      have h3 : σ |t - 1 / 2| = 0 := by
        rw [← habs, show σ (t - 1 / 2) = 0 by linarith, abs_zero]
      have h4 : |t - 1 / 2| = 0 := by
        by_contra h0
        exact (hpos _ (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0))).ne' h3
      have h5 := abs_eq_zero.1 h4
      rw [h5] at h2
      rw [show s = t by linarith]
  · rintro ⟨s, u⟩ ⟨-, hu : u ∈ Ioo (-1 : ℝ) 1⟩ ⟨v, w⟩ hA hR
    have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ x, HasDerivAt f (deriv f x) x := fun hf x =>
      (hf.differentiable (by simp) x).hasDerivAt
    let x : ℝ := s - 1 / 2
    have hx : HasFDerivAt (fun p : ℝ × ℝ => p.1 - 1 / 2) (ContinuousLinearMap.fst ℝ ℝ ℝ) (s, u) :=
      hasFDerivAt_fst.sub_const _
    have hσx := (hd hσ x).comp_hasFDerivAt (s, u) hx
    have hρx := (hd hρ x).comp_hasFDerivAt (s, u) hx
    have hβx := (hd hβ (ρ x)).comp_hasFDerivAt (s, u) hρx
    have hA' := hσx.mul ((hasFDerivAt_snd (𝕜 := ℝ) (p := (s, u))).const_mul (1 / 4 : ℝ)
      |>.const_add (1 : ℝ))
    have hR' := hρx.add (((hasFDerivAt_snd (𝕜 := ℝ) (p := (s, u))).add_const (1 : ℝ)).mul hβx)
    have hA1 : σ x * (1 / 4 * w) + (1 + 1 / 4 * u) * (deriv σ x * v) = 0 :=
      (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (v, w)) hA'.fderiv).symm.trans hA
    have hR1 : deriv ρ x * v + ((u + 1) * (deriv β (ρ x) * (deriv ρ x * v)) + β (ρ x) * w) = 0 :=
      (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (v, w)) hR'.fderiv).symm.trans hR
    have hρ' : deriv ρ x = -(σ x + x * deriv σ x) := by
      have h := (((hasDerivAt_id x).mul (hd hσ x)).const_sub (1 / 2 : ℝ)).deriv
      rw [show ρ = fun x => 1 / 2 - x * σ x from rfl]
      refine h.trans ?_
      simp
    have hg : 0 < 1 + (u + 1) * deriv β (ρ x) := by
      nlinarith [mul_nonneg (by linarith [hu.1] : 0 ≤ u + 1) (hβm.deriv_nonneg (x := ρ x))]
    have ha : (0 : ℝ) < 1 + 1 / 4 * u := by linarith [hu.1]
    have hdet : v * ((1 + 1 / 4 * u) * β (ρ x) * deriv σ x + 1 / 4 * (σ x * (σ x + x * deriv σ x)) *
        (1 + (u + 1) * deriv β (ρ x))) = 0 := by
      rw [hρ'] at hR1
      linear_combination β (ρ x) * hA1 - 1 / 4 * σ x * hR1
    have hσ' := hmono.deriv_nonneg (x := x)
    have hxσ : 0 ≤ x * σ x := by
      rw [hmul]
      exact mul_nonneg (abs_nonneg x) (hσ0 ▸ hmono (abs_nonneg x))
    by_cases hS : σ x = 0
    · have hx0 : x = 0 := by
        by_contra h0
        exact (hpos _ (abs_pos.2 h0)).ne' (by rw [← habs, hS, abs_zero])
      rw [hx0, hhalf.1, hhalf.2] at hdet hR1
      rw [hσ0] at hdet
      have hv : v = 0 := (mul_eq_zero.1 hdet).resolve_right (by nlinarith [mul_pos ha hd0])
      rw [hv] at hR1 ⊢
      rw [show w = 0 by linarith]
      rfl
    · have hpos' : 0 < σ x * (σ x + x * deriv σ x) := by
        nlinarith [mul_nonneg hxσ hσ', pow_pos (abs_pos.2 hS) 2, sq_abs (σ x)]
      have hv : v = 0 := (mul_eq_zero.1 hdet).resolve_right (by
        nlinarith [mul_pos hpos' hg, mul_nonneg (mul_nonneg ha.le (hβ0 (ρ x))) hσ'])
      rw [hv, mul_zero, mul_zero, add_zero] at hA1
      rw [hv, show w = 0 by linarith [(mul_eq_zero.1 hA1).resolve_left hS]]
      rfl
  · rintro s hs u
    have h1 : σ (s - 1 / 2) = 1 := hone _ (by linarith [hs.1])
    have h2 : ρ (s - 1 / 2) = 1 - s := by
      show 1 / 2 - (s - 1 / 2) * σ (s - 1 / 2) = 1 - s
      rw [h1]
      ring
    have h3 : β (1 - s) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [hs.1])
    simp only [h1, h2, h3]
    constructor <;> ring
  · rintro s hs u
    have h1 : σ (s - 1 / 2) = -1 := by
      rw [← neg_sub, hodd, hone _ (by linarith [hs.2])]
    have h2 : ρ (s - 1 / 2) = s := by
      show 1 / 2 - (s - 1 / 2) * σ (s - 1 / 2) = s
      rw [h1]
      ring
    have h3 : β s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [hs.2])
    simp only [h1, h2, h3]
    constructor <;> ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}

/-- **A strip inside a tube.**  Near every point of the binding there is a strip of the page of
angle `π` with both ends on the component of this point. -/
theorem exists_isStripSystem_tube (T : Knot.Tube L)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {j : Fin n} {t : ℝ} {W : Set M}
    (hW : W ∈ 𝓝 (L j t)) :
    ∃ F : ℝ × ℝ → M, IsStripSystem π T (1 / 4) (fun _ : Unit => F) ∧
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F p ∈ W := by
  obtain ⟨A, R, hA, hR, hAlt, hRpos, hinj, hder, hone, hzero⟩ := exists_turningStrip
  -- a small copy of the turning strip
  obtain ⟨κ, ⟨hκ, hκ1⟩, hκW⟩ : ∃ κ ∈ Ioc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      T j (t + κ * A p, ((-(κ * R p) : ℝ) : ℂ)) ∈ W := by
    have h1 : Continuous fun q : ℝ × ℝ × ℝ =>
        T j (t + q.1 * A q.2, ((-(q.1 * R q.2) : ℝ) : ℂ)) :=
      (T.contMDiff j).continuous.comp (by
        have := hA.continuous
        have := hR.continuous
        fun_prop)
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1
      ((isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
        (K := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
        (P := fun κ p => T j (t + κ * A p, ((-(κ * R p) : ℝ) : ℂ)) ∈ W) fun p _ =>
          h1.continuousAt.eventually_mem (x := ((0 : ℝ), p)) (by simpa [T.core] using hW))
    exact ⟨min (r / 2) 1, ⟨lt_min (half_pos hr) one_pos, min_le_right _ _⟩, h2 (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (lt_min (half_pos hr) one_pos)]
      linarith [min_le_left (r / 2) 1])⟩
  let G : ℝ × ℝ → ℝ × ℂ := fun p => (t + κ * A p, ((-(κ * R p) : ℝ) : ℂ))
  have hR' : ContDiff ℝ ∞ fun p => ((-(κ * R p) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hR).neg
  have hA' : ContDiff ℝ ∞ fun p => t + κ * A p := contDiff_const.add (contDiff_const.mul hA)
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ G :=
    hA'.contMDiff.prodMk hR'.contMDiff
  have hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (T j ∘ G) := (T.contMDiff j).comp hG
  refine ⟨T j ∘ G, ⟨by norm_num, le_rfl, fun _ => hF.continuous.continuousOn,
    fun _ p hp q hq h => ?_, fun _ _ h => (h rfl).elim, fun _ p hp => ?_, fun _ => hF.contMDiffOn,
    fun _ p hp => ?_,
    fun _ => ⟨j, t + κ, κ * (1 / 4), κ, by positivity, hκ, hκ1, fun s hs u _ => ?_⟩,
    fun _ => ⟨j, t - κ, κ * (1 / 4), κ, by positivity, hκ, hκ1, fun s hs u _ => ?_⟩⟩, hκW⟩
  · obtain ⟨-, hw, k, hk⟩ := T.injective h
    have h1 := hAlt p hp
    have h2 := hAlt q hq
    rw [abs_lt] at h1 h2
    have h0 : κ * (A p - A q) = k * (2 * Real.pi) := by linear_combination hk
    have hk0 : k = 0 := by
      have h3 : (|k| : ℤ) < 1 := by
        have h4 : |(k : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by
          rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, ← h0, abs_of_pos Real.two_pi_pos, abs_lt]
          constructor <;> nlinarith [Real.two_le_pi]
        have h5 : |(k : ℝ)| < 1 := by
          by_contra! h6
          nlinarith [Real.pi_pos]
        exact_mod_cast h5
      exact Int.abs_lt_one_iff.1 h3
    rw [hk0, Int.cast_zero, zero_mul] at h0
    exact hinj p hp q hq (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hκ.ne'))
      (mul_left_cancel₀ hκ.ne' (neg_injective (Complex.ofReal_injective hw)))
  · have h1 := mul_pos hκ (hRpos p hp)
    have hw : ((-(κ * R p) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    constructor
    · refine (hπ j _ _ hw).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos h1, Complex.ofReal_neg, neg_div,
        div_self (Complex.ofReal_ne_zero.2 h1.ne')]
    · intro h
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
      rw [← T.core] at ht
      exact hw (T.injective ht).2.1.symm
  · rw [mfderiv_comp p ((T.contMDiff j).mdifferentiable (by simp) _)
      (hG.mdifferentiable (by simp) _)]
    refine (T.mfderiv_injective j _).comp ?_
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 := (hA'.contMDiff.mdifferentiable (by simp) p).mfderiv_prod
      (hR'.contMDiff.mdifferentiable (by simp) p)
    rw [h1] at hv
    have h2 : HasFDerivAt (fun p => t + κ * A p) (κ • fderiv ℝ A p) p :=
      ((hA.differentiable (by simp) p).hasFDerivAt.const_mul κ).const_add t
    have h3 : HasFDerivAt (fun p => ((-(κ * R p) : ℝ) : ℂ))
        (Complex.ofRealCLM ∘L (-(κ • fderiv ℝ R p))) p :=
      Complex.ofRealCLM.hasFDerivAt.comp p
        ((hR.differentiable (by simp) p).hasFDerivAt.const_mul κ).neg
    refine hder p hp v ?_ ?_
    · exact (mul_eq_zero.1 ((congrArg (fun D : ℝ × ℝ →L[ℝ] ℝ => D v)
        (mfderiv_eq_fderiv.trans h2.fderiv)).symm.trans (congrArg Prod.fst hv))).resolve_left hκ.ne'
    · exact (mul_eq_zero.1 (neg_eq_zero.1 (Complex.ofReal_eq_zero.1 ((congrArg
        (fun D : ℝ × ℝ →L[ℝ] ℂ => D v) (mfderiv_eq_fderiv.trans h3.fderiv)).symm.trans
          (congrArg Prod.snd hv))))).resolve_left hκ.ne'
  · obtain ⟨h1, h2⟩ := hone s ⟨by linarith [hs.1], hs.2⟩ u
    show T j (t + κ * A (s, u), ((-(κ * R (s, u)) : ℝ) : ℂ)) = _
    rw [h1, h2, mul_add, mul_one, ← add_assoc, ← mul_assoc]
  · obtain ⟨h1, h2⟩ := hzero s hs u
    show T j (t + κ * A (s, u), ((-(κ * R (s, u)) : ℝ) : ℂ)) = _
    rw [h1, h2, show t + κ * (-1 - 1 / 4 * u) = t - κ - κ * (1 / 4) * u by ring]

end FurtherProofs.ContactClass.HalfTwist
