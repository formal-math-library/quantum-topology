/-
Boundary and tangencies of balls given by the saddle model in a slab.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Vocabulary
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Tangency
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Refine.Extremum
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Cuts.Tangency

/-!
# Balls of the slab

The weights vanish at height zero only, rising there. The sections of the slab function are
regular off the two centres, so inside the slab the boundary of a slab ball is its zero set and
the only tangencies are the centres at the two heights, with opposite signs.

## Main results

* `HandleCalculus.Gamma4.saddleWeight_eq_zero_iff`
* `HandleCalculus.Gamma4.SaddlePair.eq_centre_of_sectionFun`
* `HandleCalculus.Gamma4.SaddlePair.IsSlabBall.mem_frontier_iff`
* `HandleCalculus.Gamma4.SaddlePair.IsSlabBall.isTangency_cases`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-- Strictly inside its range the weight rises strictly. -/
theorem saddleWeight_lt {s t : ℝ} (hs : -1 / 2 < s) (hst : s < t) (ht : t < 1 / 2) :
    saddleWeight s < saddleWeight t := by
  have hpos : ∀ a : ℝ, 0 < a → 0 < expNegInvGlue a := fun a => expNegInvGlue.pos_of_pos
  have hlt : ∀ {a b : ℝ}, 0 < a → a < b → expNegInvGlue a < expNegInvGlue b := fun {a b} ha hab =>
      by
    simp only [expNegInvGlue, not_le.2 ha, not_le.2 (ha.trans hab), if_false]
    exact Real.exp_lt_exp.2 (by simpa using inv_strictAnti₀ ha hab)
  set a := s + 1 / 2
  set b := t + 1 / 2
  have ha : 0 < a := by simp only [a]; linarith
  have hb : b < 1 := by simp only [b]; linarith
  have hab : a < b := by simp only [a, b]; linarith
  have h : Real.smoothTransition a < Real.smoothTransition b := by
    rw [Real.smoothTransition, Real.smoothTransition,
      div_lt_div_iff₀ (Real.smoothTransition.pos_denom a) (Real.smoothTransition.pos_denom b)]
    have h1 := hlt ha hab
    have h2 : expNegInvGlue (1 - b) < expNegInvGlue (1 - a) := hlt (by linarith) (by linarith)
    nlinarith [hpos a ha, hpos (1 - b) (by linarith),
      mul_lt_mul'' h1 h2 (hpos a ha).le (hpos (1 - b) (by linarith)).le]
  simp only [saddleWeight, a, b] at h ⊢
  linarith

/-- The weight at height zero is zero. -/
theorem saddleWeight_zero : saddleWeight 0 = 0 := by
  have h : Real.smoothTransition (1 / 2) = 1 / 2 := by
    have := Real.smoothTransition.pos_denom (1 / 2)
    rw [Real.smoothTransition]
    norm_num at this ⊢
    field_simp
    ring
  rw [saddleWeight, zero_add, h]
  ring

/-- The weight vanishes only at height zero. -/
theorem saddleWeight_eq_zero_iff {t : ℝ} : saddleWeight t = 0 ↔ t = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ saddleWeight_zero⟩
  by_contra hne
  rcases Ne.lt_or_gt hne with h1 | h1
  · rcases le_or_gt t (-1 / 2) with h2 | h2
    · rw [saddleWeight_of_le h2] at h
      norm_num at h
    · linarith [saddleWeight_lt h2 h1 (by norm_num), saddleWeight_zero]
  · rcases le_or_gt (1 / 2) t with h2 | h2
    · rw [saddleWeight_of_ge h2] at h
      norm_num at h
    · linarith [saddleWeight_lt (by norm_num) h1 h2, saddleWeight_zero]

/-- The weight rises at height zero. -/
theorem deriv_saddleWeight_zero_pos : 0 < deriv saddleWeight 0 := by
  set f := expNegInvGlue with hf
  have hfd : Differentiable ℝ f := (expNegInvGlue.contDiff (n := 1)).differentiable (by simp)
  have hpos : 0 < f (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
  have hf' : HasDerivAt f (4 * f (1 / 2)) (1 / 2) := by
    have h : HasDerivAt (fun x : ℝ => Real.exp (-x⁻¹))
        (Real.exp (-(1 / 2 : ℝ)⁻¹) * -(-((1 / 2 : ℝ) ^ 2)⁻¹)) (1 / 2) :=
      ((hasDerivAt_inv (by norm_num)).neg).exp
    have he : f =ᶠ[𝓝 (1 / 2 : ℝ)] fun x => Real.exp (-x⁻¹) :=
      (eventually_gt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).mono fun x hx => by
        simp [hf, expNegInvGlue, not_le.2 hx]
    refine (h.congr_of_eventuallyEq he).congr_deriv ?_
    rw [he.eq_of_nhds]
    ring
  have hg : HasDerivAt (fun x => f (1 - x)) (-(4 * f (1 / 2))) (1 / 2) := by
    have h12 : HasDerivAt f (4 * f (1 / 2)) (1 - 1 / 2) := by norm_num; simpa using hf'
    have := h12.comp_const_sub (1 : ℝ) (1 / 2)
    norm_num at this ⊢
    exact this
  have hT : HasDerivAt Real.smoothTransition 2 (1 / 2) := by
    have h2 : f (1 / 2) + f (1 - 1 / 2) ≠ 0 := (Real.smoothTransition.pos_denom _).ne'
    have h := hf'.fun_div (hf'.fun_add hg) h2
    refine h.congr_deriv ?_
    norm_num
    field_simp
    ring
  have hW : HasDerivAt saddleWeight (1 / 100 * (2 * 2)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => Real.smoothTransition (t + 1 / 2)) 2 0 :=
      HasDerivAt.comp_add_const 0 (1 / 2) (by rwa [zero_add])
    exact ((h1.const_mul 2).sub_const 1).const_mul (1 / 100)
  rw [hW.deriv]
  norm_num

namespace SaddlePair

variable (X : SaddlePair)

/-- A box of a saddle misses the box of the other. -/
theorem chart_notMem {i j : Fin 2} (hij : i ≠ j) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    X.chart i w ∉ X.chart j '' closedBall 0 1 := by
  intro h
  have h2 : X.chart i w ∈ X.chart i '' closedBall 0 2 := ⟨w, mem_closedBall_zero_iff.2 hw, rfl⟩
  have h3 := image_mono (f := X.chart j) (closedBall_subset_closedBall one_le_two) h
  match i, j, hij with
  | 0, 0, h => exact h rfl
  | 1, 1, h => exact h rfl
  | 0, 1, _ => exact disjoint_left.1 X.disjoint_chart h2 h3
  | 1, 0, _ => exact disjoint_left.1 X.disjoint_chart h3 h2

/-- The weights of the bumps in the two boxes. -/
theorem sectionFun_chart (s : Fin 2 → ℝ) (i : Fin 2) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    X.sectionFun (s 0) (s 1) (X.chart i w) = X.factor i * (saddleForm w + s i * saddleBump w) := by
  have hz : ∀ j, i ≠ j → saddleBump ((X.chart j).symm (X.chart i w)) = 0 := fun j hj =>
    saddleBump_eq_zero (not_lt.1 fun h => X.chart_notMem hj hw
      ⟨_, mem_closedBall_zero_iff.2 h.le, (X.chart j).apply_symm_apply _⟩)
  rw [sectionFun, X.planeFun_chart i w hw]
  match i with
  | 0 => rw [hz 1 (by decide), Diffeomorph.symm_apply_apply]; ring
  | 1 => rw [hz 0 (by decide), Diffeomorph.symm_apply_apply]; ring

/-- **The sections are regular off the centres.** -/
theorem eq_centre_of_sectionFun {s t : ℝ} (hs : |s| ≤ 1 / 100) (ht : |t| ≤ 1 / 100) {v : ℂ}
    (h0 : X.sectionFun s t v = 0) (hd : fderiv ℝ (X.sectionFun s t) v = 0) :
    (v = X.chart 0 0 ∧ s = 0) ∨ v = X.chart 1 0 ∧ t = 0 := by
  suffices key : ∀ (c : Fin 2 → ℝ), (∀ i, |c i| ≤ 1 / 100) → X.sectionFun (c 0) (c 1) v = 0 →
      fderiv ℝ (X.sectionFun (c 0) (c 1)) v = 0 → ∃ i, v = X.chart i 0 ∧ c i = 0 by
    obtain ⟨i, hi⟩ := key ![s, t] (Fin.forall_fin_two.2 ⟨hs, ht⟩) h0 hd
    fin_cases i
    exacts [.inl (by simpa using hi), .inr (by simpa using hi)]
  intro c hc h0 hd
  -- in a box the section is the saddle raised by the bump
  have box : ∀ i w, ‖w‖ < 2 → v = X.chart i w → w = 0 ∧ (saddleBump w = 1 → c i = 0) := by
    intro i w hw hv
    set F : ℂ → ℝ := fun w => saddleForm w + c i * saddleBump w
    have hF : ContDiff ℝ ∞ F := contDiff_saddleForm.add (contDiff_const.mul contDiff_saddleBump)
    have hFw : F w = 0 := by
      rw [hv, X.sectionFun_chart c i hw.le] at h0
      exact (mul_eq_zero.1 h0).resolve_left (X.factor_pos i).ne'
    have hFd : fderiv ℝ F w = 0 := by
      have he : (fun w => X.factor i * F w) =ᶠ[𝓝 w]
          X.sectionFun (c 0) (c 1) ∘ X.chart i := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with u hu
        exact (X.sectionFun_chart c i (le_of_lt hu)).symm
      have h1 : fderiv ℝ (fun w => X.factor i * F w) w = 0 := by
        rw [he.fderiv_eq, fderiv_comp w ((X.contDiff_sectionFun _ _).differentiable (by simp) _)
          ((X.chart i).contDiff.differentiable (by simp) _), ← hv, hd]
        simp
      rw [fderiv_const_mul (hF.differentiable (by simp) w)] at h1
      exact (smul_eq_zero.1 h1).resolve_left (X.factor_pos i).ne'
    have hline : ∀ e : ℂ, HasDerivAt (fun a : ℝ => F (w + a • e)) 0 0 := fun e => by
      have := (hF.differentiable (by simp) w).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add w) (by simp)
      simpa [hFd, Function.comp_def] using this
    -- turning about the origin keeps the bump
    have hrot : w.re * w.im = 0 := by
      have hn : HasDerivAt (fun a : ℝ => ‖w‖ ^ 2 * (1 + a ^ 2)) 0 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1).const_mul (‖w‖ ^ 2)
      have hb : HasDerivAt (fun a : ℝ => saddleBump (w + a • (w * Complex.I))) 0 0 := by
        have h1 : HasDerivAt (fun a : ℝ =>
            Real.smoothTransition (4 / 3 * (1 - ‖w‖ ^ 2 * (1 + a ^ 2)))) 0 0 := by
          have := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
            _).hasDerivAt.comp (0 : ℝ) ((hn.const_sub 1).const_mul (4 / 3))
          simpa [Function.comp_def] using this
        refine h1.congr_of_eventuallyEq (.of_forall fun a => ?_)
        simp only [saddleBump]
        congr 3
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp
        ring
      have hq : HasDerivAt (fun a : ℝ => saddleForm (w + a • (w * Complex.I)))
          (4 * (w.re * w.im)) 0 := by
        have hre : HasDerivAt (fun a : ℝ => w.re - a * w.im) (-w.im) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.im).const_sub w.re
        have him : HasDerivAt (fun a : ℝ => w.im + a * w.re) w.re 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.re).const_add w.im
        refine (((him.pow 2).sub (hre.pow 2)).congr_deriv (by simp; ring)).congr_of_eventuallyEq
          (.of_forall fun a => ?_)
        simp [saddleForm, sub_eq_add_neg]
      have := (hq.add (hb.const_mul (c i))).unique (hline (w * Complex.I))
      linarith [this]
    have hsq : ‖w‖ ^ 2 ≤ 1 / 100 := by
      have hb := saddleBump_mem_Icc w
      have h1 : |c i * saddleBump w| ≤ 1 / 100 := by
        rw [abs_mul, abs_of_nonneg hb.1]
        nlinarith [hc i, hb.1, hb.2, abs_nonneg (c i)]
      have h2 : saddleForm w = -(c i * saddleBump w) := by
        simp only [F] at hFw
        linarith
      rw [Complex.sq_norm, Complex.normSq_apply]
      rcases mul_eq_zero.1 hrot with h | h <;> simp only [saddleForm, h] at h2 <;>
        rw [h] <;> nlinarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
    -- near the centre the bump is one
    have hnear : ‖w‖ < 1 / 2 := by nlinarith [norm_nonneg w]
    have hpart : ∀ (e : ℂ), HasDerivAt (fun a : ℝ => saddleForm (w + a • e)) 0 0 := fun e => by
      have he : (fun a : ℝ => saddleForm (w + a • e) + c i) =ᶠ[𝓝 0]
          fun a => F (w + a • e) := by
        have hc : Continuous fun a : ℝ => ‖w + a • e‖ :=
          (continuous_const.add (continuous_id.smul continuous_const)).norm
        filter_upwards [(hc.tendsto' (0 : ℝ) ‖w‖ (by simp)).eventually_lt_const hnear] with a ha
        simp only [F, saddleBump_eq_one (le_of_lt ha), mul_one]
      simpa using ((hline e).congr_of_eventuallyEq he).sub_const (c i)
    have hre : w.re = 0 := by
      have h1 : HasDerivAt (fun a : ℝ => saddleForm (w + a • (1 : ℂ))) (-(2 * w.re)) 0 := by
        have : HasDerivAt (fun a : ℝ => w.re + a) 1 0 := (hasDerivAt_id _).const_add _
        refine (((hasDerivAt_const (0 : ℝ) (w.im ^ 2)).sub (this.pow 2)).congr_deriv
          (by simp)).congr_of_eventuallyEq (.of_forall fun a => ?_)
        simp [saddleForm]
      linarith [h1.unique (hpart 1)]
    have him : w.im = 0 := by
      have h1 : HasDerivAt (fun a : ℝ => saddleForm (w + a • Complex.I)) (2 * w.im) 0 := by
        have : HasDerivAt (fun a : ℝ => w.im + a) 1 0 := (hasDerivAt_id _).const_add _
        refine (((this.pow 2).sub (hasDerivAt_const (0 : ℝ) (w.re ^ 2))).congr_deriv
          (by simp)).congr_of_eventuallyEq (.of_forall fun a => ?_)
        simp [saddleForm]
      linarith [h1.unique (hpart Complex.I)]
    refine ⟨Complex.ext (by simp [hre]) (by simp [him]), fun hb => ?_⟩
    simp only [F, hb, saddleForm, hre, him] at hFw
    linarith
  by_cases hbox : ∃ i, v ∈ X.chart i '' closedBall 0 1
  · obtain ⟨i, w, hw, rfl⟩ := hbox
    rw [mem_closedBall_zero_iff] at hw
    obtain ⟨rfl, hci⟩ := box i w (by linarith) rfl
    exact ⟨i, rfl, hci (saddleBump_eq_one (by simp))⟩
  · push Not at hbox
    have hev : X.sectionFun (c 0) (c 1) =ᶠ[𝓝 v] X.planeFun := by
      have hcl : ∀ i, IsClosed (X.chart i '' closedBall 0 1) := fun i =>
        ((isCompact_closedBall _ _).image (X.chart i).continuous).isClosed
      filter_upwards [(hcl 0).isOpen_compl.mem_nhds (hbox 0),
        (hcl 1).isOpen_compl.mem_nhds (hbox 1)] with u h0 h1
      exact X.sectionFun_of_notMem h0 h1 _ _
    rcases X.eq_centre_of_critical v (hev.eq_of_nhds.symm.trans h0)
      ((Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev).symm.trans hd) with rfl | rfl
    exacts [absurd ⟨0, by simp, rfl⟩ (hbox 0), absurd ⟨0, by simp, rfl⟩ (hbox 1)]

/-- The horizontal differential of the slab function is that of its section. -/
theorem fderiv_slabFun_horizontal (r r' : ℝ) (p : ℂ × ℝ) (a : ℂ) :
    fderiv ℝ (X.slabFun r r') p (a, 0) = X.side * fderiv ℝ
      (X.sectionFun (saddleWeight (X.relHeight p - r)) (-saddleWeight (X.relHeight p - r'))) p.1 a
          := by
  obtain ⟨v, z⟩ := p
  set S := X.sectionFun (saddleWeight (X.relHeight (v, z) - r))
    (-saddleWeight (X.relHeight (v, z) - r'))
  have hS : Differentiable ℝ S := (X.contDiff_sectionFun _ _).differentiable (by simp)
  have h1 : HasFDerivAt (fun x => X.slabFun r r' (x, z))
      ((fderiv ℝ (X.slabFun r r') (v, z)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)) v :=
    HasFDerivAt.comp (f := fun x => (x, z)) v
      ((X.contDiff_slabFun r r').differentiable (by simp) (v, z)).hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) v z)
  have h2 : HasFDerivAt (fun x => X.slabFun r r' (x, z)) (X.side • fderiv ℝ S v) v :=
    ((hS v).hasFDerivAt.const_mul X.side).congr_of_eventuallyEq (.of_forall fun x => rfl)
  exact DFunLike.congr_fun (h1.unique h2) a

/-- A zero of the slab function with horizontal differential zero is a centre at its height. -/
theorem eq_centre_of_slabFun {r r' : ℝ} {p : ℂ × ℝ} (h0 : X.slabFun r r' p = 0)
    (hh : ∀ a : ℂ, fderiv ℝ (X.slabFun r r') p (a, 0) = 0) :
    (p.1 = X.chart 0 0 ∧ X.relHeight p = r) ∨ p.1 = X.chart 1 0 ∧ X.relHeight p = r' := by
  have hW : ∀ t, |saddleWeight t| ≤ 1 / 100 := fun t => abs_le.2 (saddleWeight_mem_Icc t)
  rcases X.eq_centre_of_sectionFun (hW _) (by rw [abs_neg]; exact hW _)
    ((mul_eq_zero.1 h0).resolve_left X.side_ne_zero) (ContinuousLinearMap.ext fun a => by
      have := hh a
      rw [X.fderiv_slabFun_horizontal] at this
      simpa using (mul_eq_zero.1 this).resolve_left X.side_ne_zero) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, sub_eq_zero.1 (saddleWeight_eq_zero_iff.1 h2)⟩
  · exact .inr ⟨h1, sub_eq_zero.1 (saddleWeight_eq_zero_iff.1 (neg_eq_zero.1 h2))⟩

/-- At the centres the slab function rises or falls with the height. -/
theorem fderiv_slabFun_vertical {r r' : ℝ} {p : ℂ × ℝ} :
    (p.1 = X.chart 0 0 → X.relHeight p = r → fderiv ℝ (X.slabFun r r') p (0, 1) =
      X.side * (X.factor 0 * deriv saddleWeight 0) / X.unit) ∧
    (p.1 = X.chart 1 0 → X.relHeight p = r' → fderiv ℝ (X.slabFun r r') p (0, 1) =
      -(X.side * (X.factor 1 * deriv saddleWeight 0) / X.unit)) := by
  obtain ⟨v, z⟩ := p
  have h1 : HasDerivAt (fun y => X.slabFun r r' (v, y))
      (fderiv ℝ (X.slabFun r r') (v, z) (0, 1)) z :=
    ((X.contDiff_slabFun r r').differentiable (by simp) (v, z)).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z v).prodMk (hasDerivAt_id z))
  have hW : ∀ q : ℝ, (z - X.level) / X.unit = q →
      HasDerivAt (fun y => saddleWeight ((y - X.level) / X.unit - q))
        (deriv saddleWeight 0 / X.unit) z := fun q hq => by
    have := ((contDiff_saddleWeight.differentiable (by simp) 0).hasDerivAt).comp_of_eq z
      ((((hasDerivAt_id z).sub_const X.level).div_const X.unit).sub_const q) (by simp [hq])
    simpa [div_eq_mul_inv, mul_comm, Function.comp_def] using this
  have hb : ∀ i j, saddleBump ((X.chart j).symm (X.chart i 0)) = if i = j then 1 else 0 := fun i j
      => by
    by_cases h : i = j
    · subst h; simp [saddleBump_eq_one]
    · rw [if_neg h]
      exact saddleBump_eq_zero (not_lt.1 fun h' => X.chart_notMem h (w := 0) (by simp)
        ⟨_, mem_closedBall_zero_iff.2 h'.le, (X.chart j).apply_symm_apply _⟩)
  constructor
  · rintro (rfl : v = X.chart 0 0) hr
    refine h1.unique ((((hW r hr).mul_const (X.factor 0)).const_add (X.planeFun (X.chart 0 0))
      |>.const_mul X.side).congr_deriv (by ring) |>.congr_of_eventuallyEq (.of_forall fun y => ?_))
    simp [slabFun, sectionFun, relHeight, hb, saddleBump_eq_one]
  · rintro (rfl : v = X.chart 1 0) hr
    refine h1.unique ((((hW r' hr).neg.mul_const (X.factor 1)).const_add (X.planeFun (X.chart 1 0))
      |>.const_mul X.side).congr_deriv (by ring) |>.congr_of_eventuallyEq (.of_forall fun y => ?_))
    simp [slabFun, sectionFun, relHeight, hb, saddleBump_eq_one]

/-- The slab function is regular at its zeros. -/
theorem fderiv_slabFun_ne_zero {r r' : ℝ} {p : ℂ × ℝ} (h0 : X.slabFun r r' p = 0) :
    fderiv ℝ (X.slabFun r r') p ≠ 0 := by
  intro hd
  have hh : ∀ a : ℂ, fderiv ℝ (X.slabFun r r') p (a, 0) = 0 := fun a => by simp [hd]
  have hW := deriv_saddleWeight_zero_pos.ne'
  rcases X.eq_centre_of_slabFun h0 hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := (X.fderiv_slabFun_vertical (r := r) (r' := r')).1 h1 h2
    rw [hd, zero_apply, eq_comm, div_eq_zero_iff] at this
    simp [X.side_ne_zero, (X.factor_pos 0).ne', hW, X.unit_ne_zero] at this
  · have := (X.fderiv_slabFun_vertical (r := r) (r' := r')).2 h1 h2
    rw [hd, zero_apply, eq_comm, neg_eq_zero, div_eq_zero_iff] at this
    simp [X.side_ne_zero, (X.factor_pos 1).ne', hW, X.unit_ne_zero] at this

namespace IsSlabBall

variable {X} {h r r' : ℝ} {B : Set (ℂ × ℝ)} {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- Near a point inside the slab the function of a marking has the sign of the slab function. -/
theorem eventually_iff (hB : X.IsSlabBall h r r' B) (hφ : φ '' unitBall = B) {p : ℂ × ℝ}
    (hp : |X.relHeight p| < h) :
    ∀ᶠ q in 𝓝 p, (ballFun φ q ≤ 0 ↔ X.slabFun r r' q ≤ 0) := by
  filter_upwards [((X.contDiff_relHeight.continuous.abs).tendsto p).eventually_lt_const hp]
    with q hq
  rw [← hB.2 q hq.le, ← hφ, image_unitBall_eq]
  rfl

/-- **The boundary of a slab ball is the zero set of the slab function.** -/
theorem mem_frontier_iff (hB : X.IsSlabBall h r r' B) {p : ℂ × ℝ} (hp : |X.relHeight p| < h) :
    p ∈ frontier B ↔ X.slabFun r r' p = 0 := by
  obtain ⟨φ, -, hφ⟩ := hB.1
  rw [← hφ, frontier_image_unitBall]
  have key : ∀ {F G : ℂ × ℝ → ℝ}, ContDiff ℝ ∞ F → ContDiff ℝ ∞ G →
      (∀ᶠ q in 𝓝 p, (F q ≤ 0 ↔ G q ≤ 0)) → (F p = 0 → fderiv ℝ F p ≠ 0) → F p = 0 → G p = 0 := by
    intro F G hF hG he hreg h0
    refine le_antisymm (he.self_of_nhds.1 h0.le) (not_lt.1 fun hlt => ?_)
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ F p v ≠ 0 :=
      not_forall.1 fun h => hreg h0 (ContinuousLinearMap.ext h)
    set w := -(fderiv ℝ F p v)⁻¹ • v
    have hw1 : fderiv ℝ F p w = -1 := by simp [w, hv]
    have hw2 : fderiv ℝ (fun q => -F q) p (-w) < 0 := by
      rw [fderiv_fun_neg]
      simp [hw1]
    have ht : Tendsto (fun s : ℝ => p + s • (-w)) (𝓝[>] 0) (𝓝 p) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) p
        (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨s, ⟨hs, hs'⟩, hs''⟩ := (((eventually_neg_of_fderiv_neg
      (F := fun q => -F q) (hF.differentiable (by simp) p).neg (by simp [h0]) hw2).and
      (ht.eventually he)).and (ht.eventually
        ((hG.continuous.tendsto p).eventually_lt_const hlt))).exists
    linarith [hs'.2 hs''.le]
  have he := hB.eventually_iff hφ hp
  exact ⟨key (contDiff_ballFun φ) (X.contDiff_slabFun r r') he fun h => fderiv_ballFun_ne_zero φ h,
    key (X.contDiff_slabFun r r') (contDiff_ballFun φ) (he.mono fun q hq => hq.symm)
      X.fderiv_slabFun_ne_zero⟩

/-- Inside the slab the differential of a marking is a positive multiple of that of the slab
function. -/
theorem exists_ratio (hB : X.IsSlabBall h r r' B) (hφ : φ '' unitBall = B) {p : ℂ × ℝ}
    (hp : |X.relHeight p| < h) (hf : ballFun φ p = 0) :
    ∃ l : ℝ, 0 < l ∧ fderiv ℝ (X.slabFun r r') p = l • fderiv ℝ (ballFun φ) p := by
  have h0 : X.slabFun r r' p = 0 := (hB.mem_frontier_iff hp).1 (by
    rw [← hφ, frontier_image_unitBall]; exact hf)
  exact exists_pos_ratio ((contDiff_ballFun φ).differentiable (by simp) p)
    ((X.contDiff_slabFun r r').differentiable (by simp) p) hf h0 (fderiv_ballFun_ne_zero φ hf)
    (X.fderiv_slabFun_ne_zero h0) ((hB.eventually_iff hφ hp).mono fun q hq hlt => hq.1 hlt.le)

/-- **The tangencies inside the slab** are the centres at their heights, of opposite signs. -/
theorem isTangency_cases (hB : X.IsSlabBall h r r' B) {p : ℂ × ℝ} (hp : |X.relHeight p| < h)
    {τ : ℝ} (ht : IsTangency B p τ) :
    (p.1 = X.chart 0 0 ∧ X.relHeight p = r ∧ 0 < X.side * X.unit * τ) ∨
      (p.1 = X.chart 1 0 ∧ X.relHeight p = r' ∧ X.side * X.unit * τ < 0) := by
  obtain ⟨φ, hφ, hf, hh, hv⟩ := ht
  obtain ⟨l, hl, e⟩ := hB.exists_ratio hφ hp hf
  have h0 : X.slabFun r r' p = 0 := (hB.mem_frontier_iff hp).1 (by
    rw [← hφ, frontier_image_unitBall]; exact hf)
  have hh' : ∀ a : ℂ, fderiv ℝ (X.slabFun r r') p (a, 0) = 0 := fun a => by simp [e, hh a]
  have hv' : 0 < τ * fderiv ℝ (X.slabFun r r') p (0, 1) := by
    rw [e, smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_pos hl hv
  have hW := deriv_saddleWeight_zero_pos
  have hu := mul_self_pos.2 X.unit_ne_zero
  rcases X.eq_centre_of_slabFun h0 hh' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine .inl ⟨h1, h2, ?_⟩
    rw [X.fderiv_slabFun_vertical.1 h1 h2] at hv'
    have hc := mul_pos (X.factor_pos 0) hW
    have : τ * (X.side * (X.factor 0 * deriv saddleWeight 0) / X.unit) =
        X.side * X.unit * τ * (X.factor 0 * deriv saddleWeight 0 / (X.unit * X.unit)) := by
      field_simp
    rw [this] at hv'
    exact (mul_pos_iff_of_pos_right (div_pos hc hu)).1 hv'
  · refine .inr ⟨h1, h2, ?_⟩
    rw [X.fderiv_slabFun_vertical.2 h1 h2] at hv'
    have hc := mul_pos (X.factor_pos 1) hW
    have : τ * -(X.side * (X.factor 1 * deriv saddleWeight 0) / X.unit) =
        -(X.side * X.unit * τ) * (X.factor 1 * deriv saddleWeight 0 / (X.unit * X.unit)) := by
      field_simp
    rw [this] at hv'
    linarith [(mul_pos_iff_of_pos_right (div_pos hc hu)).1 hv']

end IsSlabBall

end SaddlePair

end HandleCalculus.Gamma4

end
