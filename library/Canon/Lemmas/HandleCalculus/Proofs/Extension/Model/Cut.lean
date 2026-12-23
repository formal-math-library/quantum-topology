/-
Cutting a hole open along a thin wedge.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Model.Config
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Cutting a hole open

To the function `f` of a configuration a nonnegative function is added which is supported in a
thin wedge about the positive horizontal axis behind the centre of the hole `(1/2, 0)` and grows
so fast along the rays that every ray of the wedge leaves the new domain exactly once.

## Main definitions

* `HandleCalculus.thinWedge m`: the wedge.
* `HandleCalculus.IsCut m g`: the properties of the cut function `g`.

## Main results

* `HandleCalculus.exists_isCut`: there is a cut function.
* `HandleCalculus.IsCut.isDefining`: it defines a planar domain.
-/

open Set Metric Filter Function Topology Manifold.SpunDomain
open scoped ContDiff

noncomputable section

namespace HandleCalculus

/-- The thin closed wedge about the positive horizontal axis. -/
def thinWedge (m : ℕ) : Set Plane :=
  {p | 1 / 4 ≤ p 0 ∧ |p 1| ≤ 5 * stepRadius m * p 0}

/-- The function `g` cuts the hole `(1/2, 0)` open. -/
structure IsCut (m : ℕ) (g : Plane → ℝ) : Prop where
  /-- The function is smooth. -/
  contDiff : ContDiff ℝ ∞ g
  /-- It is not less than the function of the configuration. -/
  le : ∀ p, stepFun m p ≤ g p
  /-- It differs from it only in the wedge behind the centre of the hole. -/
  eq_of : ∀ p : Plane, (p 0 ≤ 1 / 2 - stepRadius m / 2 ∨ 4 * stepRadius m * p 0 ≤ |p 1|) →
    g p = stepFun m p
  /-- The middle of the wedge is outside the new domain. -/
  pos_of : ∀ p : Plane, 1 / 2 - stepRadius m / 4 ≤ p 0 → |p 1| ≤ 3 * stepRadius m * p 0 →
    0 < g p
  /-- Along the rays of the wedge the new function increases through its zeros. -/
  fderiv_pos : ∀ p ∈ thinWedge m, g p = 0 → 0 < fderiv ℝ g p p
  /-- It is symmetric in the horizontal axis. -/
  apply_flipY : ∀ p, g (flipY p) = g p

/-- A differentiable function along the line through the origin and a point. -/
theorem hasDerivAt_smul_line {F : Plane → ℝ} {p : Plane} (hF : DifferentiableAt ℝ F p) :
    HasDerivAt (fun t : ℝ => F (t • p)) (fderiv ℝ F p p) 1 := by
  have hline : HasDerivAt (fun t : ℝ => t • p) p 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const p
  have h1 : HasFDerivAt F (fderiv ℝ F p) ((1 : ℝ) • p) := by
    rw [one_smul]
    exact hF.hasFDerivAt
  exact h1.comp_hasDerivAt 1 hline

variable (m : ℕ)

/-- The profile of the wedge across the rays. -/
def cutProfile (σ : ℝ) : ℝ :=
  Real.smoothTransition ((16 * stepRadius m ^ 2 - σ ^ 2) / (7 * stepRadius m ^ 2))

/-- The bump which is added. -/
def cutBump (K : ℝ) (p : Plane) : ℝ :=
  cutProfile m (p 1 / p 0) * (Real.exp (K * p 0) *
    Real.smoothTransition ((p 0 - (1 / 2 - stepRadius m / 2)) / (stepRadius m / 4)))

variable {m} {K : ℝ}

/-- The bump is nonnegative. -/
theorem cutBump_nonneg (p : Plane) : 0 ≤ cutBump m K p :=
  mul_nonneg (Real.smoothTransition.nonneg _)
    (mul_nonneg (Real.exp_pos _).le (Real.smoothTransition.nonneg _))

/-- The bump vanishes in front of the hole and outside the wedge. -/
theorem cutBump_eq_zero {p : Plane}
    (hp : p 0 ≤ 1 / 2 - stepRadius m / 2 ∨ 4 * stepRadius m * p 0 ≤ |p 1|) :
    cutBump m K p = 0 := by
  have hr := stepRadius_pos m
  have hr' := stepRadius_le m
  by_cases h0 : p 0 ≤ 1 / 2 - stepRadius m / 2
  · rw [cutBump, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero, mul_zero]
  · have h1 := hp.resolve_left h0
    have hp0 : 0 < p 0 := by linarith [not_le.1 h0]
    have hp1 : 4 * stepRadius m ≤ |p 1 / p 0| := by
      rw [abs_div, abs_of_pos hp0, le_div_iff₀ hp0]
      exact h1
    rw [cutBump, cutProfile, Real.smoothTransition.zero_of_nonpos, zero_mul]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    nlinarith [sq_abs (p 1 / p 0)]

/-- In the middle of the wedge the bump is the exponential. -/
theorem cutBump_eq_exp {p : Plane} (h0 : 1 / 2 - stepRadius m / 4 ≤ p 0)
    (h1 : |p 1| ≤ 3 * stepRadius m * p 0) : cutBump m K p = Real.exp (K * p 0) := by
  have hr := stepRadius_pos m
  have hp0 : 0 < p 0 := by linarith [stepRadius_le m]
  have hp1 : |p 1 / p 0| ≤ 3 * stepRadius m := by
    rw [abs_div, abs_of_pos hp0, div_le_iff₀ hp0]
    exact h1
  rw [cutBump, cutProfile, Real.smoothTransition.one_of_one_le,
    Real.smoothTransition.one_of_one_le, one_mul, mul_one]
  · rw [le_div_iff₀ (by linarith), one_mul]
    linarith
  · rw [le_div_iff₀ (by positivity), one_mul]
    nlinarith [sq_abs (p 1 / p 0), abs_nonneg (p 1 / p 0)]

/-- The bump is symmetric in the horizontal axis. -/
theorem cutBump_flipY (p : Plane) : cutBump m K (flipY p) = cutBump m K p := by
  simp [cutBump, cutProfile, flipY_apply, neg_div]

/-- The bump is smooth. -/
theorem contDiff_cutBump (m : ℕ) (K : ℝ) : ContDiff ℝ ∞ (cutBump m K) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  have hc : ∀ i : Fin 2, ContDiff ℝ ∞ fun q : Plane => q i :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  rcases lt_or_ge (p 0) (1 / 2 - stepRadius m / 2) with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(hc 0).continuous.continuousAt.eventually_lt_const h] with q hq
    exact cutBump_eq_zero (.inl hq.le)
  · have hp0 : p 0 ≠ 0 := by linarith [stepRadius_le m]
    exact ((Real.smoothTransition.contDiff.contDiffAt.comp p
      ((contDiffAt_const.sub (((hc 1).contDiffAt.div (hc 0).contDiffAt hp0).pow 2)).div_const
        _))).mul (((contDiff_const.mul (hc 0)).exp.mul (Real.smoothTransition.contDiff.comp
          (((hc 0).sub contDiff_const).div_const _))).contDiffAt)

/-- Along the rays the bump grows at least exponentially. -/
theorem mul_cutBump_le_fderiv {p : Plane} (hp : 0 < p 0) :
    K * p 0 * cutBump m K p ≤ fderiv ℝ (cutBump m K) p p := by
  have hr := stepRadius_pos m
  set x₁ : ℝ := 1 / 2 - stepRadius m / 2 with hx₁
  set δ : ℝ := stepRadius m / 4 with hδ
  have hT : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
  have hh : HasDerivAt (fun t : ℝ => cutProfile m (p 1 / p 0) * (Real.exp (K * (t * p 0)) *
      Real.smoothTransition ((t * p 0 - x₁) / δ)))
      (cutProfile m (p 1 / p 0) * (Real.exp (K * (1 * p 0)) * (K * (1 * p 0)) *
        Real.smoothTransition ((1 * p 0 - x₁) / δ) + Real.exp (K * (1 * p 0)) *
          (deriv Real.smoothTransition ((1 * p 0 - x₁) / δ) * (1 * p 0 / δ)))) 1 := by
    have hl : HasDerivAt (fun t : ℝ => t * p 0) (1 * p 0) 1 := (hasDerivAt_id 1).mul_const _
    exact ((hl.const_mul K).exp.mul
      ((hT _).hasDerivAt.comp 1 ((hl.sub_const x₁).div_const δ))).const_mul _
  have he : (fun t : ℝ => cutBump m K (t • p)) =ᶠ[𝓝 1] fun t => cutProfile m (p 1 / p 0) *
      (Real.exp (K * (t * p 0)) * Real.smoothTransition ((t * p 0 - x₁) / δ)) := by
    filter_upwards [lt_mem_nhds one_pos] with t ht
    simp only [cutBump, PiLp.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht.ne', hx₁, hδ]
  have hu := (hasDerivAt_smul_line ((contDiff_cutBump m K).differentiable (by simp) p)).unique
    (hh.congr_of_eventuallyEq he)
  rw [hu, cutBump, ← hx₁, ← hδ, one_mul]
  have h1 : 0 ≤ cutProfile m (p 1 / p 0) * (Real.exp (K * p 0) *
      (deriv Real.smoothTransition ((p 0 - x₁) / δ) * (p 0 / δ))) :=
    mul_nonneg (Real.smoothTransition.nonneg _) (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (div_pos hp (by linarith)).le))
  linarith

/-- The other holes are far from the wedge. -/
theorem lt_norm_sub_stepCentre {p : Plane} (hp : 1 / 4 ≤ p 0) {i : Fin (m + 1)} (hi : i ≠ 0) :
    stepRadius m < ‖p - stepCentre m i‖ := by
  obtain ⟨h0, -⟩ := stepCentre_bound hi
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [plane_norm_sq]
  simp only [PiLp.sub_apply]
  nlinarith [stepRadius_pos m, stepRadius_le m, sq_nonneg (p 1 - stepCentre m i 1)]

/-- Where the boundary of the configuration is not left along a ray of the wedge, it is deep in
the middle of the wedge. -/
theorem mem_middle_of_fderiv_nonpos {p : Plane} (hp : 1 / 4 ≤ p 0) (h0 : stepFun m p = 0)
    (hd : fderiv ℝ (stepFun m) p p ≤ 0) :
    1 / 2 - stepRadius m / 4 < p 0 ∧ |p 1| < 3 * stepRadius m * p 0 := by
  have h := isRound_step m
  have hr := stepRadius_pos m
  have hr' := stepRadius_le m
  have hdiff : ∀ (a : Plane) (t : ℝ),
      DifferentiableAt ℝ (fun x : Plane => ‖x - a‖ ^ 2 - t) p := fun a t =>
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).differentiable
      (n := ∞) (by simp) p
  have hprod : ∀ s : Finset (Fin (m + 1)), DifferentiableAt ℝ
      (fun x : Plane => ∏ i ∈ s, (‖x - stepCentre m i‖ ^ 2 - stepRadius m ^ 2)) p := fun s =>
    (contDiff_prod fun i _ => ((contDiff_id.sub (contDiff_const (c := stepCentre m i))).norm_sq
      ℝ).sub contDiff_const).differentiable (n := ∞) (by simp) p
  rcases mul_eq_zero.1 h0 with h1 | h1
  · -- the outer circle is left
    exfalso
    have h2 := fderiv_mul_apply_of_eq_zero (v := p) (hdiff 0 1) (hprod Finset.univ)
      (by simpa using h1)
    have h3 := fderiv_norm_sub_sq_apply 0 p 1
    rw [sub_zero] at h3
    rw [h3] at h2
    simp only [sub_zero] at h2
    have hn : ‖p‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg p) two_ne_zero).1
      (sub_eq_zero.1 h1)
    refine hd.not_gt (lt_of_lt_of_eq ?_ h2.symm)
    exact mul_pos (by rw [hn]; norm_num) (Finset.prod_pos fun i _ =>
      sub_pos.2 (pow_lt_pow_left₀ (h.lt_norm_sub_of_one_le hn.ge i) hr.le two_ne_zero))
  · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h1
    have hn : ‖p - stepCentre m i‖ = stepRadius m :=
      (pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero).1 (sub_eq_zero.1 hi)
    obtain rfl : i = 0 := by_contra fun h' => (lt_norm_sub_stepCentre hp h').ne' hn
    set G : Plane → ℝ := fun x => (‖x - 0‖ ^ 2 - 1) * ∏ j ∈ Finset.univ.erase 0,
      (‖x - stepCentre m j‖ ^ 2 - stepRadius m ^ 2) with hG
    have he : stepFun m = fun x => (‖x - stepCentre m 0‖ ^ 2 - stepRadius m ^ 2) * G x :=
      funext fun x => by
        simp only [stepFun, roundFun, hG, sub_zero,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1)))]
        ring
    have h2 := fderiv_mul_apply_of_eq_zero (v := p) (hdiff (stepCentre m 0) (stepRadius m ^ 2))
      (G := G) ((hdiff 0 1).mul (hprod (Finset.univ.erase 0))) hi
    have h3 : HasFDerivAt (fun x : Plane => ‖x - stepCentre m 0‖ ^ 2 - stepRadius m ^ 2) _ p :=
      ((hasFDerivAt_id p).sub_const (stepCentre m 0)).norm_sq.sub_const _
    rw [← he, h3.fderiv] at h2
    have hG0 : G p < 0 := by
      refine mul_neg_of_neg_of_pos ?_ (Finset.prod_pos fun j hj => sub_pos.2 (pow_lt_pow_left₀
        (h.lt_norm_sub_of_le (Finset.ne_of_mem_erase hj).symm hn.le) hr.le two_ne_zero))
      rw [sub_zero]
      exact sub_neg.2 (pow_lt_one₀ (norm_nonneg p) (h.norm_lt_one_of_le hn.le) two_ne_zero)
    have h4 : (p 0 - 1 / 2) * p 0 + p 1 * p 1 = inner ℝ (p - stepCentre m 0) p := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    have h5 : 0 ≤ inner ℝ (p - stepCentre m 0) p := by
      have h6 : fderiv ℝ (stepFun m) p p = 2 * inner ℝ (p - stepCentre m 0) p * G p := by
        rw [h2]
        simp [two_mul, -map_sub]
      by_contra h7
      nlinarith [mul_pos_of_neg_of_neg (not_le.1 h7) hG0]
    have h8 : (p 0 - 1 / 2) ^ 2 + p 1 ^ 2 = stepRadius m ^ 2 := by
      have := sub_eq_zero.1 hi
      rw [plane_norm_sq] at this
      simpa using this
    rw [← h4] at h5
    constructor
    · nlinarith
    · have h9 : |p 1| ≤ stepRadius m := abs_le_of_sq_le_sq (by nlinarith) hr.le
      nlinarith

/-- **There is a cut function.** -/
theorem exists_isCut (m : ℕ) : ∃ g, IsCut m g := by
  have hr := stepRadius_pos m
  have hr' := stepRadius_le m
  have hf : ContDiff ℝ ∞ (stepFun m) := (isDefining_step m).contDiff
  have hc : ∀ i : Fin 2, Continuous fun q : Plane => q i :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  obtain ⟨C, hC⟩ := (isDefining_step m).isCompact.exists_bound_of_continuousOn
    hf.continuous.continuousOn
  set V : Set Plane := {p | 1 / 2 - stepRadius m / 4 < p 0 ∧ |p 1| < 3 * stepRadius m * p 0}
  set L : Set Plane := {p | stepFun m p ≤ 0} ∩ (thinWedge m ∩
    {p | fderiv ℝ (stepFun m) p p ≤ 0} ∩ Vᶜ)
  have hdc : Continuous fun p : Plane => fderiv ℝ (stepFun m) p p :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_id
  have hL : IsCompact L := by
    refine (isDefining_step m).isCompact.inter_right ((((isClosed_le continuous_const (hc 0)).inter
      (isClosed_le (hc 1).abs (continuous_const.mul (hc 0)))).inter
        (isClosed_le hdc continuous_const)).inter ?_)
    exact ((isOpen_lt continuous_const (hc 0)).inter
      (isOpen_lt (hc 1).abs (continuous_const.mul (hc 0)))).isClosed_compl
  have hneg : ∀ p ∈ L, stepFun m p < 0 := fun p hp => lt_of_le_of_ne hp.1 fun h0 =>
    hp.2.2 (mem_middle_of_fderiv_nonpos hp.2.1.1.1 h0 hp.2.1.2)
  obtain ⟨C', hC'⟩ := hL.exists_bound_of_continuousOn
    (f := fun p => -fderiv ℝ (stepFun m) p p / (p 0 * -stepFun m p))
    (hdc.neg.continuousOn.div ((hc 0).mul hf.continuous.neg).continuousOn fun p hp =>
      (mul_pos (by linarith [hp.2.1.1.1]) (neg_pos.2 (hneg p hp))).ne')
  set K : ℝ := max C' 0 + 1 with hK
  set A : ℝ := max C 0 + 1 with hA
  have hK0 : 0 < K := by positivity
  have hA0 : 0 < A := by positivity
  refine ⟨fun p => stepFun m p + A * cutBump m K p,
    hf.add (contDiff_const.mul (contDiff_cutBump m K)),
    fun p => le_add_of_nonneg_right (mul_nonneg hA0.le (cutBump_nonneg p)),
    fun p hp => by rw [cutBump_eq_zero hp, mul_zero, add_zero], fun p h0 h1 => ?_,
    fun p hp hg => ?_, fun p => by rw [stepFun_flipY, cutBump_flipY]⟩
  · rw [cutBump_eq_exp h0 h1]
    have h2 : A * 1 ≤ A * Real.exp (K * p 0) := mul_le_mul_of_nonneg_left
      (Real.one_le_exp (mul_nonneg hK0.le (by linarith))) hA0.le
    rcases le_or_gt (stepFun m p) 0 with h3 | h3
    · have h4 := hC p h3
      rw [Real.norm_eq_abs, abs_le] at h4
      linarith [le_max_left C 0]
    · linarith
  · have hp0 : 0 < p 0 := by linarith [hp.1]
    have hfp : stepFun m p ≤ 0 := by
      have := mul_nonneg hA0.le (cutBump_nonneg (m := m) (K := K) p)
      linarith
    have hd : fderiv ℝ (fun p => stepFun m p + A * cutBump m K p) p p =
        fderiv ℝ (stepFun m) p p + A * fderiv ℝ (cutBump m K) p p := by
      rw [((hf.differentiable (by simp) p).hasFDerivAt.fun_add
        (((contDiff_cutBump m K).differentiable (by simp) p).hasFDerivAt.const_mul A)).fderiv]
      simp
    rw [hd]
    have h1 := mul_le_mul_of_nonneg_left (mul_cutBump_le_fderiv (m := m) (K := K) hp0) hA0.le
    have h2 : A * cutBump m K p = -stepFun m p := by linarith
    have h3 : A * (K * p 0 * cutBump m K p) = K * (p 0 * -stepFun m p) := by
      rw [← h2]
      ring
    rcases le_or_gt (fderiv ℝ (stepFun m) p p) 0 with h4 | h4
    · by_cases h5 : p ∈ V
      · -- no zero in the middle of the wedge
        exfalso
        rw [cutBump_eq_exp h5.1.le h5.2.le] at h2
        have h6 := hC p hfp
        rw [Real.norm_eq_abs, abs_le] at h6
        have h7 : A * 1 ≤ A * Real.exp (K * p 0) := mul_le_mul_of_nonneg_left
          (Real.one_le_exp (mul_nonneg hK0.le hp0.le)) hA0.le
        linarith [le_max_left C 0]
      · have hpL : p ∈ L := ⟨hfp, ⟨hp, h4⟩, h5⟩
        have hpos : 0 < p 0 * -stepFun m p := mul_pos hp0 (neg_pos.2 (hneg p hpL))
        have h6 := hC' p hpL
        rw [Real.norm_eq_abs, abs_le, le_div_iff₀ hpos, div_le_iff₀ hpos] at h6
        nlinarith [le_max_left C' 0]
    · have h5 : 0 ≤ K * (p 0 * -stepFun m p) :=
        mul_nonneg hK0.le (mul_nonneg hp0.le (neg_nonneg.2 hfp))
      linarith

namespace IsCut

variable {g : Plane → ℝ} (hg : IsCut m g)

include hg in
/-- Off the closed region of the cut the two functions agree nearby. -/
theorem eventually_eq {p : Plane}
    (hp : p 0 < 1 / 2 - stepRadius m / 2 ∨ 4 * stepRadius m * p 0 < |p 1|) :
    g =ᶠ[𝓝 p] stepFun m := by
  have hc : ∀ i : Fin 2, Continuous fun q : Plane => q i :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  rcases hp with hp | hp
  · filter_upwards [(hc 0).continuousAt.eventually_lt_const hp] with q hq
    exact hg.eq_of q (.inl hq.le)
  · filter_upwards [((continuous_const.mul (hc 0)).continuousAt.eventually_lt
      (hc 1).abs.continuousAt hp)] with q hq
    exact hg.eq_of q (.inr hq.le)

include hg in
/-- The cut function defines a planar domain. -/
theorem isDefining : IsDefining g where
  contDiff := hg.contDiff
  fderiv_ne_zero p hp := by
    by_cases hpw : p ∈ thinWedge m
    · intro h0
      have := hg.fderiv_pos p hpw hp
      rw [h0, zero_apply] at this
      exact lt_irrefl _ this
    · have hr := stepRadius_pos m
      have he := hg.eventually_eq (p := p) (by
        by_cases h0 : p 0 < 1 / 2 - stepRadius m / 2
        · exact .inl h0
        · refine .inr ?_
          have h1 : 1 / 4 ≤ p 0 := by linarith [not_lt.1 h0, stepRadius_le m]
          have h2 := not_le.1 fun h => hpw ⟨h1, h⟩
          nlinarith)
      rw [he.fderiv_eq]
      exact (isDefining_step m).fderiv_ne_zero p (he.eq_of_nhds ▸ hp)
  isCompact := (isDefining_step m).isCompact.of_isClosed_subset
    (isClosed_le hg.contDiff.continuous continuous_const) fun p hp => (hg.le p).trans hp

end IsCut

end HandleCalculus
