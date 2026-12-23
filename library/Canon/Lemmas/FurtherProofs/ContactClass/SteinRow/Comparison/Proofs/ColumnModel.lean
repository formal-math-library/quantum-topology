/-
A half-space with a column about an axis in its edge is isotopic to the model of a birth.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.TubeModel

/-!
# A column beside an axis

Let the axis `x = z = 0` lie in the edge of the half-space `z < 0`.  The half-planes from the axis
turn through the other half-space, and a disc in one of them sweeps a column which joins the
half-space to itself.  The half-space with this column is isotopic to the sublevel of the model of a
birth, by an isotopy with compact support.

## Main definitions

* `FurtherProofs.ContactClass.axisColumn`: the function that is negative on the half-space with
  the column.

## Main results

* `FurtherProofs.ContactClass.exists_isotopy_height_column`: the isotopy.
-/

open Set Function Real Filter Canon.BirthModel Bridge.HeegaardStable
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

/-- The equation of the disc in each half-plane from the axis. -/
def columnGap (y : Space) : ℝ := (y 2 ^ 2 + y 0 ^ 2 - 1) ^ 2 + y 1 ^ 2 - 1 / 16

/-- The sine of the height of the column over a point of the half-plane, more than `1` inside the
disc. -/
def columnSine (u : ℝ) : ℝ := (1 - u) * (1 - smoothTransition (32 * u - 1))

/-- The function that is negative on the lower half-space with the column. -/
def axisColumn (y : Space) : ℝ := y 2 - √(y 2 ^ 2 + y 0 ^ 2) * columnSine (columnGap y)

theorem columnSine_of_le {u : ℝ} (hu : u ≤ 1 / 32) : columnSine u = 1 - u := by
  simp [columnSine, smoothTransition.zero_of_nonpos (show 32 * u - 1 ≤ 0 by linarith)]

theorem columnSine_of_ge {u : ℝ} (hu : 1 / 16 ≤ u) : columnSine u = 0 := by
  simp [columnSine, smoothTransition.one_of_one_le (show 1 ≤ 32 * u - 1 by linarith)]

theorem columnSine_nonneg (u : ℝ) : 0 ≤ columnSine u := by
  rcases le_total u 1 with hu | hu
  · exact mul_nonneg (by linarith) (sub_nonneg.2 (smoothTransition.le_one _))
  · exact (columnSine_of_ge (by linarith)).ge

/-- Outside the disc the sine is less than `1`. -/
theorem columnSine_lt_one {u : ℝ} (hu : 0 < u) : columnSine u < 1 := by
  rcases le_total u (1 / 32) with h | h
  · rw [columnSine_of_le h]
    linarith
  · have h1 := smoothTransition.nonneg (32 * u - 1)
    have h2 := smoothTransition.le_one (32 * u - 1)
    rw [columnSine]
    nlinarith

theorem contDiff_columnGap : ContDiff ℝ ∞ columnGap := by
  unfold columnGap
  fun_prop

theorem contDiff_columnSine : ContDiff ℝ ∞ columnSine :=
  (contDiff_const.sub contDiff_id).mul (contDiff_const.sub
    (smoothTransition.contDiff.comp (by fun_prop)))

/-- Near the axis and far from it the column is not felt. -/
theorem axisColumn_eq {y : Space} (hy : 1 / 16 ≤ columnGap y) : axisColumn y = y 2 := by
  rw [axisColumn, columnSine_of_ge hy, mul_zero, sub_zero]

theorem contDiff_axisColumn : ContDiff ℝ ∞ axisColumn := contDiff_iff_contDiffAt.2 fun y => by
  by_cases hy : y 2 ^ 2 + y 0 ^ 2 = 0
  · have h1 : 1 / 16 < columnGap y := by
      rw [columnGap, hy]
      nlinarith [sq_nonneg (y 1)]
    have h2 : ContDiffAt ℝ ∞ (fun q : Space => q 2) y := by fun_prop
    exact h2.congr_of_eventuallyEq ((contDiff_columnGap.continuous.continuousAt.eventually_const_lt
      h1).mono fun q hq => axisColumn_eq hq.le)
  · have h1 : ContDiffAt ℝ ∞ (fun q : Space => √(q 2 ^ 2 + q 0 ^ 2)) y :=
      ContDiffAt.sqrt (by fun_prop) hy
    have h2 : ContDiffAt ℝ ∞ (fun q : Space => q 2) y := by fun_prop
    exact h2.sub (h1.mul (contDiff_columnSine.comp contDiff_columnGap).contDiffAt)

/-- The rounded union of the half-space with the round tube. -/
theorem rounded_one (h : ℝ → ℝ) (y : Space) : rounded h 1 y = y 2 - h (y 2 - columnGap y) := by
  simp only [rounded, oval, roundOval, argument, columnGap]
  ring_nf

/-- Far from the axis neither the tube nor the column is felt. -/
theorem eq_of_lt_norm {h : ℝ → ℝ} (hh : IsRamp h) {y : Space} (hy : 3 < ‖y‖) :
    rounded h 1 y = y 2 ∧ axisColumn y = y 2 := by
  have h1 : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h2 : 9 < y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by nlinarith
  have h3 : 1 / 16 ≤ columnGap y := by
    rw [columnGap]
    nlinarith [sq_nonneg (y 2 ^ 2 + y 0 ^ 2 - 3 / 2)]
  have h4 : y 2 - columnGap y ≤ -(1 / 16) := by
    rw [columnGap]
    nlinarith [sq_nonneg (y 2 ^ 2 + y 0 ^ 2 - 7 / 4), sq_nonneg (y 2 - 1), sq_nonneg (y 0)]
  exact ⟨by rw [rounded_one, hh.eq_zero _ h4, sub_zero], axisColumn_eq h3⟩

/-- A function whose derivative vanishes at a point is stationary along curves through it. -/
private theorem eq_zero_of_curve {F : Space → ℝ} {y : Space} (hF : DifferentiableAt ℝ F y)
    (h0 : fderiv ℝ F y = 0) {γ : ℝ → Space} {v : Space} (hγ : HasDerivAt γ v 0) (hγ0 : γ 0 = y)
    {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) (he : ∀ᶠ t in 𝓝 0, F (γ t) = f t) : d = 0 := by
  have h1 := hF.hasFDerivAt
  rw [h0, ← hγ0] at h1
  exact (hf.congr_of_eventuallyEq he).unique (h1.comp_hasDerivAt (0 : ℝ) hγ)

/-- Between the half-space with the round tube and the one with the column zero stays regular. -/
theorem interp_axisColumn_regular {h : ℝ → ℝ} (hh : IsRamp h) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : Space} (h0 : interp (rounded h 1) axisColumn (s, y) = 0) :
    fderiv ℝ (fun q => interp (rounded h 1) axisColumn (s, q)) y ≠ 0 := by
  rcases hs.1.eq_or_lt with rfl | hs0
  · have e : (fun q => interp (rounded h 1) axisColumn (0, q)) = rounded h 1 := by
      funext q
      simp [interp]
    rw [e]
    exact rounded_regular hh ⟨zero_le_one, le_rfl⟩ (by simpa [interp] using h0)
  have hr : ContDiff ℝ ∞ (rounded h 1) := by
    rw [show rounded h 1 = _ from funext (rounded_one h)]
    have := hh.contDiff
    have := contDiff_columnGap
    fun_prop
  have hF : DifferentiableAt ℝ (fun q => interp (rounded h 1) axisColumn (s, q)) y :=
    ((hr.differentiable (by simp) y).const_mul (1 - s)).add
      ((contDiff_axisColumn.differentiable (by simp) y).const_mul s)
  intro hd
  have hx : y 0 = 0 := by
    -- turning about the axis
    set u : Space := !₂[y 0, 0, y 2]
    set v : Space := !₂[-y 2, 0, y 0]
    let γ : ℝ → Space := fun t => !₂[0, y 1, 0] + cos t • u + sin t • v
    have hγ : HasDerivAt γ v 0 :=
      ((((hasDerivAt_cos 0).smul_const u).const_add _).add
        ((hasDerivAt_sin 0).smul_const v)).congr_deriv (by simp)
    have hγt : ∀ t, γ t 0 = y 0 * cos t - y 2 * sin t ∧ γ t 1 = y 1 ∧
        γ t 2 = y 0 * sin t + y 2 * cos t := fun t => by
      refine ⟨?_, ?_, ?_⟩ <;> simp [γ, u, v] <;> ring
    have hγy : γ 0 = y := by
      ext i
      fin_cases i <;> simp [γ, u, v]
    have hrad : ∀ t, γ t 2 ^ 2 + γ t 0 ^ 2 = y 2 ^ 2 + y 0 ^ 2 := fun t => by
      rw [(hγt t).1, (hγt t).2.2]
      linear_combination (y 0 ^ 2 + y 2 ^ 2) * sin_sq_add_cos_sq t
    have hgap : ∀ t, columnGap (γ t) = columnGap y := fun t => by
      rw [columnGap, hrad, (hγt t).2.1]
      rfl
    have hγ2 : HasDerivAt (fun t => γ t 2) (y 0) 0 := by
      have h1 := ((hasDerivAt_sin 0).const_mul (y 0)).fun_add ((hasDerivAt_cos 0).const_mul (y 2))
      simpa [hγt] using h1
    have h1 : HasDerivAt (fun t => (1 - s) * (γ t 2 - h (γ t 2 - columnGap y)) +
        s * (γ t 2 - √(y 2 ^ 2 + y 0 ^ 2) * columnSine (columnGap y)))
          ((1 - s) * (y 0 - deriv h (y 2 - columnGap y) * y 0) + s * y 0) 0 :=
      ((hγ2.fun_sub ((hh.hasDerivAt _).comp_of_eq (0 : ℝ) (hγ2.sub_const _)
        (by rw [hγy]))).const_mul (1 - s)).fun_add ((hγ2.sub_const _).const_mul s)
    have h2 := eq_zero_of_curve hF hd hγ hγy h1 (Eventually.of_forall fun t => by
      simp only [interp, rounded_one, axisColumn, hrad, hgap])
    have h3 := (hh.deriv_mem (y 2 - columnGap y)).2
    have h4 : y 0 * ((1 - s) * (1 - deriv h (y 2 - columnGap y)) + s) = 0 := by linarith
    refine (mul_eq_zero.1 h4).resolve_right (ne_of_gt ?_)
    linarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 h3)]
  have h0' : (1 - s) * (y 2 - h (y 2 - columnGap y)) +
      s * (y 2 - √(y 2 ^ 2 + y 0 ^ 2) * columnSine (columnGap y)) = 0 := by
    simpa only [interp, rounded_one, axisColumn] using h0
  have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  have hg : columnGap y = (y 2 ^ 2 - 1) ^ 2 + y 1 ^ 2 - 1 / 16 := by
    rw [columnGap, hx]
    ring
  have hgc := contDiff_columnGap.continuous
  rcases lt_trichotomy (y 2) 0 with hz | hz | hz
  · have h1 := hh.nonneg (y 2 - columnGap y)
    have h2 := mul_nonneg (sqrt_nonneg (y 2 ^ 2 + y 0 ^ 2)) (columnSine_nonneg (columnGap y))
    nlinarith
  · -- at the axis the function is the height
    have h1 : 7 / 8 < columnGap y := by
      rw [hg, hz]
      nlinarith [sq_nonneg (y 1)]
    let γ : ℝ → Space := fun t => y + t • unitVec 2
    have hγ : HasDerivAt γ (unitVec 2) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (unitVec 2)).const_add y).congr_deriv (one_smul ℝ _)
    have hγc : ContinuousAt γ 0 := hγ.continuousAt
    have hγ0 : γ 0 = y := by simp [γ]
    have hγ2 : ∀ t, γ t 2 = t := fun t => by simp [γ, hz]
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), 7 / 8 < columnGap (γ t) :=
      (hgc.continuousAt.comp hγc).eventually_const_lt (by rwa [comp_apply, hγ0])
    refine one_ne_zero (α := ℝ) (eq_zero_of_curve hF hd hγ hγ0 (hasDerivAt_id 0) ?_)
    filter_upwards [h2, gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with t h3 h4
    simp only [interp, rounded_one, axisColumn_eq (show 1 / 16 ≤ columnGap (γ t) by linarith), hγ2,
      hh.eq_zero (t - columnGap (γ t)) (by linarith), id_eq]
    ring
  · have hrad : √(y 2 ^ 2 + y 0 ^ 2) = y 2 := by simp [hx, sqrt_sq hz.le]
    rw [hrad] at h0'
    rcases lt_trichotomy (columnGap y) 0 with hgap | hgap | hgap
    · -- inside the disc
      have h1 := hh.self_le (y 2 - columnGap y)
      rw [columnSine_of_le (by linarith)] at h0'
      have h2 : y 2 * columnGap y < 0 := mul_neg_of_pos_of_neg hz hgap
      nlinarith
    · -- on its edge
      have h34 : 3 / 4 ≤ y 2 ^ 2 := by
        rw [hg] at hgap
        nlinarith [sq_nonneg (y 1), sq_nonneg (y 2 ^ 2 - 1)]
      have h78 : 3 / 4 ≤ y 2 := by nlinarith
      set c := (y 2 ^ 2 - 1) / (2 * y 2) with hc
      let v : Space := !₂[0, y 1, c]
      let γ : ℝ → Space := fun t => y + t • v
      have hγ : HasDerivAt γ v 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y).congr_deriv (one_smul ℝ _)
      have hγ0 : γ 0 = y := by simp [γ]
      have hγt : ∀ t, γ t 0 = 0 ∧ γ t 1 = y 1 + t * y 1 ∧ γ t 2 = y 2 + t * c := fun t => by
        simp [γ, v, hx]
      have hz' : HasDerivAt (fun t => γ t 2) c 0 := by
        simpa [hγt] using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add (y 2)
      have hy' : HasDerivAt (fun t => γ t 1) (y 1) 0 := by
        simpa [hγt] using ((hasDerivAt_id (0 : ℝ)).mul_const (y 1)).const_add (y 1)
      have hc2 : 2 * y 2 * c = y 2 ^ 2 - 1 := by
        rw [hc]
        field_simp
      have hP : HasDerivAt (fun t => columnGap (γ t)) (1 / 8) 0 := by
        have h1 := ((((hz'.fun_pow 2).sub_const 1).fun_pow 2).fun_add (hy'.fun_pow 2)).sub_const
          (1 / 16)
        refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
        · rw [hg] at hgap
          rw [hγ0]
          norm_num
          linear_combination 2 * (y 2 ^ 2 - 1) * hc2 + 2 * hgap
        · simp [columnGap, hγt]
      have h1 := hP.fun_mul ((hz'.const_mul s).const_add (1 - s))
      refine (eq_zero_of_curve hF hd hγ hγ0 h1 ?_).not_gt ?_
      · have h2 := hP.continuousAt
        have h3 := hz'.continuousAt
        filter_upwards [h2.eventually_lt_const (u := 1 / 32) (by simp only [hγ0, hgap]; norm_num),
          h3.eventually_const_lt (u := 1 / 2) (by simp only [hγ0]; linarith)] with t h4 h5
        simp only [interp, rounded_one, axisColumn, columnSine_of_le h4.le,
          hh.eq_self (γ t 2 - columnGap (γ t)) (by linarith), (hγt t).1]
        rw [zero_pow two_ne_zero, add_zero, sqrt_sq (by linarith)]
        ring
      · rw [hγ0, hgap, zero_mul, add_zero]
        nlinarith
    · -- outside the disc
      have h1 := columnSine_lt_one hgap
      have h2 : 0 ≤ y 2 - h (y 2 - columnGap y) := by
        rcases le_total (1 / 16) (y 2 - columnGap y) with h3 | h3
        · rw [hh.eq_self _ h3]
          linarith
        · rcases le_total (1 / 16) (y 2) with h4 | h4
          · linarith [hh.le_of_le h3]
          · rw [hh.eq_zero _ (by rw [hg]; nlinarith [sq_nonneg (y 1)])]
            linarith
      nlinarith [mul_pos hs0 (mul_pos hz (sub_pos.2 h1))]

/-- **The half-space with a column about an axis in its edge is isotopic to the model of a birth.**
A smooth isotopy of space with compact support carries the negative and zero sets of the level with
a birth onto those of the column in the coordinates. -/
theorem exists_isotopy_height_column :
    ∃ (R : ℝ) (ψ χ : ℝ → Space → Space), ContDiff ℝ ∞ (uncurry ψ) ∧ ContDiff ℝ ∞ (uncurry χ) ∧
      (∀ p, ψ 0 p = p) ∧ (∀ t p, χ t (ψ t p) = p) ∧ (∀ t p, ψ t (χ t p) = p) ∧
      (∀ t p, R ≤ ‖p‖ → ψ t p = p) ∧
      ∀ p, (axisColumn (modelCoord (ψ 1 p)) < 0 ↔ height 1 (-1) 0 p < 0) ∧
        (axisColumn (modelCoord (ψ 1 p)) = 0 ↔ height 1 (-1) 0 p = 0) := by
  set h : ℝ → ℝ := fun x => scale * ramp (x / scale)
  have hh : IsRamp h := isRamp_ramp.rescale scale_pos scale_bounds.2.1
  have hr : ContDiff ℝ ∞ (rounded h 1) := by
    rw [show rounded h 1 = _ from funext (rounded_one h)]
    have := hh.contDiff
    have := contDiff_columnGap
    fun_prop
  have hF : ContDiff ℝ ∞ fun z : ℝ × Space => cutRounded h z.1 z.2 := by
    have := contDiff_cubicRoot
    have := hh.contDiff
    have : ContDiff ℝ ∞ (roundingCut : Space → ℝ) := roundingCut.contDiff
    simp only [cutRounded, oval, bendOval, roundOval, tubeProfile, argument]
    fun_prop
  obtain ⟨ψ, χ, hψ, hχ, hψ0, hψl, hψr, hψf, hψs⟩ := exists_isotopy_height_tubeFun
  obtain ⟨φ, φ', hφ, hφ', hφ0, hφl, hφr, hφf, hφs⟩ := exists_isotopy_of_regular_family hF
    (R := 14) (by norm_num) (fun s y hy => by
      simp [cutRounded, roundingCut.zero_of_le_dist
        (x := y) (by simpa [dist_eq_norm, roundingCut] using hy.le)])
    fun s hs y hy => cutRounded_regular hh hs hy
  obtain ⟨θ, θ', hθ, hθ', hθ0, hθl, hθr, hθf, hθs⟩ := exists_isotopy_of_regular_family
    (contDiff_interp hr contDiff_axisColumn) (R := 3) (by norm_num)
    (fun s y hy => by
      obtain ⟨h1, h2⟩ := eq_of_lt_norm hh hy
      simp [interp, h1, h2]
      ring) fun s hs y hy => interp_axisColumn_regular hh hs hy
  -- far away nothing moves
  obtain ⟨R, hR⟩ : ∃ R, ∀ p, R ≤ ‖p‖ → 47 ≤ ‖p‖ ∧ 15 ≤ ‖modelCoord p‖ := by
    obtain ⟨R, hR⟩ := (modelCoord.isCompact_preimage.2
      (isCompact_closedBall (0 : Space) 15)).isBounded.exists_norm_le
    refine ⟨max 47 (R + 1), fun p hp => ⟨(le_max_left _ _).trans hp, ?_⟩⟩
    by_contra! h1
    linarith [hR p (by simpa using h1.le), (le_max_right 47 (R + 1)).trans hp]
  have hc := contDiff_modelCoord
  have hc' := contDiff_modelCoord_symm
  refine ⟨R, fun t p => modelCoord.symm (θ t (φ t (modelCoord (ψ t p)))),
    fun t p => χ t (modelCoord.symm (φ' t (θ' t (modelCoord p)))), ?_, ?_, fun p => ?_,
    fun t p => ?_, fun t p => ?_, fun t p hp => ?_, fun p => ?_⟩
  · exact hc'.comp (hθ.comp (contDiff_fst.prodMk
      (hφ.comp (contDiff_fst.prodMk (hc.comp hψ)))))
  · exact hχ.comp (contDiff_fst.prodMk (hc'.comp (hφ'.comp (contDiff_fst.prodMk
      (hθ'.comp (contDiff_fst.prodMk (hc.comp contDiff_snd)))))))
  · simp [hψ0, hφ0, hθ0]
  · simp [hθl, hφl, hψl]
  · simp [hθr, hφr, hψr]
  · obtain ⟨h1, h2⟩ := hR p hp
    change modelCoord.symm (θ t (φ t (modelCoord (ψ t p)))) = p
    rw [hψf t p h1, hφf t _ (by linarith), hθf t _ (by linarith), Homeomorph.symm_apply_apply]
  · have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    obtain ⟨a1, a2⟩ := hψs p
    obtain ⟨b1, b2⟩ := tubeFun_sign (ψ 1 p)
    obtain ⟨c1, c2⟩ := hφs (modelCoord (ψ 1 p))
    obtain ⟨d1, d2⟩ := cutRounded_sign hh hI0 (modelCoord (ψ 1 p))
    obtain ⟨k1, k2⟩ := cutRounded_sign hh hI1 (φ 1 (modelCoord (ψ 1 p)))
    obtain ⟨l1, l2⟩ := hθs (φ 1 (modelCoord (ψ 1 p)))
    simp only [interp, sub_zero, sub_self, one_mul, zero_mul, add_zero, zero_add] at l1 l2
    rw [rounded_zero] at d1 d2
    have hmul : ∀ r : ℝ, scale * r < 0 ↔ r < 0 := fun r => smul_neg_iff_of_pos_left scale_pos
    have hmul0 : ∀ r : ℝ, scale * r = 0 ↔ r = 0 := fun r => by simp [scale_pos.ne']
    simp only [Homeomorph.apply_symm_apply]
    exact ⟨(l1.trans k1.symm).trans (c1.trans (((d1.trans (hmul _)).trans b1.symm).trans a1)),
      (l2.trans k2.symm).trans (c2.trans (((d2.trans (hmul0 _)).trans b2.symm).trans a2))⟩

end FurtherProofs.ContactClass

end
