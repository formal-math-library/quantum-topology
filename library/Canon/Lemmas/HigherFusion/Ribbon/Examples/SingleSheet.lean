import Canon.Lemmas.HigherFusion.Ribbon.Examples.LinearSheets
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Shrinking

/-!
# Flat pictures with one point over the centre

Flat data of the square in itself with one point over the centre of the gap are stretched until
they lie near that point, there joined by straight lines to their derivative, and the derivative is
moved to the centre.  So they have the element of linear data of their orientation.

## Main results

* `HigherFusion.gapMiddle_square`: the centre and the half widths of the gap of the square.
* `HigherFusion.GroupExample.IsNatural.exists_linearValue`: the element of one sheet.
-/

open Set Filter Topology CategoryTheory HigherBord
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

/-- The gap of the square is the open unit ball of the largest coordinate. -/
theorem mem_squareGap_iff {x : Fin 2 → ℝ} : x ∈ squareGap ↔ ‖x‖ < 1 := by
  simp [squareGap, pi_norm_lt_iff, Real.norm_eq_abs, abs_lt]

/-- The centre and the half widths of the gap of the square. -/
theorem gapMiddle_square {k : Fin ((square 0).dim + 1)} {y : Fin 2 → ℝ} (hy : y ∈ squareGap) :
    (square 0).gapMiddle k y = 0 ∧ (square 0).gapRadius k y = 1 := by
  obtain ⟨q, hq⟩ := Cell.exists_inGap_vertex (targetPoint_square_mem hy k)
  have hends : ∀ i, ((square 0).I i.castSucc).b (q i).castSucc (ExtSimplex.vertex k) = -1 ∧
      ((square 0).I i.castSucc).a (q i).succ (ExtSimplex.vertex k) = 1 := fun i => by
    have hv : (q i : ℕ) = 0 := by
      have h1 := (q i).2
      have h2 : (square 0).len i.castSucc = 1 := by fin_cases i <;> rfl
      omega
    change 4 * (((q i).castSucc : ℕ) : ℝ) - 1 = -1 ∧ 4 * (((q i).succ : ℕ) : ℝ) - 3 = 1
    rw [Fin.val_castSucc, Fin.val_succ, hv]
    norm_num
  rw [hq.gapMiddle_eq.1, hq.gapMiddle_eq.2]
  constructor <;> funext i <;> simp only [Cell.gapCentre, (hends i).1, (hends i).2] <;> norm_num

/-- The middle of the heights of the square. -/
theorem slabMiddle_square {k : Fin ((square 0).dim + 1)} {z : ℝ} (hz : z ∈ Icc (-3 : ℝ) (-1)) :
    (square 0).slabMiddle k z = -2 := by
  rw [Cell.slabMiddle_eq (j := 0) (k := k) ?_]
  · change (4 * ((0 : ℕ) : ℝ) - 3 + (4 * ((0 : ℕ) : ℝ) - 1)) / 2 = -2
    norm_num
  · change z ∈ Icc (4 * ((0 : ℕ) : ℝ) - 3) (4 * ((0 : ℕ) : ℝ) - 1)
    norm_num
    exact hz

/-- A matrix near the unit, mixed with the unit, has positive determinant. -/
theorem det_mix_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ i j, |M i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < 1 / 4) {a s : ℝ} (ha : 0 ≤ a)
    (hs : 0 ≤ s) (has : 0 < a + s) : 0 < (a • M + s • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
  have h00 := abs_lt.1 (hM 0 0)
  have h11 := abs_lt.1 (hM 1 1)
  have h01 := abs_lt.1 (hM 0 1)
  have h10 := abs_lt.1 (hM 1 0)
  simp at h00 h11 h01 h10
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_eq, Matrix.one_apply_ne zero_ne_one, Matrix.one_apply_ne one_ne_zero,
    mul_one, mul_zero, add_zero]
  have e1 : 3 / 4 * (a + s) ≤ a * M 0 0 + s := by nlinarith
  have e2 : 3 / 4 * (a + s) ≤ a * M 1 1 + s := by nlinarith
  have e3 : |a * M 0 1| ≤ 1 / 4 * (a + s) := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have e4 : |a * M 1 0| ≤ 1 / 4 * (a + s) := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have e5 := mul_le_mul e3 e4 (abs_nonneg _) (by linarith)
  rw [← abs_mul] at e5
  nlinarith [le_abs_self (a * M 0 1 * (a * M 1 0)), mul_le_mul e1 e2 (by linarith) (by linarith)]

namespace FlatSheets

variable (D : FlatSheets (square 0))

/-- The derivative of flat data as a matrix. -/
def jacobian (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (D.frame x 0).submatrix Fin.castSucc Fin.castSucc

/-- The derivative of flat data. -/
theorem jacobian_spec {x : Fin 2 → ℝ} (hx : x ∈ D.U) :
    (D.jacobian x).det ≠ 0 ∧ D.frame x 0 = blockMatrix (D.jacobian x) 0 ∧
      HasFDerivAt D.φ (Matrix.toLin' (D.jacobian x)).toContinuousLinearMap x := by
  obtain ⟨L, hL, hf, hd, -⟩ := D.deriv x hx
  rw [show D.jacobian x = L by rw [jacobian, hf, submatrix_blockMatrix]]
  exact ⟨hL, hf, hd⟩

/-- The derivative depends continuously on the point. -/
theorem continuousOn_jacobian : ContinuousOn D.jacobian D.U :=
  (show Continuous fun A : Matrix (Fin 3) (Fin 3) ℝ =>
      A.submatrix (Fin.castSucc : Fin 2 → Fin 3) Fin.castSucc by fun_prop).comp_continuousOn
    (D.continuous_frame.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨hx, mem_univ _⟩)

end FlatSheets

namespace GroupExample

variable {A : Type} [AddCommGroup A]

/-- Flat data with one point over the centre have the element of linear data of their
orientation. -/
theorem IsNatural.exists_linearValue {δ : Family A (square 0)} (h : IsNatural δ)
    (D : FlatSheets (square 0)) {p : Fin 2 → ℝ} (hp : p ∈ D.U) (hp0 : D.φ p = 0)
    (huniq : ∀ x ∈ D.U, D.φ x = 0 → x = p) :
    ∃ a : LinearFrame, squareValue δ D = squareValue δ a.sheets ∧
      0 < a.map.det * (D.jacobian p).det := by
  set L := D.jacobian p with hLdef
  obtain ⟨hLdet, -, hdp⟩ := D.jacobian_spec hp
  rw [← hLdef] at hLdet hdp
  let Lc := (Matrix.toLin' L).toContinuousLinearMap
  set N := ‖(Matrix.toLin' L⁻¹).toContinuousLinearMap‖ + 1 with hN
  have hN0 : 0 < N := by positivity
  have hinv : ∀ y, ‖y‖ ≤ N * ‖Lc y‖ := fun y => by
    have : Matrix.toLin' L⁻¹ (Lc y) = y := by
      simp only [Lc, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
          Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hLdet), Matrix.one_mulVec]
    calc ‖y‖ = ‖(Matrix.toLin' L⁻¹).toContinuousLinearMap (Lc y)‖ := by
          rw [LinearMap.coe_toContinuousLinearMap', this]
      _ ≤ ‖(Matrix.toLin' L⁻¹).toContinuousLinearMap‖ * ‖Lc y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ N * ‖Lc y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  -- a ball on which the data are nearly linear
  have hderiv : ∀ᶠ x in 𝓝 p, ‖fderiv ℝ D.φ x - Lc‖ ≤ 1 / (2 * N) := by
    have hc := (D.smooth.continuousOn_fderiv_of_isOpen D.isOpen (by simp)).continuousAt
      (D.isOpen.mem_nhds hp)
    have := hc.eventually (Metric.closedBall_mem_nhds _ (show (0 : ℝ) < 1 / (2 * N) by positivity))
    filter_upwards [this] with x hx
    rwa [dist_eq_norm, hdp.fderiv] at hx
  let mix : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun w =>
    ((1 - w.1) • D.jacobian w.2.1 + w.1 • L) * (D.jacobian w.2.2)⁻¹
  have hmix : ∀ w : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ), w.2.1 ∈ D.U → w.2.2 ∈ D.U →
      ContinuousAt mix w := fun w h1 h2 => by
    have hj := fun x (hx : x ∈ D.U) =>
      D.continuousOn_jacobian.continuousAt (D.isOpen.mem_nhds hx)
    refine ContinuousAt.mul (((continuousAt_const.sub continuousAt_fst).smul
      ((hj _ h1).comp (f := fun w : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) => w.2.1) (by fun_prop))).add
        (continuousAt_fst.smul continuousAt_const)) ?_
    exact (continuousAt_matrix_inv _ ((Ring.inverse_eq_inv' (G₀ := ℝ)) ▸
      continuousAt_inv₀ (D.jacobian_spec h2).1)).comp
        ((hj _ h2).comp (f := fun w : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) => w.2.2) (by fun_prop))
  have hdom : ∀ᶠ ab in 𝓝 (p, p), ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
      |mix (t, ab) i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < 1 / 4 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    have hc : ContinuousAt (fun z : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ =>
        |mix (z.2, z.1) i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j|) ((p, p), t) :=
      (((continuousAt_pi.1 (continuousAt_pi.1 ((hmix (t, p, p) hp hp).comp
        (f := fun z : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ => (z.2, z.1))
          (x := ((p, p), t)) (by fun_prop)) i) j)).sub continuousAt_const).abs
    refine hc.eventually_lt continuousAt_const ?_
    have e : mix (t, p, p) = 1 := by
      simp only [mix, ← hLdef, ← add_smul, sub_add_cancel, one_smul,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hLdet)]
    rw [e, sub_self, abs_zero]
    norm_num
  have hpnorm : ‖p‖ < 1 := mem_squareGap_iff.1 (D.mem_gap p hp)
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.1
    ((hderiv.and (D.isOpen.eventually_mem hp)))
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.1 hdom
  let r := min (min r₁ r₂) ((1 - ‖p‖) / 2)
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (by linarith)
  have hU : ∀ {x}, x ∈ Metric.ball p r → x ∈ D.U := fun hx =>
    (hball (lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_left _ _)))).2
  have hdom' : ∀ {a b}, a ∈ Metric.ball p r → b ∈ Metric.ball p r → ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
      |mix (t, a, b) i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < 1 / 4 := fun ha hb =>
    hball₂ (by
      rw [Prod.dist_eq]
      exact max_lt (lt_of_lt_of_le ha ((min_le_left _ _).trans (min_le_right _ _)))
        (lt_of_lt_of_le hb ((min_le_left _ _).trans (min_le_right _ _))))
  have hlow : ∀ x ∈ Metric.ball p r, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖x - p‖ ≤ 2 * N * ‖(1 - t) • D.φ x + t • Lc (x - p)‖ := fun x hx t ht => by
    have hmv : ‖D.φ x - D.φ p - Lc (x - p)‖ ≤ 1 / (2 * N) * ‖x - p‖ :=
      (convex_ball p r).norm_image_sub_le_of_norm_fderiv_le'
        (fun y hy => (D.jacobian_spec (hU hy)).2.2.differentiableAt)
        (fun y hy => (hball (lt_of_lt_of_le hy ((min_le_left _ _).trans (min_le_left _ _)))).1)
        (Metric.mem_ball_self hr) hx
    rw [hp0, sub_zero] at hmv
    have e : (1 - t) • D.φ x + t • Lc (x - p) =
        Lc (x - p) + (1 - t) • (D.φ x - Lc (x - p)) := by
      rw [smul_sub, sub_smul 1 t (Lc (x - p)), one_smul]
      abel
    have h2 : ‖(1 - t) • (D.φ x - Lc (x - p))‖ ≤ 1 / (2 * N) * ‖x - p‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans hmv
    have h3 : ‖Lc (x - p)‖ ≤ ‖(1 - t) • D.φ x + t • Lc (x - p)‖ +
        ‖(1 - t) • (D.φ x - Lc (x - p))‖ := by
      have := norm_sub_le (Lc (x - p) + (1 - t) • (D.φ x - Lc (x - p)))
        ((1 - t) • (D.φ x - Lc (x - p)))
      rw [add_sub_cancel_right] at this
      rwa [e]
    have h4 := (hinv (x - p)).trans (mul_le_mul_of_nonneg_left (h3.trans
      (add_le_add le_rfl h2)) hN0.le)
    have e2 : N * (1 / (2 * N) * ‖x - p‖) = ‖x - p‖ / 2 := by field_simp
    rw [mul_add, e2] at h4
    linarith
  -- stretching into the ball
  obtain ⟨κ₀, hκ₀, hsub⟩ := D.exists_shrink_subset (O := Metric.ball p r) Metric.isOpen_ball
    fun x hx => by
      rw [huniq x hx.1 (hx.2.trans (gapMiddle_square
        (mem_squareGap_of_targetPoint (D.mem_tubeSpace x hx.1))).1)]
      exact Metric.mem_ball_self hr
  set κ := max κ₀ (4 * N / r) with hκdef
  have hκ : 1 ≤ κ := hκ₀.trans (le_max_left _ _)
  have hκr : 4 * N ≤ κ * r := (div_le_iff₀ hr).1 (le_max_right _ _)
  have hfar : ∀ x ∈ Metric.ball p r, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖κ • ((1 - t) • D.φ x + t • Lc (x - p))‖ ≤ 1 → ‖x - p‖ ≤ r / 2 := fun x hx t ht hle => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)] at hle
    have := mul_le_mul_of_nonneg_left (hlow x hx t ht) (by linarith : (0 : ℝ) ≤ κ)
    nlinarith [norm_nonneg (x - p)]
  let mid : (Fin 2 → ℝ) × ℝ → Fin 2 → ℝ := fun v => (1 - v.2) • v.1 + v.2 • p
  let Φ : (Fin 2 → ℝ) × ℝ → Fin 2 → ℝ := fun v =>
    κ • ((1 - v.2) • D.φ v.1 + v.2 • Lc (v.1 - p))
  have hmid : ∀ x ∈ Metric.ball p r, ∀ t ∈ Icc (0 : ℝ) 1, mid (x, t) ∈ Metric.ball p r :=
    fun x hx t ht => convex_ball p r hx (Metric.mem_ball_self hr) (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel _ _)
  let V : Set ((Fin 2 → ℝ) × ℝ) := {v | v.1 ∈ Metric.ball p r ∧ mid v ∈ Metric.ball p r}
  have hV : IsOpen V := (Metric.isOpen_ball.preimage continuous_fst).inter
    (Metric.isOpen_ball.preimage (by fun_prop))
  have hΦc : ContinuousOn Φ V := fun v hv => by
    refine ContinuousAt.continuousWithinAt ?_
    have := (D.smooth.continuousOn.continuousAt (D.isOpen.mem_nhds (hU hv.1))).comp
      (continuous_fst.continuousAt (x := v))
    show ContinuousAt (fun v : (Fin 2 → ℝ) × ℝ =>
      κ • ((1 - v.2) • D.φ v.1 + v.2 • Lc (v.1 - p))) v
    exact (continuousAt_const (y := κ)).smul
        (((continuousAt_const.sub continuousAt_snd).smul this).add
      (continuousAt_snd.smul (Lc.continuous.comp
        (continuous_fst.sub continuous_const)).continuousAt))
  let H : FlatFamily (square 0) :=
    { vertex := 0
      U := V ∩ Φ ⁻¹' squareGap
      φ := Φ
      height := fun _ => -2
      frame := fun v s => blockMatrix (((1 - (s : ℝ)) * κ) • mix (v.2, v.1, mid v) +
        (s : ℝ) • 1) 1 * D.frame (mid v) s
      isOpen := hΦc.isOpen_inter_preimage hV (by
        simp only [squareGap, ofPred_forall]
        exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i))
      mem_gap := fun v hv _ => mem_squareGap_iff.2 (by
        have h1 := norm_le_norm_add_norm_sub' v.1 p
        have h2 : ‖v.1 - p‖ < r := by
          rw [← dist_eq_norm]
          exact hv.1.1
        have h3 : r ≤ (1 - ‖p‖) / 2 := min_le_right _ _
        linarith)
      mem_tubeSpace := fun v hv _ => targetPoint_square_mem hv.2 _
      inSlab := fun v _ _ => inSlab_square (by norm_num [targetPoint, Fin.snoc])
      exists_bounds := ⟨-2, -2,
        by change 4 * ((0 : ℕ) : ℝ) - 3 < -2; norm_num,
        by change (-2 : ℝ) < 4 * (((Fin.last 0 : Fin (0 + 1)) : ℕ) : ℝ) - 1; norm_num
          [Fin.val_last],
        fun _ _ _ => ⟨le_rfl, le_rfl⟩⟩
      smooth := fun v hv => by
        refine ContDiffAt.contDiffWithinAt ?_
        show ContDiffAt ℝ ∞ (fun v : (Fin 2 → ℝ) × ℝ =>
          κ • ((1 - v.2) • D.φ v.1 + v.2 • Lc (v.1 - p))) v
        exact (contDiffAt_const (c := κ)).smul (((contDiffAt_const.sub contDiffAt_snd).smul
          ((D.smooth.contDiffAt (D.isOpen.mem_nhds (hU hv.1.1))).comp v contDiffAt_fst)).add
            (contDiffAt_snd.smul (Lc.contDiff.contDiffAt.comp v
              (contDiffAt_fst.sub contDiffAt_const))))
      smooth_height := contDiffOn_const
      continuous_frame := by
        intro q hq
        refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ ?_)
        · have hm : ContinuousAt (fun q : ((Fin 2 → ℝ) × ℝ) × unitInterval =>
              mix (q.1.2, q.1.1, mid q.1)) q :=
            (hmix (q.1.2, q.1.1, mid q.1) (hU hq.1.1.1) (hU hq.1.1.2)).comp
              (f := fun q : ((Fin 2 → ℝ) × ℝ) × unitInterval => (q.1.2, q.1.1, mid q.1))
              (by fun_prop)
          have hK : ContinuousAt (fun q : ((Fin 2 → ℝ) × ℝ) × unitInterval =>
              ((1 - (q.2 : ℝ)) * κ) • mix (q.1.2, q.1.1, mid q.1) +
                (q.2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) q :=
            ((show Continuous fun q : ((Fin 2 → ℝ) × ℝ) × unitInterval =>
              (1 - (q.2 : ℝ)) * κ by fun_prop).continuousAt.smul hm).add
              ((continuous_subtype_val.comp continuous_snd).continuousAt.smul continuousAt_const)
          exact (continuous_blockMatrix continuous_id continuous_const).continuousAt.comp hK
        · exact ((D.continuous_frame.continuousAt ((D.isOpen.prod isOpen_univ).mem_nhds
            ⟨hU hq.1.1.2, mem_univ _⟩)).comp
            (f := fun q : ((Fin 2 → ℝ) × ℝ) × unitInterval => (mid q.1, q.2)) (by fun_prop))
      deriv := fun v hv ht => by
        obtain ⟨hj, hjf, -⟩ := D.jacobian_spec (hU hv.1.2)
        have hd := (D.jacobian_spec (hU hv.1.1)).2.2
        refine ⟨κ • ((1 - v.2) • D.jacobian v.1 + v.2 • L), ?_, ?_, ?_, hasFDerivAt_const _ _⟩
        · have e : (1 - v.2) • D.jacobian v.1 + v.2 • L =
              mix (v.2, v.1, mid v) * D.jacobian (mid v) := by
            simp only [mix, Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 hj)]
          rw [e, Matrix.det_smul, Matrix.det_mul]
          have hd' := det_mix_pos (a := 1) (s := 0) (hdom' hv.1.1 hv.1.2 v.2 ht) zero_le_one le_rfl
            (by norm_num)
          rw [one_smul, zero_smul, add_zero] at hd'
          exact mul_ne_zero (pow_ne_zero _ (by linarith)) (mul_ne_zero hd'.ne' hj)
        · rw [hjf, blockMatrix_mul, one_mul, Set.Icc.coe_zero, sub_zero, one_mul, zero_smul,
            add_zero, Matrix.smul_mul]
          simp only [mix, Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 hj)]
        · have := ((hd.const_smul (1 - v.2)).add ((Lc.hasFDerivAt.comp v.1
            ((hasFDerivAt_id v.1).sub_const p)).const_smul v.2)).const_smul κ
          exact this.congr_fderiv (ContinuousLinearMap.ext fun z => by
            simp [Lc, smul_add])
      det_pos := fun v hv ht s hs => by
        have hs0 : (0 : ℝ) < s := hs
        rw [Matrix.det_mul, det_blockMatrix, mul_one]
        exact mul_pos (det_mix_pos (hdom' hv.1.1 hv.1.2 v.2 ht)
          (mul_nonneg (sub_nonneg.2 s.2.2) (by linarith)) hs0.le
          (by nlinarith [mul_nonneg (sub_nonneg.2 s.2.2) (show (0 : ℝ) ≤ κ by linarith)]))
          (D.det_pos _ (hU hv.1.2) s hs)
      frame_one := fun v hv _ => by
        rw [D.frame_one _ (hU hv.1.2), mul_one, Set.Icc.coe_one, sub_self, zero_mul, zero_smul,
          zero_add, one_smul, blockMatrix_one]
      proper := fun W hW hWc => by
        let S := Metric.closedBall p (r / 2) ×ˢ Icc (0 : ℝ) 1
        have hsubV : S ⊆ V := fun v hv => by
          have h1 : v.1 ∈ Metric.ball p r :=
            Metric.closedBall_subset_ball (by linarith) hv.1
          exact ⟨h1, hmid v.1 h1 v.2 hv.2⟩
        have hS : IsCompact S := (isCompact_closedBall p (r / 2)).prod isCompact_Icc
        have hpt : ContinuousOn (fun v => (targetPoint (0 : Fin ((square 0).dim + 1)) (Φ v) (-2) :
            SpacePoint 0)) S := by
          refine ContinuousOn.prodMk (continuousOn_pi.2 fun d => ?_) continuousOn_const
          induction d using Fin.lastCases with
          | last => simp only [Fin.snoc_last]; exact continuousOn_const
          | cast i =>
            simp only [Fin.snoc_castSucc]
            exact (continuous_apply i).comp_continuousOn (hΦc.mono hsubV)
        convert hS.of_isClosed_subset (hpt.preimage_isClosed_of_isClosed hS.isClosed hWc.isClosed)
          inter_subset_left using 1
        ext v
        constructor
        · rintro ⟨⟨hv, hgap⟩, ht, hvW⟩
          refine ⟨⟨?_, ht⟩, hvW⟩
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact hfar _ hv.1 _ ht (mem_squareGap_iff.1 hgap).le
        · rintro ⟨hv, hvW⟩
          exact ⟨⟨hsubV hv, mem_squareGap_of_targetPoint (hW hvW)⟩, hv.2, hvW⟩ }
  -- the two ends
  have hsq : ∀ x ∈ D.U, D.φ x ∈ squareGap := fun x hx =>
    mem_squareGap_of_targetPoint (D.mem_tubeSpace x hx)
  have h0 : squareValue δ (D.shrink hκ) = squareValue δ (H.atTime 0) := by
    refine squareValue_congr δ (Subsingleton.elim (α := Fin 1) _ _) (Set.ext fun x => ?_)
      (fun x hx => funext fun i => ?_) (fun x hx => ?_) fun x hx => ?_
    · change (x ∈ D.U ∧ ∀ i, FlatSheets.factor κ (1 : ℝ) *
          |D.φ x i - (square 0).gapMiddle D.vertex (D.φ x) i| <
          (square 0).gapRadius D.vertex (D.φ x) i) ↔
        ((x ∈ Metric.ball p r ∧ mid (x, (0 : ℝ)) ∈ Metric.ball p r) ∧ Φ (x, (0 : ℝ)) ∈ squareGap)
      have hm0 : mid (x, (0 : ℝ)) = x := by simp [mid]
      have hΦ0 : Φ (x, (0 : ℝ)) = κ • D.φ x := by simp [Φ]
      have hf : FlatSheets.factor κ (1 : ℝ) = κ := by simp [FlatSheets.factor]
      rw [hm0, hΦ0, hf]
      constructor
      · rintro ⟨hx, hlt⟩
        have hxb := hsub κ (le_max_left _ _) x hx hlt
        refine ⟨⟨hxb, hxb⟩, mem_squareGap_iff.2 ((pi_norm_lt_iff one_pos).2 fun i => ?_)⟩
        have := hlt i
        rw [(gapMiddle_square (hsq x hx)).1, (gapMiddle_square (hsq x hx)).2] at this
        simpa [norm_smul, abs_of_pos (show (0 : ℝ) < κ by linarith)] using this
      · rintro ⟨⟨hxb, -⟩, hlt⟩
        refine ⟨hU hxb, fun i => ?_⟩
        rw [(gapMiddle_square (hsq x (hU hxb))).1, (gapMiddle_square (hsq x (hU hxb))).2]
        have := (pi_norm_lt_iff one_pos).1 (mem_squareGap_iff.1 hlt) i
        simpa [norm_smul, abs_of_pos (show (0 : ℝ) < κ by linarith)] using this
    · have hx' : x ∈ D.U := hU hx.1.1
      change (square 0).gapMiddle D.vertex (D.φ x) i + FlatSheets.factor κ (1 : ℝ) * _ = Φ (x, 0) i
      rw [(gapMiddle_square (hsq x hx')).1]
      simp [Φ, FlatSheets.factor]
    · have hx' : x ∈ D.U := hU hx.1.1
      have hz : D.height x ∈ Icc (-3 : ℝ) (-1) := by
        have := (mem_tubeSpace_square.1 (D.mem_tubeSpace x hx')).2
        simp [targetPoint, Fin.snoc] at this
        exact ⟨this.1.le, this.2.le⟩
      change D.height x + (1 : ℝ) * _ = -2
      rw [slabMiddle_square hz]
      ring
    · funext s
      change blockMatrix (((1 - (s : ℝ)) * FlatSheets.factor κ (1 : ℝ) + s) • 1) 1 * D.frame x s =
        blockMatrix (((1 - (s : ℝ)) * κ) • mix ((0 : ℝ), x, mid (x, (0 : ℝ))) + (s : ℝ) • 1) 1 *
          D.frame (mid (x, (0 : ℝ))) s
      have hm0 : mid (x, (0 : ℝ)) = x := by simp [mid]
      have hmx : mix ((0 : ℝ), x, x) = 1 := by
        simp only [mix, sub_zero, one_smul, zero_smul, add_zero,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (D.jacobian_spec (hU hx.1.1)).1)]
      rw [hm0, hmx, ← add_smul]
      simp [FlatSheets.factor]
  let γ : unitInterval → Matrix (Fin 3) (Fin 3) ℝ := fun s =>
    blockMatrix (((1 - (s : ℝ)) * κ + s) • 1) 1 * D.frame p s
  have hκ0 : 0 < κ := by linarith
  have hγ : IsFramePath (κ • L) γ := by
    refine ⟨(continuous_blockMatrix (by fun_prop) continuous_const).mul
      (D.continuous_frame.comp_continuous (continuous_const.prodMk continuous_id)
        fun s => ⟨hp, mem_univ _⟩), ?_, ?_, fun s hs => ?_⟩
    · simp only [γ, (D.jacobian_spec hp).2.1, ← hLdef, blockMatrix_mul, Set.Icc.coe_zero, sub_zero,
        one_mul, add_zero, Matrix.smul_mul]
    · simp [γ, D.frame_one p hp, blockMatrix_one]
    · have hs0 : (0 : ℝ) < s := hs
      rw [Matrix.det_mul, det_blockMatrix, Matrix.det_smul, Matrix.det_one]
      simp only [mul_one]
      exact mul_pos (pow_pos (by nlinarith [s.2.2]) _) (D.det_pos p hp s hs)
  have hnear : ∀ x : Fin 2 → ℝ, ‖(κ • L) *ᵥ x‖ ≤ 1 → ‖x‖ < r := fun x hx => by
    rw [Matrix.smul_mulVec, norm_smul, Real.norm_eq_abs, abs_of_pos hκ0] at hx
    have := hinv x
    simp only [Lc, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] at this
    nlinarith [norm_nonneg x, mul_le_mul_of_nonneg_left this hκ0.le]
  have hr1 : r ≤ (1 - ‖p‖) / 2 := min_le_right _ _
  let a : LinearFrame := ⟨κ • L, γ, fun x hx => mem_squareGap_iff.2 (by
    have := hnear x ((pi_norm_le_iff_of_nonneg zero_le_one).2 hx)
    linarith [norm_nonneg p]), hγ⟩
  let P : LinearMotion :=
    { map := fun _ => κ • L
      point := fun t => (1 - t) • p
      path := fun _ => γ
      smooth_map := fun _ _ => contDiff_const
      smooth_point := (contDiff_const.sub contDiff_id).smul contDiff_const
      continuous_path := hγ.1.comp continuous_snd
      isFramePath := fun _ _ => hγ
      det_ne_zero := fun _ _ => a.small.det_ne_zero
      mem_gap := fun t ht x hx => mem_squareGap_iff.2 (by
        have h1 := hnear _ (mem_squareGap_iff.1 hx).le
        have h2 := norm_le_norm_add_norm_sub' x ((1 - t) • p)
        have h3 : ‖(1 - t) • p‖ ≤ ‖p‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.2)]
          exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])
        linarith) }
  have h1 : squareValue δ (P.family.atTime 0) = squareValue δ (H.atTime 1) := by
    have hlin : ∀ x : Fin 2 → ℝ, (κ • L) *ᵥ (x - ((1 : ℝ) - 0) • p) = Φ (x, (1 : ℝ)) := fun x => by
      simp [Φ, Lc, Matrix.smul_mulVec]
    refine squareValue_congr δ rfl (Set.ext fun x => ?_) (fun x _ => hlin x) (fun _ _ => rfl)
      fun x hx => ?_
    · change (κ • L) *ᵥ (x - ((1 : ℝ) - 0) • p) ∈ squareGap ↔
        ((x ∈ Metric.ball p r ∧ mid (x, (1 : ℝ)) ∈ Metric.ball p r) ∧ Φ (x, (1 : ℝ)) ∈ squareGap)
      rw [hlin]
      refine ⟨fun hx => ⟨⟨?_, by simpa [mid] using hr⟩, hx⟩, fun hx => hx.2⟩
      rw [Metric.mem_ball, dist_eq_norm]
      rw [← hlin] at hx
      simpa using hnear _ (mem_squareGap_iff.1 hx).le
    · funext s
      change γ s = blockMatrix (((1 - (s : ℝ)) * κ) • mix ((1 : ℝ), x, mid (x, (1 : ℝ))) +
        (s : ℝ) • 1) 1 * D.frame (mid (x, (1 : ℝ))) s
      have hm1 : mid (x, (1 : ℝ)) = p := by simp [mid]
      have hmx : mix ((1 : ℝ), x, p) = 1 := by
        simp only [mix, sub_self, zero_smul, one_smul, zero_add, ← hLdef,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hLdet)]
      rw [hm1, hmx, ← add_smul]
  refine ⟨a, ?_, ?_⟩
  · rw [← h.squareValue_shrink D hκ, h0, h.squareValue_eq H, ← h1, h.squareValue_eq P.family]
    exact squareValue_motion δ P a 1 rfl (by simp [P]) rfl
  · change 0 < (κ • L).det * L.det
    rw [Matrix.det_smul, mul_assoc]
    exact mul_pos (pow_pos hκ0 _) (mul_self_pos.2 hLdet)

end GroupExample

end HigherFusion
