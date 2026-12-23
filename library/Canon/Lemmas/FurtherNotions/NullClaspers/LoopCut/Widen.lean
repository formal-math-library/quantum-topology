/-
An isotopy which widens a thin solid torus at the far end of the second core of the clasp.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Clasper.HopfClasp.Calculus
import Canon.Lemmas.Clasper.TreeSurgery.Carry

/-!
# Widening a thin solid torus

## Main results

* `FurtherNotions.NullClaspers.LoopCut.exists_widen`
-/

open Set Function Clasper
open SmoothReparam
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.NullClaspers.LoopCut

/-- The coordinate `a` contracted by the factor `e^{-v}` for `a ≤ 1/2` and fixed for `a ≥ 3/5`. -/
def squash (v a : ℝ) : ℝ := a * Real.exp (-(v * (1 - step (1 / 2) (3 / 5) a)))

/-- Near `0` the map of the line is linear. -/
theorem squash_of_le {v a : ℝ} (h : a ≤ 1 / 2) : squash v a = Real.exp (-v) * a := by
  rw [squash, step_of_le (by norm_num) h, sub_zero, mul_one, mul_comm]

/-- Away from `0` the map of the line is the identity. -/
theorem squash_of_ge {v a : ℝ} (h : 3 / 5 ≤ a) : squash v a = a := by
  rw [squash, step_of_ge (by norm_num) h, sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]

/-- The map of the line lies between a linear one and the identity. -/
theorem squash_mem_Icc {v a : ℝ} (hv : 0 ≤ v) (ha : 0 ≤ a) :
    squash v a ∈ Icc (Real.exp (-v) * a) a := by
  have h0 := step_nonneg (1 / 2) (3 / 5) a
  have h1 := step_le_one (1 / 2) (3 / 5) a
  rw [squash, mul_comm a]
  refine ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) ha,
    mul_le_of_le_one_left ha (Real.exp_le_one_iff.2 ?_)⟩ <;> nlinarith

/-- The map of the line has positive derivative. -/
theorem exists_hasDerivAt_squash {v : ℝ} (hv : 0 ≤ v) (a : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (squash v) d a := by
  refine ⟨_, ?_, (hasDerivAt_id a).mul
    ((((hasDerivAt_step (1 / 2) (3 / 5) a).const_sub 1).const_mul v).fun_neg.exp)⟩
  have h1 : 0 ≤ a * (v * deriv (step (1 / 2) (3 / 5)) a) := by
    rcases le_total a (1 / 2) with h | h
    · rw [deriv_step_of_le (by norm_num) h, mul_zero, mul_zero]
    · exact mul_nonneg (by linarith) (mul_nonneg hv (deriv_step_nonneg (by norm_num) a))
  have h2 := Real.exp_pos (-(v * (1 - step (1 / 2) (3 / 5) a)))
  simp only [id_eq]
  nlinarith

/-- The motion which contracts the model space towards the point `31/5` of the axis and fixes the
axis beyond `34/5`. -/
def squashMap (v : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (Real.exp (-v) * p.1, ((31 / 5 + squash v (p.2.re - 31 / 5) : ℝ) : ℂ) +
    ((Real.exp (-v) * p.2.im : ℝ) : ℂ) * Complex.I)

/-- The abscissa of the image of a point. -/
theorem squashMap_re (v : ℝ) (p : ℝ × ℂ) :
    (squashMap v p).2.re = 31 / 5 + squash v (p.2.re - 31 / 5) := re_ofReal_add_ofReal_mul_I _ _

/-- The ordinate of the image of a point. -/
theorem squashMap_im (v : ℝ) (p : ℝ × ℂ) : (squashMap v p).2.im = Real.exp (-v) * p.2.im :=
  im_ofReal_add_ofReal_mul_I _ _

/-- The maps of the model space form a smooth family. -/
theorem contDiff_squashMap : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℂ) => squashMap p.1 p.2 := by
  have h1 := contDiff_step (1 / 2) (3 / 5)
  have h2 : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have h3 : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  have h4 : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  have h5 : ContDiff ℝ ∞ Real.exp := Real.contDiff_exp
  unfold squashMap squash
  fun_prop

/-- At each time the motion is injective. -/
theorem squashMap_injective {v : ℝ} (hv : 0 ≤ v) : Injective (squashMap v) := fun p q h => by
  have h1 : Real.exp (-v) * p.1 = Real.exp (-v) * q.1 := congrArg Prod.fst h
  have h2 := congrArg (fun p : ℝ × ℂ => p.2.re) h
  have h3 := congrArg (fun p : ℝ × ℂ => p.2.im) h
  simp only [squashMap_re, squashMap_im] at h2 h3
  have hm : StrictMono (squash v) := strictMono_of_deriv_pos fun a => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_squash hv a
    rwa [h.deriv]
  exact prod_complex_ext (mul_left_cancel₀ (Real.exp_pos _).ne' h1)
    (sub_left_injective (hm.injective (add_left_cancel h2)))
    (mul_left_cancel₀ (Real.exp_pos _).ne' h3)

/-- The motion, together with the time, has a bijective differential. -/
theorem bijective_fderiv_squashMap {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hw0 : ∀ v, 0 ≤ w v)
    (p : ℝ × (ℝ × ℂ)) :
    Bijective (fderiv ℝ (fun p : ℝ × (ℝ × ℂ) => (p.1, squashMap (w p.1) p.2)) p) := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℂ) => (p.1, squashMap (w p.1) p.2) :=
    contDiff_fst.prodMk (contDiff_squashMap.comp ((hw.comp contDiff_fst).prodMk contDiff_snd))
  set L := fderiv ℝ (fun p : ℝ × (ℝ × ℂ) => (p.1, squashMap (w p.1) p.2)) p
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun u hu => ?_
    have hL : HasDerivAt (fun t : ℝ => ((p + t • u).1, squashMap (w (p + t • u).1) (p + t • u).2))
        0 0 := by
      have h1 : HasDerivAt (fun t : ℝ => p + t • u) u 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add p
      have h2 : HasFDerivAt (fun p : ℝ × (ℝ × ℂ) => (p.1, squashMap (w p.1) p.2)) L
          (p + (0 : ℝ) • u) := by
        rw [zero_smul, add_zero]
        exact (hs.differentiable (by simp) p).hasFDerivAt
      exact hu ▸ h2.comp_hasDerivAt 0 h1
    have h1 : u.1 = 0 := by
      have h2 : HasDerivAt (fun t : ℝ => p.1 + t * u.1) u.1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u.1).const_add p.1
      exact h2.unique hL.fst
    simp only [Prod.fst_add, Prod.smul_fst, h1, smul_zero, add_zero] at hL
    have hL' := hL.snd
    obtain ⟨d, hd, hsq⟩ := exists_hasDerivAt_squash (hw0 p.1) (p.2.2.re - 31 / 5)
    have h2 : u.2.1 = 0 := by
      have h3 : HasDerivAt (fun t : ℝ => Real.exp (-w p.1) * (p.2.1 + t * u.2.1))
          (Real.exp (-w p.1) * u.2.1) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const u.2.1).const_add p.2.1).const_mul
          (Real.exp (-w p.1))
      exact (mul_eq_zero.1 (h3.unique hL'.fst)).resolve_left (Real.exp_pos _).ne'
    have h3 : u.2.2.re = 0 := by
      have h4 : HasDerivAt (fun t : ℝ => p.2.2.re - 31 / 5 + t * u.2.2.re) u.2.2.re 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u.2.2.re).const_add (p.2.2.re - 31 / 5)
      have h5 := ((HasDerivAt.comp (h₂ := squash (w p.1)) 0 (by simpa using hsq) h4).const_add
        (31 / 5)).unique
          ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hL'.snd).congr_of_eventuallyEq
            (.of_forall fun t => by simp [squashMap_re, sub_add_eq_add_sub]))
      exact (mul_eq_zero.1 (h5.trans (by simp))).resolve_left hd.ne'
    have h4 : u.2.2.im = 0 := by
      have h5 : HasDerivAt (fun t : ℝ => Real.exp (-w p.1) * (p.2.2.im + t * u.2.2.im))
          (Real.exp (-w p.1) * u.2.2.im) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const u.2.2.im).const_add p.2.2.im).const_mul
          (Real.exp (-w p.1))
      have h6 := h5.unique
        ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hL'.snd).congr_of_eventuallyEq
          (.of_forall fun t => by simp [squashMap_im]))
      exact (mul_eq_zero.1 (h6.trans (by simp))).resolve_left (Real.exp_pos _).ne'
    exact Prod.ext h1 (prod_complex_ext h2 h3 h4)
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩

/-- A closed set which contains a thin solid torus along the second core of the clasp and meets the
plane of its far end only near this end. -/
def farEnd : Set (ℝ × ℂ) :=
  {p | p.2.re ≤ 5 ∨ |p.1| + |p.2.re - 31 / 5| ≤ 1 / 9000 + 2 * |p.2.im|}

/-- The region kept free is closed. -/
theorem isClosed_farEnd : IsClosed farEnd := by
  have h2 : Continuous Complex.re := Complex.continuous_re
  have h3 : Continuous Complex.im := Complex.continuous_im
  have h4 : Continuous fun p : ℝ × ℂ => p.2.re := by fun_prop
  have h5 : Continuous fun p : ℝ × ℂ => |p.1| + |p.2.re - 31 / 5| := by fun_prop
  have h6 : Continuous fun p : ℝ × ℂ => 1 / 9000 + 2 * |p.2.im| := by fun_prop
  exact (isClosed_le h4 continuous_const).union (isClosed_le h5 h6)

/-- The thin solid torus around the second core lies in the region kept free. -/
theorem stdFlip_stdTube_mem_farEnd (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1 / 1000) :
    stdFlip false (stdTube (t, w)) ∈ farEnd := by
  obtain ⟨h1, h2, h3⟩ := stdTube_coords t w
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have him := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have hs := Real.sin_sq_add_cos_sq t
  have e2 : (stdFlip false (stdTube (t, w))).2.re = 21 / 5 - (2 + w.re / 20) * Real.cos t := by
    simp only [stdFlip, Bool.false_eq_true, if_false, Complex.sub_re, h2]
    norm_num
    ring
  have e3 : (stdFlip false (stdTube (t, w))).2.im = -((2 + w.re / 20) * Real.sin t) := by
    simp only [stdFlip, Bool.false_eq_true, if_false, Complex.sub_im, h3]
    norm_num
  have e1 : (stdFlip false (stdTube (t, w))).1 = -(Real.sin (3 * t) / 4) - w.im / 20 := h1
  refine or_iff_not_imp_left.2 fun h => ?_
  rw [e2] at h
  have hc : Real.cos t < 0 := by nlinarith
  have h4 : 1 + Real.cos t ≤ |Real.sin t| := by
    have h5 := Real.abs_sin_le_one t
    have h6 := Real.neg_one_le_cos t
    nlinarith [sq_abs (Real.sin t), abs_nonneg (Real.sin t)]
  have h5 : |Real.sin (3 * t)| ≤ 3 * |Real.sin t| := by
    rw [Real.sin_three_mul, show 3 * Real.sin t - 4 * Real.sin t ^ 3 =
      Real.sin t * (3 - 4 * Real.sin t ^ 2) by ring, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) <;>
      nlinarith [sq_nonneg (Real.cos t), sq_nonneg (Real.sin t)]
  have h6 : |-(Real.sin (3 * t) / 4) - w.im / 20| ≤ 3 / 4 * |Real.sin t| + 1 / 20000 := by
    have h7 := abs_le.1 h5
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h7 : |21 / 5 - (2 + w.re / 20) * Real.cos t - 31 / 5| ≤ 2 * |Real.sin t| + 1 / 20000 := by
    have h8 := Real.neg_one_le_cos t
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have h8 : 199 / 100 * |Real.sin t| ≤ |-((2 + w.re / 20) * Real.sin t)| := by
    rw [abs_neg, abs_mul, abs_of_pos (show 0 < 2 + w.re / 20 by linarith)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  rw [e1, e2, e3]
  linarith [abs_nonneg (Real.sin t)]

/-- **Widening the thin solid torus.**  An isotopy near the far end of the second core of the clasp
fixes a thin solid torus along the core, carries the circle of radius `3/10` around the far end to
one of radius `1/8000`, and the axis beyond the first circle to the axis beyond the second. -/
theorem exists_widen : ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ),
    ψ.support ⊆ {p | |p.1| < 2 / 5 ∧ 29 / 5 < p.2.re ∧ p.2.re < 69 / 10 ∧ |p.2.im| < 1 / 25} ∧
    (∀ t (w : ℂ), ‖w‖ ≤ 1 / 1000 →
      ψ.toFun 1 (stdFlip false (stdTube (t, w))) = stdFlip false (stdTube (t, w))) ∧
    (∀ h a : ℝ, h ^ 2 + a ^ 2 = (3 / 10) ^ 2 → ψ.toFun 1 (h, ((31 / 5 + a : ℝ) : ℂ)) =
      (h / 2400, ((31 / 5 + a / 2400 : ℝ) : ℂ))) ∧
    ∀ x : ℝ, 31 / 5 + 1 / 8000 ≤ x → ∃ x' : ℝ, 13 / 2 ≤ x' ∧
      ψ.toFun 1 (0, (x' : ℂ)) = (0, (x : ℂ)) := by
  let w : ℝ → ℝ := fun v => Real.log 2400 * Real.smoothTransition v
  have hlog : 0 < Real.log 2400 := Real.log_pos (by norm_num)
  have hw0 : ∀ v, 0 ≤ w v := fun v => mul_nonneg hlog.le (Real.smoothTransition.nonneg v)
  have hw : ContDiff ℝ ∞ w := contDiff_const.mul Real.smoothTransition.contDiff
  have hexp : ∀ v, 1 / 2400 ≤ Real.exp (-w v) ∧ Real.exp (-w v) ≤ 1 := fun v => by
    refine ⟨?_, Real.exp_le_one_iff.2 (neg_nonpos.2 (hw0 v))⟩
    rw [one_div, ← Real.exp_log (show (0 : ℝ) < 2400 by norm_num), ← Real.exp_neg,
      Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_of_le_one_right hlog.le (Real.smoothTransition.le_one v)
  let A₁ : Set (ℝ × ℂ) := {p | p.2.im = 0 ∧ p.1 ^ 2 + (p.2.re - 31 / 5) ^ 2 = (3 / 10) ^ 2}
  let A₂ : Set (ℝ × ℂ) := (fun x : ℝ => ((0 : ℝ), (x : ℂ))) '' Icc (13 / 2) (34 / 5)
  have hA : IsCompact (A₁ ∪ A₂) := by
    refine IsCompact.union ?_ (isCompact_Icc.image (by fun_prop))
    have h2 : Continuous Complex.re := Complex.continuous_re
    have h3 : Continuous fun p : ℝ × ℂ => p.2.im := Complex.continuous_im.comp continuous_snd
    have h4 : Continuous fun p : ℝ × ℂ => p.1 ^ 2 + (p.2.re - 31 / 5) ^ 2 := by fun_prop
    refine ((isCompact_closedBall (0 : ℝ) 1).prod
      (isCompact_closedBall (0 : ℂ) 10)).of_isClosed_subset
        ((isClosed_eq h3 continuous_const).inter (isClosed_eq h4 continuous_const)) ?_
    rintro p ⟨h5, h6⟩
    have h7 := abs_le_of_sq_le_sq' (a := p.1) (b := 3 / 10) (by nlinarith) (by norm_num)
    have h8 := abs_le_of_sq_le_sq' (a := p.2.re - 31 / 5) (b := 3 / 10) (by nlinarith) (by norm_num)
    refine ⟨mem_closedBall_zero_iff.2 (abs_le.2 ⟨by linarith, by linarith⟩),
      mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)⟩
    rw [show p.2.im = 0 from h5, abs_zero, add_zero]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hfix : ∀ v (x : ℝ), 34 / 5 ≤ x → squashMap v (0, (x : ℂ)) = (0, (x : ℂ)) := fun v x hx =>
    prod_complex_ext (by simp [squashMap])
      ((squashMap_re _ _).trans (by simp [squash_of_ge (show 3 / 5 ≤ x - 31 / 5 by linarith)]))
      ((squashMap_im _ _).trans (by simp))
  have hV : IsOpen {p : ℝ × ℂ | |p.1| < 2 / 5 ∧ 29 / 5 < p.2.re ∧ p.2.re < 69 / 10 ∧
      |p.2.im| < 1 / 25} := by
    have h2 : Continuous fun p : ℝ × ℂ => p.2.re := Complex.continuous_re.comp continuous_snd
    have h3 : Continuous fun p : ℝ × ℂ => |p.2.im| :=
      (Complex.continuous_im.comp continuous_snd).abs
    exact (isOpen_lt continuous_fst.abs continuous_const).inter
      ((isOpen_lt continuous_const h2).inter
        ((isOpen_lt h2 continuous_const).inter (isOpen_lt h3 continuous_const)))
  have hmem : ∀ v, ∀ p ∈ A₁ ∪ A₂, squashMap (w v) p ∉ farEnd ∧ squashMap (w v) p ∈
      {p : ℝ × ℂ | |p.1| < 2 / 5 ∧ 29 / 5 < p.2.re ∧ p.2.re < 69 / 10 ∧ |p.2.im| < 1 / 25} := by
    intro v p hp
    obtain ⟨he, he'⟩ := hexp v
    have key : p.2.im = 0 ∧ |Real.exp (-w v) * p.1| < 2 / 5 ∧
        -(3 / 10) ≤ squash (w v) (p.2.re - 31 / 5) ∧ squash (w v) (p.2.re - 31 / 5) ≤ 3 / 5 ∧
        1 / 8000 ≤ |Real.exp (-w v) * p.1| + |squash (w v) (p.2.re - 31 / 5)| := by
      rcases hp with ⟨h1, h2⟩ | ⟨x, hx, rfl⟩
      · have h3 := abs_le_of_sq_le_sq (a := p.1) (b := 3 / 10) (by nlinarith) (by norm_num)
        have h4 := abs_le_of_sq_le_sq' (a := p.2.re - 31 / 5) (b := 3 / 10) (by nlinarith)
          (by norm_num)
        have h5 : 3 / 10 ≤ |p.1| + |p.2.re - 31 / 5| := by
          refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
          rw [← h2, ← sq_abs p.1, ← sq_abs (p.2.re - 31 / 5)]
          nlinarith [abs_nonneg p.1, abs_nonneg (p.2.re - 31 / 5)]
        rw [squash_of_le (by linarith), abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact ⟨h1, by nlinarith [abs_nonneg p.1], by nlinarith, by nlinarith, by nlinarith⟩
      · have h1 : 0 ≤ x - 31 / 5 := by linarith [hx.1]
        have h2 := squash_mem_Icc (hw0 v) h1
        simp only [Complex.ofReal_re, mul_zero, abs_zero, zero_add]
        rw [abs_of_nonneg ((mul_nonneg (Real.exp_pos _).le h1).trans h2.1)]
        exact ⟨Complex.ofReal_im x, by norm_num, by nlinarith [h2.1, hx.1],
          by linarith [h2.2, hx.2], by nlinarith [h2.1, hx.1]⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := key
    have e1 : (squashMap (w v) p).1 = Real.exp (-w v) * p.1 := rfl
    simp only [farEnd, mem_ofPred_eq, squashMap_re, squashMap_im, e1, h1, mul_zero, abs_zero,
      add_zero, add_sub_cancel_left, not_or, not_le]
    exact ⟨⟨by linarith, by linarith⟩, h2, by linarith, by linarith, by norm_num⟩
  obtain ⟨ψ, h1, h2, h3, h4⟩ := SupportedIsotopy.exists_carryOn
    (κ := fun v => squashMap (w v)) isOpen_univ isOpen_univ (by simp)
    (contDiff_squashMap.comp ((hw.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
    (fun ⟨v, p⟩ _ ⟨v', q⟩ _ e => by
      obtain rfl : v = v' := congrArg Prod.fst e
      exact Prod.ext rfl (squashMap_injective (hw0 v) (congrArg Prod.snd e)))
    (fun p _ => bijective_fderiv_squashMap hw hw0 p) zero_le_one hA (subset_univ _)
    isClosed_farEnd hV (fun v _ x hx => (hmem v x hx).1) fun v _ x hx => (hmem v x hx).2
  have h5 : ∀ p, squashMap (w 0) p = p := fun p => by
    have h6 : w 0 = 0 := by simp [w, Real.smoothTransition.zero_of_nonpos le_rfl]
    rw [h6]
    exact prod_complex_ext (by simp [squashMap]) (by simp [squashMap_re, squash])
      (by simp [squashMap_im])
  have h6 : w 1 = Real.log 2400 := by
    simp [w, Real.smoothTransition.one_of_one_le le_rfl]
  have h7 : Real.exp (-Real.log 2400) = 1 / 2400 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  simp only [h5, h6] at h4
  refine ⟨ψ, h1, fun t w hw => h2 1 _ (stdFlip_stdTube_mem_farEnd t hw), fun h a e => ?_,
    fun x hx => ?_⟩
  · have h8 := abs_le_of_sq_le_sq' (a := a) (b := 3 / 10) (by nlinarith) (by norm_num)
    rw [h4 _ (.inl ⟨Complex.ofReal_im _, by simpa using e⟩)]
    refine prod_complex_ext ?_ ((squashMap_re _ _).trans ?_) ((squashMap_im _ _).trans (by simp))
    · rw [squashMap, h7]; ring
    · rw [Complex.ofReal_re, add_sub_cancel_left, squash_of_le (by linarith), h7,
        Complex.ofReal_re]
      ring
  · rcases le_or_gt (34 / 5) x with h8 | h8
    · exact ⟨x, by linarith, h3 1 _ fun v _ => ⟨mem_univ _, hfix _ x h8⟩⟩
    · have h9 : Continuous (squash (Real.log 2400)) := continuous_iff_continuousAt.2 fun a =>
        (exists_hasDerivAt_squash hlog.le a).choose_spec.2.continuousAt
      have h10 := intermediate_value_Icc (show (3 / 10 : ℝ) ≤ 3 / 5 by norm_num) h9.continuousOn
      rw [squash_of_le (by norm_num), squash_of_ge le_rfl, h7] at h10
      obtain ⟨a, ha, hax⟩ := h10 (show x - 31 / 5 ∈ _ from ⟨by linarith, by linarith⟩)
      refine ⟨31 / 5 + a, by linarith [ha.1], ?_⟩
      rw [h4 _ (.inr ⟨31 / 5 + a, ⟨by linarith [ha.1], by linarith [ha.2]⟩, rfl⟩)]
      exact prod_complex_ext (by simp [squashMap])
        ((squashMap_re _ _).trans (by rw [Complex.ofReal_re, add_sub_cancel_left, hax]; simp))
        ((squashMap_im _ _).trans (by simp))

end FurtherNotions.NullClaspers.LoopCut

end
