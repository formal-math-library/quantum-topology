/-
The twist of a collar after a push of the loop of the vertical axis.
-/
import Canon.Lemmas.BorderedFloer.GeometricTwist.Band
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Strip
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Stretch

/-!
# The pushed twist

In the collar of the first annulus the loop is first pushed up to a trapezium of the height of the
tip over the foot of the finger, less and less towards the boundary, and then everything is turned
once round over `1/4 ≤ y ≤ 1/2`.  The resulting bijection of the manifold is a homeomorphism of
the compression body; on the boundary it is a shear of the plane, and on the strip it sends the two
loops to the new lower curves.

## Main definitions

* `FloerTheory.BorderedUniqueness.FingerDrawing.pushTwist`: the bijection.
* `FloerTheory.BorderedUniqueness.FingerDrawing.collarShear`: the shear.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.pushTwist_axis`: it agrees with the shear on the axes.
* `FloerTheory.BorderedUniqueness.FingerDrawing.strip_mem_image_loops_iff`: the new loops.
-/

open Set Topology BorderedFloer BorderedFloer.GeometricTwist

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

variable (n R : ℕ) (θ : ℕ → ℝ)

/-- The height to which the loop is pushed. -/
def bump (t : ℝ) : ℝ :=
  top n R θ * clip ((2 * width n R θ - |Int.fract t - root n θ|) / width n R θ)

/-- The height as a function on the circle. -/
def circleBump (u : Circle) : ℝ := bump n R θ (Complex.arg u / (2 * Real.pi))

variable {n R : ℕ} {θ : ℕ → ℝ}

theorem bump_add_int (t : ℝ) (i : ℤ) : bump n R θ (t + i) = bump n R θ t := by
  simp [bump, Int.fract_add_intCast]

theorem circleBump_exp (t : ℝ) :
    circleBump n R θ (Circle.exp (2 * Real.pi * t)) = bump n R θ t := by
  set v := Complex.arg (Circle.exp (2 * Real.pi * t)) / (2 * Real.pi) with hv
  obtain ⟨i, hi⟩ : ∃ i : ℤ, v = t + i := by
    rw [← exp_two_pi_eq_iff]
    have hd : 2 * Real.pi * v = Complex.arg (Circle.exp (2 * Real.pi * t)) := by
      have := Real.pi_pos
      rw [hv]
      field_simp
    rw [hd, Circle.exp_arg]
  rw [circleBump, ← hv, hi, bump_add_int]

theorem clip_of_nonpos {x : ℝ} (hx : x ≤ 0) : clip x = 0 :=
  max_eq_left ((min_le_right _ _).trans hx)

theorem clip_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clip x = x := by
  rw [clip, min_eq_right hx.2, max_eq_right hx.1]

namespace IsKnots

variable (h : IsKnots n R θ)
include h

theorem continuous_bump : Continuous (bump n R θ) := by
  obtain ⟨hw, h1, h2, -, -, -, h6, -⟩ := h.margins
  have key : ∀ x : ℝ, x = 0 ∨ x = 1 →
      clip ((2 * width n R θ - |x - root n θ|) / width n R θ) = 0 := by
    intro x hx
    refine clip_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hw.le)
    rcases hx with rfl | rfl
    · linarith [neg_le_abs (0 - root n θ)]
    · linarith [le_abs_self (1 - root n θ)]
  exact continuous_const.mul <| ContinuousOn.comp_fract
    (f := fun (_ : ℝ) (u : ℝ) => clip ((2 * width n R θ - |u - root n θ|) / width n R θ))
    (s := fun x : ℝ => x) (by unfold clip Function.uncurry; fun_prop) continuous_id
    fun _ => (key 0 (.inl rfl)).trans (key 1 (.inr rfl)).symm

theorem bump_mem (t : ℝ) : bump n R θ t ∈ Icc 0 (top n R θ) :=
  ⟨mul_nonneg (by linarith [h.top_mem.1]) (clip_mem _).1,
    mul_le_of_le_one_right (by linarith [h.top_mem.1]) (clip_mem _).2⟩

theorem continuous_circleBump : Continuous (circleBump n R θ) := by
  have hq : IsQuotientMap fun t : ℝ => Circle.exp (2 * Real.pi * t) :=
    (isLocalHomeomorph_circleExp.isOpenMap.comp
      (Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).isOpenMap).isQuotientMap
      (by fun_prop) fun u => (exists_eq_exp_two_pi u).imp fun t ht => ht.2.symm
  rw [hq.continuous_iff]
  exact h.continuous_bump.congr fun t => (circleBump_exp t).symm

theorem circleBump_mem (u : Circle) : circleBump n R θ u ∈ Ico (0 : ℝ) (1 / 2) :=
  ⟨(h.bump_mem _).1, (h.bump_mem _).2.trans_lt h.top_mem.2⟩

/-- Away from the foot of the finger nothing is pushed. -/
theorem bump_of_le {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hs : 2 * width n R θ ≤ |t - root n θ|) : bump n R θ t = 0 := by
  rw [bump, Int.fract_eq_self.2 ht, clip_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) h.margins.1.le), mul_zero]

theorem bump_zero : bump n R θ 0 = 0 := by
  obtain ⟨hw, h1, -, -, -, -, h6, -⟩ := h.margins
  exact h.bump_of_le ⟨le_rfl, zero_lt_one⟩ (by linarith [neg_le_abs (0 - root n θ)])

/-- The pushed loop, sheared, is the rest of the loop and the finger. -/
theorem mem_lowerCurves_iff_bump {t y : ℝ} :
    (t, y) ∈ lowerCurves n R θ ↔
      y = bump n R θ (t - turned y) ∨ ∃ i : ℤ, t + i = turned y := by
  obtain ⟨hw, h1, h2, h3, h4, h5, h6, h7, -⟩ := h.margins
  have hT := h.top_mem
  have hTl := h.lean_mul_top
  have hl := h.lean_pos
  have hfract : ∀ (i : ℤ) (v : ℝ), v ∈ Ico (0 : ℝ) 1 → t + i - turned y = v →
      Int.fract (t - turned y) = v := fun i v hv e => by
    rw [show t - turned y = v + (-i : ℤ) by push_cast; linarith, Int.fract_add_intCast,
      Int.fract_eq_self.2 hv]
  constructor
  · rintro ⟨i, ⟨rfl, a, b⟩ | e | e⟩
    · left
      simp only at a b
      rw [turned_of_le (by norm_num), sub_zero, bump]
      by_cases hc : t + i < 1
      · rw [show Int.fract t = t + i by
          rw [← Int.fract_add_intCast t i, Int.fract_eq_self.2 ⟨by linarith, hc⟩],
          clip_of_nonpos (div_nonpos_of_nonpos_of_nonneg
            (by linarith [le_abs_self (t + i - root n θ)]) hw.le), mul_zero]
      · rw [show Int.fract t = t + i - 1 by
          rw [show t + i - 1 = t + ((i - 1 : ℤ) : ℝ) by push_cast; ring,
            ← Int.fract_add_intCast t (i - 1), Int.fract_eq_self.2
              ⟨by push_cast; linarith, by push_cast; linarith⟩],
          clip_of_nonpos (div_nonpos_of_nonpos_of_nonneg
            (by linarith [neg_le_abs (t + i - 1 - root n θ)]) hw.le), mul_zero]
    · exact .inr ⟨i, e⟩
    · left
      have hly : ∀ z, 0 ≤ z → z ≤ top n R θ → 0 ≤ lean n R θ * z ∧
          lean n R θ * z ≤ width n R θ := fun z a b =>
        ⟨mul_nonneg hl.le a, hTl ▸ mul_le_mul_of_nonneg_left b hl.le⟩
      rcases e with ⟨h0, hy, q | q⟩ | ⟨hy, a, b⟩
      · simp only [farT] at h0 hy q
        obtain ⟨p1, p2⟩ := hly y h0 hy
        rw [bump, hfract i (root n θ - 2 * width n R θ + lean n R θ * y)
          ⟨by linarith, by linarith⟩ (by linarith), abs_of_nonpos (by linarith),
          show (2 * width n R θ - -(root n θ - 2 * width n R θ + lean n R θ * y - root n θ)) =
            lean n R θ * y by ring, clip_of_mem ⟨div_nonneg p1 hw.le, (div_le_one hw).2 p2⟩,
          lean, div_mul_eq_mul_div, div_div, mul_comm (width n R θ) y, mul_comm (top n R θ)
            (width n R θ), ← div_div, mul_div_cancel_right₀ _ hw.ne', mul_div_cancel₀]
        linarith [hT.1]
      · simp only [nearT] at h0 hy q
        obtain ⟨p1, p2⟩ := hly y h0 hy
        rw [bump, hfract i (root n θ + 2 * width n R θ - lean n R θ * y)
          ⟨by linarith, by linarith⟩ (by linarith), abs_of_nonneg (by linarith),
          show (2 * width n R θ - (root n θ + 2 * width n R θ - lean n R θ * y - root n θ)) =
            lean n R θ * y by ring, clip_of_mem ⟨div_nonneg p1 hw.le, (div_le_one hw).2 p2⟩,
          lean, div_mul_eq_mul_div, div_div, mul_comm (width n R θ) y, mul_comm (top n R θ)
            (width n R θ), ← div_div, mul_div_cancel_right₀ _ hw.ne', mul_div_cancel₀]
        linarith [hT.1]
      · simp only at hy a b
        subst hy
        simp only [farT, nearT, hTl] at a b
        rw [bump, hfract i _ ⟨by linarith, by linarith⟩ rfl, clip_of_one_le, mul_one]
        rw [one_le_div₀ hw]
        linarith [abs_le.2 (show -width n R θ ≤ t + i - turned (top n R θ) - root n θ ∧
          t + i - turned (top n R θ) - root n θ ≤ width n R θ from
            ⟨by linarith, by linarith⟩)]
  · rintro (e | ⟨i, e⟩)
    swap
    · exact ⟨i, .inr (.inl e)⟩
    set u := Int.fract (t - turned y) with hu
    have hu0 := Int.fract_nonneg (t - turned y)
    have hu1 := Int.fract_lt_one (t - turned y)
    obtain ⟨i, hi⟩ : ∃ i : ℤ, t + i - turned y = u :=
      ⟨-⌊t - turned y⌋, by rw [hu, Int.fract]; push_cast; ring⟩
    rw [bump, ← hu] at e
    set x := (2 * width n R θ - |u - root n θ|) / width n R θ
    have hx : x * width n R θ = 2 * width n R θ - |u - root n θ| := div_mul_cancel₀ _ hw.ne'
    rcases le_or_gt x 0 with h0 | h0
    · rw [clip_of_nonpos h0, mul_zero] at e
      subst e
      rw [turned_of_le (by norm_num), sub_zero] at hi
      have hd : 2 * width n R θ ≤ |u - root n θ| := by
        linarith [mul_nonpos_of_nonpos_of_nonneg h0 hw.le]
      rcases abs_choice (u - root n θ) with q | q <;> rw [q] at hd
      · exact ⟨i, .inl ⟨rfl, by linarith, by linarith⟩⟩
      · exact ⟨i + 1, .inl ⟨rfl, by push_cast; linarith, by push_cast; linarith⟩⟩
    rcases le_or_gt x 1 with h1' | h1'
    · rw [clip_of_mem ⟨h0.le, h1'⟩] at e
      have hy0 : 0 ≤ y := e ▸ mul_nonneg (by linarith [hT.1]) h0.le
      have hy1 : y ≤ top n R θ := e ▸ mul_le_of_le_one_right (by linarith [hT.1]) h1'
      have hly : lean n R θ * y = x * width n R θ := by
        rw [e, ← mul_assoc, hTl]
        ring
      refine ⟨i, .inr (.inr (.inl ⟨hy0, hy1, ?_⟩))⟩
      rcases abs_choice (u - root n θ) with q | q <;> rw [q] at hx
      · right
        show t + i = nearT n R θ y
        rw [nearT, hly, hx]
        linarith
      · left
        show t + i = farT n R θ y
        rw [farT, hly, hx]
        linarith
    · rw [clip_of_one_le h1'.le, mul_one] at e
      subst e
      have hd : |u - root n θ| ≤ width n R θ := by
        linarith [mul_le_mul_of_nonneg_right h1'.le hw.le]
      obtain ⟨q1, q2⟩ := abs_le.1 hd
      refine ⟨i, .inr (.inr (.inr ⟨rfl, ?_, ?_⟩))⟩
      · show farT n R θ (top n R θ) ≤ t + i
        rw [farT, hTl]
        linarith
      · show t + i ≤ nearT n R θ (top n R θ)
        rw [nearT, hTl]
        linarith

/-- The push and turn of a thickened collar. -/
def boxMap : Circle × Icc (-1 : ℝ) 1 × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (-1 : ℝ) 1 × Icc (0 : ℝ) 1 :=
  let d : Circle × Icc (-1 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ :=
    fun p => circleBump n R θ p.1 * (1 - p.2.2)
  have hd : ∀ p, d p ∈ Ico (0 : ℝ) (1 / 2) := fun p => by
    obtain ⟨a, b⟩ := h.circleBump_mem p.1
    obtain ⟨-, ⟨r, r0, r1⟩⟩ := p.2
    exact ⟨mul_nonneg a (sub_nonneg.2 p.2.2.2.2),
      lt_of_le_of_lt (mul_le_of_le_one_right a (by linarith [p.2.2.2.1])) b⟩
  have hdc : Continuous d := by
    have := h.continuous_circleBump
    fun_prop
  let push : Circle × Icc (-1 : ℝ) 1 × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (-1 : ℝ) 1 × Icc (0 : ℝ) 1 :=
    { toFun := fun p => (p.1, ⟨p.2.1 + d p * (1 - |(p.2.1 : ℝ)|), by
        obtain ⟨a, b⟩ := hd p
        obtain ⟨x0, x1⟩ := p.2.1.2
        rcases le_total 0 (p.2.1 : ℝ) with q | q
        · rw [abs_of_nonneg q]
          constructor <;> nlinarith
        · rw [abs_of_nonpos q]
          constructor <;> nlinarith⟩, p.2.2)
      invFun := fun p => (p.1, ⟨max ((p.2.1 - d p) / (1 + d p)) ((p.2.1 - d p) / (1 - d p)), by
        obtain ⟨a, b⟩ := hd p
        obtain ⟨x0, x1⟩ := p.2.1.2
        refine ⟨le_max_of_le_left ?_, max_le ?_ ?_⟩
        · rw [le_div_iff₀ (by linarith)]; linarith
        · rw [div_le_one (by linarith)]; linarith
        · rw [div_le_one (by linarith)]; linarith⟩, p.2.2)
      left_inv := fun p => by
        obtain ⟨u, ⟨x, x0, x1⟩, r⟩ := p
        refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
        obtain ⟨a, b⟩ := hd (u, ⟨x, x0, x1⟩, r)
        show max ((x + d (u, ⟨x, x0, x1⟩, r) * (1 - |x|) - d (u, ⟨x, x0, x1⟩, r)) /
          (1 + d (u, ⟨x, x0, x1⟩, r))) ((x + d (u, ⟨x, x0, x1⟩, r) * (1 - |x|) -
            d (u, ⟨x, x0, x1⟩, r)) / (1 - d (u, ⟨x, x0, x1⟩, r))) = x
        generalize d (u, ⟨x, x0, x1⟩, r) = e at a b ⊢
        rcases le_total 0 x with q | q
        · rw [abs_of_nonneg q, max_eq_right]
          · rw [div_eq_iff (by linarith)]; ring
          · rw [div_le_div_iff₀ (by linarith) (by linarith)]
            nlinarith [mul_nonneg a q]
        · rw [abs_of_nonpos q, max_eq_left]
          · rw [div_eq_iff (by linarith)]; ring
          · rw [div_le_div_iff₀ (by linarith) (by linarith)]
            nlinarith [mul_nonpos_of_nonneg_of_nonpos a q]
      right_inv := fun p => by
        obtain ⟨u, ⟨x, x0, x1⟩, r⟩ := p
        refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
        obtain ⟨a, b⟩ := hd (u, ⟨x, x0, x1⟩, r)
        show max ((x - d (u, ⟨x, x0, x1⟩, r)) / (1 + d (u, ⟨x, x0, x1⟩, r)))
          ((x - d (u, ⟨x, x0, x1⟩, r)) / (1 - d (u, ⟨x, x0, x1⟩, r))) +
          d (u, ⟨x, x0, x1⟩, r) * (1 - |max ((x - d (u, ⟨x, x0, x1⟩, r)) /
            (1 + d (u, ⟨x, x0, x1⟩, r))) ((x - d (u, ⟨x, x0, x1⟩, r)) /
              (1 - d (u, ⟨x, x0, x1⟩, r)))|) = x
        generalize d (u, ⟨x, x0, x1⟩, r) = e at a b ⊢
        rcases le_total e x with q | q
        · rw [max_eq_right (div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)),
            abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
          have := div_mul_cancel₀ (x - e) (show (1 - e) ≠ 0 by linarith)
          linarith
        · rw [max_eq_left, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
            (by linarith))]
          · have := div_mul_cancel₀ (x - e) (show (1 + e) ≠ 0 by linarith)
            linarith
          · rw [div_le_div_iff₀ (by linarith) (by linarith)]
            nlinarith
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine continuous_fst.prodMk ((Continuous.subtype_mk ?_ _).prodMk (by fun_prop))
        exact ((by fun_prop : Continuous fun p : Circle × Icc (-1 : ℝ) 1 × Icc (0 : ℝ) 1 =>
          (p.2.1 : ℝ) - d p).div (by fun_prop) fun p => by linarith [(hd p).1]).max
          ((by fun_prop : Continuous fun p : Circle × Icc (-1 : ℝ) 1 × Icc (0 : ℝ) 1 =>
          (p.2.1 : ℝ) - d p).div (by fun_prop) fun p => by linarith [(hd p).2]) }
  push.trans
    { toFun := fun p => (p.1 * Circle.exp (2 * Real.pi * turned p.2.1), p.2)
      invFun := fun p => (p.1 * (Circle.exp (2 * Real.pi * turned p.2.1))⁻¹, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

theorem boxMap_apply (t : ℝ) (x : Icc (-1 : ℝ) 1) (r : Icc (0 : ℝ) 1) :
    ∃ x' : Icc (-1 : ℝ) 1, (x' : ℝ) = x + bump n R θ t * (1 - r) * (1 - |(x : ℝ)|) ∧
      h.boxMap (Circle.exp (2 * Real.pi * t), x, r) =
        (Circle.exp (2 * Real.pi * (t + turned x')), x', r) := by
  refine ⟨(h.boxMap (Circle.exp (2 * Real.pi * t), x, r)).2.1, ?_, ?_⟩
  · show (x : ℝ) + circleBump n R θ _ * (1 - r) * (1 - |(x : ℝ)|) = _
    rw [circleBump_exp]
  · rw [mul_add, Circle.exp_add]
    rfl

theorem boxMap_snd (p : Circle × Icc (-1 : ℝ) 1 × Icc (0 : ℝ) 1) :
    (h.boxMap p).2.2 = p.2.2 := rfl

/-- On the two sides of a collar the map is the identity. -/
theorem boxMap_eq_self {p : Circle × Icc (-1 : ℝ) 1 × Icc (0 : ℝ) 1}
    (hp : |(p.2.1 : ℝ)| = 1) : h.boxMap p = p := by
  obtain ⟨u, x, r⟩ := p
  obtain ⟨t, -, rfl⟩ := exists_eq_exp_two_pi u
  obtain ⟨x', hx', e⟩ := h.boxMap_apply t x r
  simp only at hp
  obtain rfl : x' = x := Subtype.ext (by rw [hx', hp]; ring)
  rw [e]
  refine Prod.ext (exp_two_pi_eq_iff.2 ?_) rfl
  rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.1 hp with q | q <;> rw [q]
  · exact ⟨1, by rw [turned_of_ge (by norm_num)]; norm_num⟩
  · exact ⟨0, by rw [turned_of_le (by norm_num)]; norm_num⟩

end IsKnots

/-! ### In a manifold -/

variable {M : Type*} [TopologicalSpace M] {g : ℕ} {bd : Set M} {φ : ℝ × ℝ → M} {C U : Set M}
  {D : Fin g → Metric.closedBall (0 : ℂ) 1 → M} {G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M} {w : ℝ}
  (W : AnnulusCollar bd φ C U D G w)

open scoped Classical in
/-- The bijection of the manifold that is the push and turn on the collar, the identity off it. -/
def pushTwist (h : IsKnots n R θ) : M ≃ M :=
  Equiv.Perm.extendDomain h.boxMap.toEquiv (Equiv.ofInjective W.toFun W.isEmbedding.injective)

variable (h : IsKnots n R θ)

theorem pushTwist_apply (p : Circle × Icc (-1 : ℝ) 1 × Icc (0 : ℝ) 1) :
    pushTwist W h (W.toFun p) = W.toFun (h.boxMap p) := by
  classical
  exact Equiv.Perm.extendDomain_apply_image h.boxMap.toEquiv
    (Equiv.ofInjective W.toFun W.isEmbedding.injective) p

theorem pushTwist_of_notMem {x : M} (hx : x ∉ range W.toFun) : pushTwist W h x = x := by
  classical
  exact Equiv.Perm.extendDomain_apply_not_subtype _ _ hx

theorem pushTwist_mem_iff {S : Set M}
    (hS : ∀ p, W.toFun (h.boxMap p) ∈ S ↔ W.toFun p ∈ S) {x : M} :
    pushTwist W h x ∈ S ↔ x ∈ S := by
  by_cases hx : x ∈ range W.toFun
  · obtain ⟨p, rfl⟩ := hx
    rw [pushTwist_apply, hS]
  · rw [pushTwist_of_notMem W h hx]

theorem pushTwist_mem_C_iff {x : M} : pushTwist W h x ∈ C ↔ x ∈ C :=
  pushTwist_mem_iff W h fun _ => iff_of_true (W.subset ⟨_, rfl⟩) (W.subset ⟨_, rfl⟩)

theorem pushTwist_mem_U_iff {x : M} : pushTwist W h x ∈ U ↔ x ∈ U :=
  pushTwist_mem_iff W h fun p => by rw [W.mem_U_iff, W.mem_U_iff, h.boxMap_snd]

theorem pushTwist_mem_bd_iff {x : M} : pushTwist W h x ∈ bd ↔ x ∈ bd :=
  pushTwist_mem_iff W h fun p => by rw [W.mem_bd_iff, W.mem_bd_iff, h.boxMap_snd]

/-- The bijection and its inverse are continuous on the compression body. -/
theorem continuousOn_pushTwist [T2Space M] (hC : IsClosed C) :
    ContinuousOn (pushTwist W h) C ∧ ContinuousOn (pushTwist W h).symm C := by
  obtain ⟨O, hO, hOC⟩ := W.exists_isOpen
  have hW : IsClosed (range W.toFun) := (isCompact_range W.isEmbedding.continuous).isClosed
  have hcover : C = range W.toFun ∪ C \ O := by
    refine Subset.antisymm (fun y hy => ?_) (union_subset W.subset sdiff_subset)
    by_cases hyO : y ∈ O
    · obtain ⟨p, -, rfl⟩ := hOC.subset ⟨hyO, hy⟩
      exact Or.inl ⟨p, rfl⟩
    · exact Or.inr ⟨hy, hyO⟩
  have hfix : ∀ y ∈ C \ O, pushTwist W h y = y := fun y hy => by
    by_cases hyW : y ∈ range W.toFun
    · obtain ⟨p, rfl⟩ := hyW
      rw [pushTwist_apply, h.boxMap_eq_self]
      refine le_antisymm (abs_le.2 p.2.1.2) ?_
      by_contra hc
      rw [not_le, abs_lt] at hc
      exact hy.2 (hOC.superset ⟨p, hc, rfl⟩).1
    · exact pushTwist_of_notMem W h hyW
  have key : ∀ (f : M → M) (Q : Circle × Icc (-1 : ℝ) 1 × Icc (0 : ℝ) 1 ≃ₜ
      Circle × Icc (-1 : ℝ) 1 × Icc (0 : ℝ) 1), (∀ p, f (W.toFun p) = W.toFun (Q p)) →
      (∀ y ∈ C \ O, f y = y) → ContinuousOn f C := by
    intro f Q h1 h2
    rw [hcover]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr h2) hW (hC.sdiff hO)
    rw [continuousOn_iff_continuous_domRestrict]
    refine (((W.isEmbedding.continuous.comp Q.continuous).comp
      W.isEmbedding.toHomeomorph.symm.continuous)).congr fun x => ?_
    obtain ⟨p, hp⟩ := W.isEmbedding.toHomeomorph.surjective x
    subst hp
    show W.toFun (Q (W.isEmbedding.toHomeomorph.symm _)) = f (W.toFun p)
    rw [Homeomorph.symm_apply_apply, h1]
  refine ⟨key _ h.boxMap (pushTwist_apply W h) hfix,
    key _ h.boxMap.symm (fun p => ?_) fun y hy => ?_⟩
  · rw [Equiv.symm_apply_eq, pushTwist_apply, Homeomorph.apply_symm_apply]
  · rw [Equiv.symm_apply_eq, hfix y hy]

/-- The bijection on the inner side of the middle. -/
theorem pushTwist_strip_middle (t : ℝ) :
    pushTwist W h (strip W (t, 0)) =
      strip W (t + turned (bump n R θ t), bump n R θ t) := by
  rw [strip_of_mem W (by norm_num), pushTwist_apply]
  obtain ⟨x', hx', e⟩ := h.boxMap_apply t ⟨0, by norm_num, by norm_num⟩ 0
  simp only [Icc.coe_zero, sub_zero, mul_one, abs_zero, zero_add] at hx'
  rw [e, ← hx', strip_of_mem W x'.2]

/-- The bijection on the fibre through the base point. -/
theorem pushTwist_strip_fibre {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    pushTwist W h (strip W (0, y)) = strip W (turned y, y) := by
  rw [strip_of_mem W hy, pushTwist_apply]
  obtain ⟨x', hx', e⟩ := h.boxMap_apply 0 ⟨y, hy⟩ 0
  rw [h.bump_zero, zero_mul, zero_mul, add_zero] at hx'
  simp only at hx'
  rw [e, zero_add, ← hx', strip_of_mem W x'.2]

variable {l : Fin 2 → Circle → M} (hGl : ∀ s u, G s (u, 0) = l s u)
include hGl

/-- **The new loops in the strip.** -/
theorem strip_mem_image_loops_iff {p : ℝ × ℝ} (hp : p.2 ∈ Icc (-1 : ℝ) 1) :
    (strip W p ∈ pushTwist W h '' range (l 0) ↔ p.2 = bump n R θ (p.1 - turned p.2)) ∧
      (strip W p ∈ pushTwist W h '' range (l 1) ↔ ∃ i : ℤ, p.1 + i = turned p.2) := by
  obtain ⟨t, y⟩ := p
  simp only at hp ⊢
  constructor
  · constructor
    · rintro ⟨_, ⟨u, rfl⟩, e⟩
      obtain ⟨v, -, rfl⟩ := exists_eq_exp_two_pi u
      rw [loop_zero_eq_strip W hGl, pushTwist_strip_middle, strip_eq_strip_iff W ?_ hp] at e
      · obtain ⟨e1, i, e2⟩ := e
        simp only at e1 e2
        have e3 : v = t - turned y + i := by rw [e1] at e2; linarith
        rw [e3, bump_add_int] at e1
        exact e1.symm
      · have := h.bump_mem v
        exact ⟨by linarith [this.1], by linarith [this.2, h.top_mem.2]⟩
    · intro e
      refine ⟨strip W (t - turned y, 0),
        ⟨Circle.exp (2 * Real.pi * (t - turned y)), loop_zero_eq_strip W hGl _⟩, ?_⟩
      rw [pushTwist_strip_middle, ← e, sub_add_cancel]
  · constructor
    · rintro ⟨_, ⟨u, rfl⟩, e⟩
      by_cases hW : l 1 u ∈ range W.toFun
      · obtain ⟨⟨q, x, r⟩, hq⟩ := hW
        have hm := (W.meet_one u 0 (q, x, r)).1 ((hGl 1 u).trans hq.symm)
        obtain ⟨h1, h2, -⟩ := hm
        simp only at h1 h2
        subst h1 h2
        rw [← hq, show W.toFun ((1 : Circle), x, 0) = strip W (0, (x : ℝ)) by
          rw [strip_of_mem W x.2]; simp, pushTwist_strip_fibre W h x.2,
          strip_eq_strip_iff W x.2 hp] at e
        obtain ⟨e1, i, e2⟩ := e
        simp only at e1 e2
        exact ⟨i, by rw [← e1]; linarith⟩
      · rw [pushTwist_of_notMem W h hW] at e
        exact absurd ⟨_, e.symm⟩ hW
    · rintro ⟨i, e⟩
      refine ⟨strip W (0, y), ?_, ?_⟩
      · exact (strip_mem_range_loop_one_iff W hGl hp).2 ⟨0, by simp⟩
      · rw [pushTwist_strip_fibre W h hp, ← strip_add_int W (t, y) i]
        simp [e]

omit hGl

/-- The shear of the plane that the bijection makes on the boundary. -/
def collarShear : ℝ × ℝ ≃ₜ ℝ × ℝ :=
  shear (a := w / 4) (b := w / 2) (by linarith [W.width.1]) (by linarith [W.width.1])
    (by linarith [W.width.1, W.width.2])

include W in
theorem profile_of_mem {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    profile (w / 4) (w / 2) (w * y) = turned y := by
  obtain ⟨hw0, hw1⟩ := W.width
  rcases lt_or_ge y 0 with q | q
  · have hm : w * y ∈ Ico (-w) 0 := ⟨by nlinarith [hy.1], mul_neg_of_pos_of_neg hw0 q⟩
    have hf : ⌊w * y⌋ = -1 := Int.floor_eq_iff.2
      ⟨by push_cast; linarith [hm.1], by push_cast; linarith [hm.2]⟩
    rw [profile, Int.fract, hf, ramp, turned_of_le (by linarith), min_eq_left]
    · norm_num
    · refine le_max_of_le_right ?_
      rw [one_le_div₀ (by linarith)]
      push_cast
      linarith [hm.1]
  · have hm : w * y ∈ Icc 0 w := ⟨mul_nonneg hw0.le q, by nlinarith [hy.2]⟩
    have hf : ⌊w * y⌋ = 0 := Int.floor_eq_iff.2
      ⟨by push_cast; exact hm.1, by push_cast; linarith [hm.2]⟩
    rw [profile, Int.fract, hf, ramp, turned, max_min_distrib_left, max_eq_right zero_le_one,
      Int.cast_zero, zero_add, sub_zero]
    congr 2
    field_simp
    ring

/-- **On the axes the bijection is the shear.** -/
theorem pushTwist_axis (hd : Continuous φ ∧ range φ = bd ∧
      ∀ x y, φ x = φ y ↔ ∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ))) (j : Fin 2) (t : ℝ) :
    pushTwist W h (φ (axisPoint j t)) = φ (collarShear W (axisPoint j t)) := by
  obtain ⟨hw0, hw1⟩ := W.width
  have ha : (0 : ℝ) < w / 4 := by linarith
  have hab : w / 4 < w / 2 := by linarith
  have hb : w / 2 < 1 := by linarith
  -- at a point of the collar on the boundary
  have hband : ∀ (x : Icc (-1 : ℝ) 1) (s : ℝ), (j = 0 → (x : ℝ) = 0) → (j = 1 → s = 0) →
      pushTwist W h (φ (w * x, s)) = φ (w * x, s + turned x) := fun x s _ _ => by
    rw [← W.apply_one, pushTwist_apply]
    obtain ⟨x', hx', e⟩ := h.boxMap_apply s x 1
    simp only [Icc.coe_one, sub_self, mul_zero, zero_mul, add_zero] at hx'
    obtain rfl : x' = x := Subtype.ext hx'
    rw [e, W.apply_one]
  fin_cases j
  · show pushTwist W h (φ (0, t)) = φ (0, t + profile (w / 4) (w / 2) 0)
    have := hband ⟨0, by norm_num, by norm_num⟩ t (fun _ => rfl) (by simp)
    simp only [mul_zero, turned_of_le (show (0 : ℝ) ≤ 1 / 4 by norm_num), add_zero] at this
    rw [this, profile_zero ha hab hb, add_zero]
  · show pushTwist W h (φ (t, 0)) = φ (t, 0 + profile (w / 4) (w / 2) t)
    rw [zero_add]
    by_cases hx : ∃ i : ℤ, t + i ∈ Icc (-w) w
    · obtain ⟨i, hi⟩ := hx
      have hy : (t + i) / w ∈ Icc (-1 : ℝ) 1 := by
        constructor
        · rw [le_div_iff₀ hw0]; linarith [hi.1]
        · rw [div_le_one hw0]; exact hi.2
      have := hband ⟨_, hy⟩ 0 (by simp) (fun _ => rfl)
      rw [zero_add, ← profile_of_mem W hy] at this
      simp only [mul_div_cancel₀ _ hw0.ne'] at this
      rw [show φ (t, 0) = φ (t + i, 0) from (hd.2.2 _ _).2 ⟨-i, 0, by simp⟩, this,
        profile_add_intCast]
      exact (hd.2.2 _ _).2 ⟨i, i, by simp⟩
    · push Not at hx
      have hout : φ (t, 0) ∉ range W.toFun := by
        rintro ⟨⟨u, x, r⟩, e⟩
        obtain ⟨s, -, rfl⟩ := exists_eq_exp_two_pi u
        obtain rfl : r = 1 := Subtype.ext ((W.mem_bd_iff _).1 (e ▸ hd.2.1 ▸ mem_range_self _))
        rw [W.apply_one, hd.2.2] at e
        obtain ⟨i, k, e⟩ := e
        simp only [Prod.mk_add_mk, Prod.mk.injEq] at e
        exact hx i ⟨by nlinarith [x.2.1], by nlinarith [x.2.2]⟩
      rw [pushTwist_of_notMem W h hout]
      -- there the shear moves by a whole number
      have h1 := hx (-⌊t⌋ : ℤ)
      have h2 := hx (-⌊t⌋ - 1 : ℤ)
      simp only [mem_Icc, not_and_or, not_le, Int.cast_neg, Int.cast_sub, Int.cast_one] at h1 h2
      have hf0 := Int.floor_le t
      have hf1 := Int.lt_floor_add_one t
      have hr : ramp (w / 4) (w / 2) (Int.fract t) = 1 := by
        refine min_eq_left (le_max_of_le_right ?_)
        rw [Int.fract, one_le_div₀ (by linarith)]
        rcases h1 with q | q <;> linarith
      rw [profile, hr]
      exact (hd.2.2 _ _).2 ⟨0, -(⌊t⌋ + 1), by simp⟩

end FloerTheory.BorderedUniqueness.FingerDrawing

end
