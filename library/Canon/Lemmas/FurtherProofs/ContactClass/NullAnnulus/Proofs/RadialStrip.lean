/-
The strip from a new binding circle to the old binding.
-/
import Canon.Lemmas.FloerAnalysis.Stab.ModelPoints
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.PairAnnulus
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.CrossingStrip

/-!
# The strip from a new binding circle to the old binding

In an open book with two more binding circles about a point of the binding, a strip runs in the page
from one of them across the flat annulus about both to the old binding.  Near the new circle it lies
in a sector of the page, and near the old binding in a corridor.

## Main results

* `FurtherProofs.ContactClass.IsPairBook.exists_isRadialStrip`
-/

open Set Function Filter Topology Metric FarFloer.Contact
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

/-! ### The two parts of the half plane -/

/-- The part between the annulus and the old binding. -/
private def outerPart : Set ℂ :=
  (ball 0 36 \ closedBall 0 20) ∪ {ζ | |ζ.re| < 1 ∧ -40 < ζ.im ∧ ζ.im < -30}

/-- The part between the annulus and the zero `-i`. -/
private def innerPart : Set ℂ :=
  (ball 0 10 \ closedBall 0 5) ∪ {ζ | 8 * |ζ.re| < ‖ζ‖ ^ 2 - 1 ∧ ζ.im < 0 ∧ ‖ζ‖ < 10}

private theorem isOpen_outerPart : IsOpen outerPart :=
  (isOpen_ball.sdiff isClosed_closedBall).union
    ((isOpen_lt Complex.continuous_re.abs continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)))

private theorem isOpen_innerPart : IsOpen innerPart :=
  (isOpen_ball.sdiff isClosed_closedBall).union
    ((isOpen_lt (Complex.continuous_re.abs.const_mul 8)
      ((continuous_norm.pow 2).sub continuous_const)).inter
      ((isOpen_lt Complex.continuous_im continuous_const).inter
        (isOpen_lt continuous_norm continuous_const)))

private theorem isPreconnected_outerPart : IsPreconnected outerPart := by
  have h1 : Convex ℝ {ζ : ℂ | |ζ.re| < 1 ∧ -40 < ζ.im ∧ ζ.im < -30} := by
    simp only [abs_lt]
    exact ((convex_Ioo (-1 : ℝ) 1).linear_preimage Complex.reLm).inter
      ((convex_Ioo (-40 : ℝ) (-30)).linear_preimage Complex.imLm)
  refine IsPreconnected.union (-33 * Complex.I) ?_ ?_
    (FloerAnalysis.Stab.isPreconnected_annulus_of_nonneg (by norm_num)) h1.isPreconnected
  · simp
    norm_num
  · simp
    norm_num

private theorem isPreconnected_innerPart : IsPreconnected innerPart := by
  have h1 : IsPreconnected (ball (0 : ℂ) 10 \ closedBall 0 5) :=
    FloerAnalysis.Stab.isPreconnected_annulus_of_nonneg (by norm_num)
  have h7 : (-7 * Complex.I) ∈ ball (0 : ℂ) 10 \ closedBall 0 5 := by
    simp
    norm_num
  refine isPreconnected_of_forall (-7 * Complex.I) fun ζ hζ => ?_
  by_cases h2 : ζ ∈ ball (0 : ℂ) 10 \ closedBall 0 5
  · exact ⟨_, subset_union_left, h7, h2, h1⟩
  obtain ⟨h3, h4, h5⟩ := hζ.resolve_left h2
  have h6 : ‖ζ‖ ≤ 5 := by
    by_contra! h6
    exact h2 ⟨mem_ball_zero_iff.2 h5, fun h => h6.not_ge (mem_closedBall_zero_iff.1 h)⟩
  have h8 := (abs_le.1 ((Complex.abs_im_le_norm ζ).trans h6)).1
  have h9 := (Complex.abs_re_le_norm ζ).trans h6
  -- the vertical line below the point
  have hv : IsPreconnected ((fun y : ℝ => (⟨ζ.re, y⟩ : ℂ)) '' Icc (-7) ζ.im) := by
    refine isPreconnected_Icc.image _ (Continuous.continuousOn ?_)
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  have hn : ∀ y : ℝ, ‖(⟨ζ.re, y⟩ : ℂ)‖ ^ 2 = |ζ.re| ^ 2 + y ^ 2 := fun y => by
    rw [Complex.sq_norm, Complex.normSq_mk, sq_abs]
    ring
  have hn' : ‖ζ‖ ^ 2 = |ζ.re| ^ 2 + ζ.im ^ 2 := hn ζ.im
  refine ⟨(ball 0 10 \ closedBall 0 5) ∪ (fun y : ℝ => (⟨ζ.re, y⟩ : ℂ)) '' Icc (-7) ζ.im,
    union_subset subset_union_left ?_, Or.inl h7, Or.inr ⟨ζ.im, ⟨le_trans (by norm_num) h8, le_rfl⟩,
        rfl⟩,
    h1.union ⟨ζ.re, -7⟩ ?_ ⟨-7, ⟨le_rfl, le_trans (by norm_num) h8⟩, rfl⟩ hv⟩
  · rintro _ ⟨y, hy, rfl⟩
    have h10 := hn y
    refine Or.inr ⟨?_, hy.2.trans_lt h4, ?_⟩
    · show 8 * |ζ.re| < _
      nlinarith [hy.2]
    · refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
      rw [h10]
      nlinarith [hy.1, hy.2, abs_nonneg ζ.re]
  · have h10 := hn (-7)
    rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le]
    constructor <;> nlinarith [norm_nonneg (⟨ζ.re, -7⟩ : ℂ), abs_nonneg ζ.re]

/-! ### The points of the strip -/

/-- The condition on the points of the strip. -/
private def IsStripPoint (ζ : ℂ) (θ : ℝ) : Prop :=
  |ζ.re| ≤ 36 ∧ -40 ≤ ζ.im ∧ ζ.im ≤ 36 ∧ (‖ζ‖ ≤ 4 → ∃ x ψ : ℝ, 0 ≤ x ∧ |ψ| ≤ π / 8 ∧
    ζ = pairPoint (x * Complex.exp (ψ * Complex.I)) ∧ θ = π - ψ)

private theorem abs_arg_le {z : ℂ} (h : 4 * |z.im| < z.re) : |z.arg| ≤ π / 8 := by
  have h0 : 0 < z.re := (mul_nonneg (by norm_num) (abs_nonneg z.im)).trans_lt h
  by_contra! h2
  have h3 := Real.mul_abs_le_abs_sin (Complex.abs_arg_le_pi_div_two_iff.2 h0.le)
  rw [Complex.sin_arg, abs_div, abs_norm,
    le_div_iff₀ (norm_pos_iff.2 fun h => h0.ne' (by rw [h, Complex.zero_re]))] at h3
  have h4 : 1 / 4 < 2 / π * |z.arg| := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ Real.pi_pos]
    linarith
  nlinarith [Complex.re_le_norm z, norm_nonneg z]

/-- The points beside the zero `-i` lie on the rays of small angle. -/
private theorem exists_pairPoint {ζ : ℂ} (h : 8 * |ζ.re| < ‖ζ‖ ^ 2 - 1) (h4 : ‖ζ‖ ≤ 4) :
    ∃ x : ℝ, 0 ≤ x ∧ |(pairFunction ζ).arg| ≤ π / 8 ∧
      ζ = pairPoint (x * Complex.exp ((pairFunction ζ).arg * Complex.I)) := by
  have h0 : ζ - Complex.I ≠ 0 := fun h0 => by
    rw [sub_eq_zero.1 h0] at h
    norm_num at h
  set m := (ζ + Complex.I) / (ζ - Complex.I)
  have h1 : m - 1 = 2 * Complex.I / (ζ - Complex.I) := by
    rw [div_sub_one h0]
    congr 1
    ring
  have hm : m ≠ 1 := fun h2 => by
    rw [h2, sub_self, eq_comm, div_eq_zero_iff, or_iff_left h0] at h1
    simp at h1
  have h2 : pairPoint m = ζ := by
    rw [pairPoint, h1, div_add_one h0]
    field_simp
    ring
  have h3 := pairFunction_pairPoint hm (h2.symm ▸ h4)
  rw [h2] at h3
  refine ⟨‖m‖, norm_nonneg m, abs_arg_le ?_, ?_⟩
  · have h5 : |(pairFunction ζ).im| ≤ 2 * |ζ.re| := by
      show |2 * Real.smoothTransition (5 - ‖ζ‖ ^ 2 / 4) * ζ.re| ≤ _
      rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two (Real.smoothTransition.nonneg _))]
      nlinarith [abs_nonneg ζ.re, Real.smoothTransition.le_one (5 - ‖ζ‖ ^ 2 / 4)]
    show _ < ‖ζ‖ ^ 2 - 1
    linarith
  · rw [h3, Complex.arg_real_mul _ (pow_pos (norm_pos_iff.2 h0) 2), Complex.norm_mul_exp_arg_mul_I,
      h2]

/-- Near the zero `-i`. -/
private theorem norm_pairPoint_le_three {m : ℂ} (hm : ‖m‖ ≤ 1 / 2) :
    ‖pairPoint m‖ ≤ 3 ∧ (pairPoint m).im < 0 := by
  have h1 : m ≠ 1 := by
    rintro rfl
    norm_num at hm
  have h2 : 1 / 2 ≤ ‖m - 1‖ := by
    have := norm_sub_norm_le (1 : ℂ) m
    rw [norm_one, norm_sub_rev] at this
    exact (le_sub_comm.1 (hm.trans (by norm_num))).trans this
  have h3 := norm_add_le m 1
  rw [norm_one] at h3
  constructor
  · rw [pairPoint, norm_div, norm_mul, Complex.norm_I, one_mul, div_le_iff₀
      (lt_of_lt_of_le (by norm_num) h2)]
    linarith
  · have h4 := congrArg norm (pairPoint_add_I h1)
    rw [norm_mul] at h4
    by_contra! h5
    have h6 : ‖pairPoint m - Complex.I‖ ^ 2 ≤ ‖pairPoint m + Complex.I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp
      nlinarith
    have h7 := norm_pos_iff.2 (sub_ne_zero.2 (pairPoint_ne_I h1))
    have h8 := (sq_le_sq₀ h7.le (norm_nonneg _)).1 h6
    nlinarith

/-- The rays of small angle begin in the inner part. -/
private theorem pairPoint_mem_innerPart {x u : ℝ} (hx : 0 < x) (hx1 : x ≤ 1 / 2)
    (hu : |u| ≤ 1 / 5) : pairPoint (x * Complex.exp (u * Complex.I)) ∈ innerPart := by
  set m : ℂ := x * Complex.exp (u * Complex.I)
  have hm : ‖m‖ = x := norm_mul_exp hx.le u
  obtain ⟨h1, h2⟩ := norm_pairPoint_le_three (hm.trans_le hx1)
  have hm1 : m ≠ 1 := fun h3 => by
    rw [h3, norm_one] at hm
    exact hx1.not_gt (lt_of_lt_of_eq (by norm_num) hm)
  have h3 := pairFunction_pairPoint hm1 (by linarith)
  have h4 : 0 < ‖pairPoint m - Complex.I‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (pairPoint_ne_I hm1))) 2
  have hre : ‖pairPoint m‖ ^ 2 - 1 = ‖pairPoint m - Complex.I‖ ^ 2 * (x * Real.cos u) := by
    refine (congrArg Complex.re h3).trans ?_
    rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : 2 * (pairPoint m).re = ‖pairPoint m - Complex.I‖ ^ 2 * (x * Real.sin u) := by
    rw [pairFunction_eq (h1.trans (by norm_num))] at h3
    refine Eq.trans ?_ ((congrArg Complex.im h3).trans ?_)
    · simp
      ring
    · rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  refine Or.inr ⟨?_, h2, by linarith⟩
  have h5 := congrArg abs him
  rw [abs_mul, abs_two, abs_mul, abs_of_pos h4, abs_mul, abs_of_pos hx] at h5
  have h6 := (Real.abs_sin_le_abs (x := u)).trans hu
  have h7 := Real.one_sub_sq_div_two_le_cos (x := u)
  have h8 : 4 * |Real.sin u| < Real.cos u := by nlinarith [sq_abs u, abs_nonneg u]
  rw [hre]
  nlinarith [mul_lt_mul_of_pos_left h8 (mul_pos h4 hx)]

private theorem mem_strip {ζ : ℂ} (h : ζ ∈ outerPart ∪ innerPart ∪ (closedBall 0 20 \ ball 0 10)) :
    |ζ.re| ≤ 36 ∧ -40 < ζ.im ∧ pairFunction ζ ≠ 0 ∧ (‖ζ‖ ≤ 4 → ζ.im < 0) ∧
      IsStripPoint ζ (π - (pairFunction ζ).arg) := by
  have key : |ζ.re| ≤ 36 → -40 < ζ.im → ζ.im ≤ 36 → 1 < ‖ζ‖ →
      (‖ζ‖ ≤ 4 → ζ.im < 0 ∧ 8 * |ζ.re| < ‖ζ‖ ^ 2 - 1) → |ζ.re| ≤ 36 ∧ -40 < ζ.im ∧
        pairFunction ζ ≠ 0 ∧ (‖ζ‖ ≤ 4 → ζ.im < 0) ∧ IsStripPoint ζ (π - (pairFunction ζ).arg) := by
    refine fun h1 h2 h3 h4 h5 => ⟨h1, h2, fun h6 => ?_, fun h6 => (h5 h6).1, h1, h2.le, h3,
      fun h6 => ?_⟩
    · have h7 : ‖ζ‖ ^ 2 - 1 = 0 := congrArg Complex.re h6
      nlinarith
    · obtain ⟨x, h7, h8, h9⟩ := exists_pairPoint (h5 h6).2 h6
      exact ⟨x, _, h7, h8, h9, rfl⟩
  have h1 := Complex.abs_re_le_norm ζ
  have h2 := abs_le.1 (Complex.abs_im_le_norm ζ)
  simp only [outerPart, innerPart, mem_union, Set.mem_sdiff, mem_ball_zero_iff,
    mem_closedBall_zero_iff, mem_ofPred_eq, not_le, not_lt] at h
  rcases h with ((h | h) | h | h) | h
  · exact key (by linarith) ((neg_lt_neg (h.1.trans_le (by norm_num))).trans_le h2.1)
      (h2.2.trans h.1.le) (lt_of_le_of_lt (by norm_num) h.2)
      fun h3 =>
      by linarith
  · exact key (h.1.le.trans (by norm_num)) h.2.1 (h.2.2.le.trans (by norm_num)) (by linarith) fun h3
      => by linarith
  · exact key (h1.trans (h.1.le.trans (by norm_num)))
      ((neg_lt_neg (h.1.trans_le (by norm_num))).trans_le h2.1)
      (h2.2.trans (h.1.le.trans (by norm_num)))
      (lt_of_le_of_lt (by norm_num) h.2) fun h3 =>
      by linarith
  · exact key (h1.trans (h.2.2.le.trans (by norm_num)))
      ((neg_lt_neg (h.2.2.trans_le (by norm_num))).trans_le h2.1)
      (h.2.1.le.trans (by norm_num))
      (by nlinarith [abs_nonneg ζ.re])
      fun _ => ⟨h.2.1, h.1⟩
  · exact key (h1.trans (h.1.trans (by norm_num)))
      ((neg_lt_neg (h.1.trans_lt (by norm_num))).trans_le h2.1)
      (h2.2.trans (h.1.trans (by norm_num)))
      (lt_of_lt_of_le (by norm_num) h.2) fun h3 =>
      by linarith

/-! ### The strip -/

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n n' : ℕ} {L : Knot.Link (𝓡 3) M n}
  {T : Knot.Tube L} {L' : Knot.Link (𝓡 3) M n'} {T' : Knot.Tube L'} {ρ ρ' : M → ℂ} {t₀ σ : ℝ}
  {H H' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {j : Fin n} {e : Fin n → Fin n'} {a b : Fin n'}

/-- The ends of the strip. -/
private theorem IsPairBook.exists_end (h : IsPairBook o T ρ H j t₀ σ T' ρ' H' e a b) (hσ : 0 < σ)
    (hσ1 : 76 * σ ≤ 1) {i : Fin n'} {t : ℝ} (hi : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ ζ θ, -40 < ζ.im ∧
      (‖ζ‖ ≤ 4 → ζ.im < 0) ∧ IsStripPoint ζ θ ∧
        T' i (t, ((-r : ℝ) : ℂ)) = roundMap T j t₀ σ ζ θ) :
    ∃ ζ θ, IsStripPoint ζ θ ∧ L' i t = roundMap T j t₀ σ ζ θ := by
  have h3 : ∀ ζ : ℂ, ‖ζ‖ ≤ 3 → |ζ.re| ≤ 36 ∧ -40 ≤ ζ.im := fun ζ hζ =>
    ⟨(Complex.abs_re_le_norm ζ).trans (hζ.trans (by norm_num)),
      by linarith [(abs_le.1 (Complex.abs_im_le_norm ζ)).1]⟩
  have hm : ∀ κ r : ℝ, 0 < κ → 0 < r → r < 1 / 2 / κ →
      ‖(κ : ℂ) * ((-r : ℝ) : ℂ) * Complex.exp (-t * Complex.I)‖ ≤ 1 / 2 := fun κ r hκ hr hr' => by
    have h1 := Complex.norm_exp_ofReal_mul_I (-t)
    rw [Complex.ofReal_neg] at h1
    rw [norm_mul, h1, mul_one, norm_mul, Complex.norm_real, Complex.norm_real, norm_neg,
      Real.norm_of_nonneg hκ.le, Real.norm_of_nonneg hr.le]
    rw [lt_div_iff₀ hκ] at hr'
    linarith
  by_cases hie : i ∈ range e
  · obtain ⟨i, rfl⟩ := hie
    obtain ⟨r₁, hr₁, hr⟩ := h.exists_tube_eq
    obtain ⟨r, ⟨ζ, θ, -, -, hζ, he⟩, hr0, hr1⟩ := (hi.and (Ioo_mem_nhdsGT hr₁)).exists
    rw [hr i t _ (by
      rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg hr0.le]
      exact hr1.le)] at he
    obtain ⟨rfl, -, k, hk⟩ := T.injective he
    refine ⟨⟨ζ.re, -40⟩, π, ⟨hζ.1, le_rfl, by norm_num, fun h4 => ?_⟩, ?_⟩
    · have := (abs_le.1 ((Complex.abs_im_le_norm _).trans h4)).1
      norm_num at this
    · rw [h.apply_old, roundMap, add_neg_cancel, mul_zero, Complex.ofReal_zero, zero_mul, T.core]
      exact (congrArg (L i) (sub_eq_iff_eq_add'.1 hk)).trans ((L.periodic' i).int_mul k _)
  · rw [h.range_eq, notMem_compl_iff] at hie
    rcases hie with rfl | rfl
    · obtain ⟨κ, hκ, hκ'⟩ := h.tube_left
      obtain ⟨r, ⟨ζ, θ, h1, -, hζ, he⟩, hr0, hr1⟩ := (hi.and (Ioo_mem_nhdsGT
        (show 0 < min 1 (1 / 2 / κ) by positivity))).exists
      have h4 := (norm_pairPoint_le_three (hm κ r hκ hr0 (hr1.trans_le (min_le_right _ _)))).1
      rw [hκ' t _ (by
        rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg hr0.le]
        exact (hr1.trans_le (min_le_left _ _)).le)] at he
      obtain ⟨h5, h6⟩ := eq_of_roundMap_eq hσ hσ1 he (h3 _ h4).1 (h3 _ h4).2 hζ.1 hζ.2.1
      rw [h5] at h4 h6
      obtain ⟨x, ψ, -, hψ, -, rfl⟩ := hζ.2.2.2 (h4.trans (by norm_num))
      obtain ⟨k, hk⟩ := h6 h1.ne'
      refine ⟨-Complex.I, π - ψ, ⟨by simp, by norm_num, by norm_num, fun _ =>
        ⟨0, ψ, le_rfl, hψ, by simp [pairPoint, div_neg], rfl⟩⟩, ?_⟩
      rw [h.apply_left]
      refine (roundMap_eq_iff hσ hσ1 (by simp) (by simp) (by norm_num) (by norm_num)).2
        ⟨rfl, Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩⟩
      rw [sub_eq_iff_eq_add.1 hk]
      push_cast
      ring
    · obtain ⟨κ, hκ, hκ'⟩ := h.tube_right
      obtain ⟨r, ⟨ζ, θ, -, h1, hζ, he⟩, hr0, hr1⟩ := (hi.and (Ioo_mem_nhdsGT
        (show 0 < min 1 (1 / 2 / κ) by positivity))).exists
      obtain ⟨h4, h5⟩ :=
        norm_pairPoint_le_three (hm κ r hκ hr0 (hr1.trans_le (min_le_right _ _)))
      rw [hκ' t _ (by
        rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg hr0.le]
        exact (hr1.trans_le (min_le_left _ _)).le), Complex.conj_ofReal] at he
      rw [← norm_neg] at h4
      have h6 := (eq_of_roundMap_eq hσ hσ1 he (h3 _ h4).1 (h3 _ h4).2 hζ.1 hζ.2.1).1
      rw [← h6, Complex.neg_im] at h1
      linarith [h1 (by linarith)]

/-- **The strip from the new binding circle `a` to the old binding.** -/
theorem IsPairBook.exists_isRadialStrip [T2Space M] [CompactSpace M]
    (h : IsPairBook o T ρ H j t₀ σ T' ρ' H' e a b) (hT : IsTurnedBook o T ρ H) (hσ : 0 < σ)
    (hσ1 : 76 * σ ≤ 1) (hP : IsPreconnected (openPage L ρ)) :
    ∃ ε δ' f, IsRadialStrip T j t₀ σ T' ρ' ε δ' f := by
  have hO : ∀ {O : Set ℂ}, O ⊆ outerPart ∪ innerPart ∪ (closedBall 0 20 \ ball 0 10) →
      ∀ ζ ∈ O, |ζ.re| ≤ 36 ∧ -40 < ζ.im ∧ pairFunction ζ ≠ 0 := fun hO ζ hζ =>
    ⟨(mem_strip (hO hζ)).1, (mem_strip (hO hζ)).2.1, (mem_strip (hO hζ)).2.2.1⟩
  have hU := hO (subset_union_left.trans subset_union_left)
  have hV := hO (subset_union_right.trans subset_union_left)
  -- the annulus between the two parts
  have hn : ∀ z : ℂ, ‖-10 * Complex.I * z‖ = 10 * ‖z‖ := fun z => by simp
  have hA : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → roundMap T j t₀ σ (-10 * Complex.I * z) π =
      pagePoint T j t₀ σ (-10 * Complex.I * z) := fun z hz =>
    (pagePoint_of_le (by linarith [hn z])).symm
  have hR : (fun z => roundMap T j t₀ σ (-10 * Complex.I * z) π) '' {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ⊆
      pagePoint T j t₀ σ '' (closedBall 0 20 \ ball 0 10) := by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    refine ⟨_, ⟨mem_closedBall_zero_iff.2 ?_, fun h3 => ?_⟩, (hA z (by linarith)).symm⟩
    · linarith [hn z]
    · linarith [hn z, mem_ball_zero_iff.1 h3]
  have hdis : ∀ {O O' : Set ℂ}, O ⊆ outerPart ∪ innerPart ∪ (closedBall 0 20 \ ball 0 10) →
      O' ⊆ outerPart ∪ innerPart ∪ (closedBall 0 20 \ ball 0 10) → Disjoint O O' →
        Disjoint (pagePoint T j t₀ σ '' O) (pagePoint T j t₀ σ '' O') := fun h1 h2 h3 => by
    refine disjoint_left.2 ?_
    rintro _ ⟨ζ, hζ, rfl⟩ ⟨ζ', hζ', he⟩
    obtain ⟨h4, h5, h6⟩ := hO h1 ζ hζ
    obtain ⟨h7, h8, h9⟩ := hO h2 ζ' hζ'
    rw [pagePoint_eq h6, pagePoint_eq h9] at he
    rw [(eq_of_roundMap_eq hσ hσ1 he h7 h8.le h4 h5.le).1] at hζ'
    exact disjoint_left.1 h3 hζ hζ'
  have hU20 : ∀ ζ ∈ outerPart, 20 < ‖ζ‖ := by
    rintro ζ (hζ | hζ)
    · exact not_le.1 fun h1 => hζ.2 (mem_closedBall_zero_iff.2 h1)
    · linarith [(abs_le.1 (Complex.abs_im_le_norm ζ)).1, hζ.2.2]
  have hV10 : ∀ ζ ∈ innerPart, ‖ζ‖ < 10 := by
    rintro ζ (hζ | hζ)
    exacts [mem_ball_zero_iff.1 hζ.1, hζ.2.2]
  obtain ⟨r₁, hr₁, hr₁'⟩ := h.exists_tube_eq
  obtain ⟨κ, hκ, hκ'⟩ := h.tube_left
  obtain ⟨η, hη, hησ, hηr, hη5, hηκ⟩ : ∃ η > 0, η ≤ σ ∧ η ≤ r₁ ∧ η ≤ 1 / 5 ∧ κ * η ≤ 1 / 2 := by
    refine ⟨min (min σ r₁) (min (1 / 5) (1 / 2 / κ)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    rw [← le_div_iff₀' hκ]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hUV : Disjoint (pagePoint T j t₀ σ '' outerPart) (pagePoint T j t₀ σ '' innerPart) :=
    hdis (subset_union_left.trans subset_union_left) (subset_union_right.trans subset_union_left)
      (disjoint_left.2 fun ζ h1 h2 => (hU20 ζ h1).not_ge ((hV10 ζ h2).le.trans (by norm_num)))
  have hUR := (hdis (subset_union_left.trans subset_union_left) subset_union_right
    (disjoint_left.2 fun ζ h1 h2 => (hU20 ζ h1).not_ge (mem_closedBall_zero_iff.1 h2.1))).mono_right
      hR
  have hVR := (hdis (subset_union_right.trans subset_union_left) subset_union_right
    (disjoint_left.2 fun ζ h1 h2 => h2.2 (mem_ball_zero_iff.2 (hV10 ζ h1)))).mono_right hR
  have hAU : (fun z => roundMap T j t₀ σ (-10 * Complex.I * z) π) '' {z | 2 < ‖z‖ ∧ ‖z‖ < 2 + η} ⊆
      pagePoint T j t₀ σ '' outerPart := by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    refine ⟨_, Or.inl ⟨mem_ball_zero_iff.2 ?_, fun h3 => ?_⟩, (hA z
        (le_trans (by norm_num) h1.le)).symm⟩
    · linarith [hn z]
    · linarith [hn z, mem_closedBall_zero_iff.1 h3]
  have hAV : (fun z => roundMap T j t₀ σ (-10 * Complex.I * z) π) '' {z | 1 - η < ‖z‖ ∧ ‖z‖ < 1} ⊆
      pagePoint T j t₀ σ '' innerPart := by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    refine ⟨_, Or.inl ⟨mem_ball_zero_iff.2 ?_, fun h3 => ?_⟩, (hA z (by linarith)).symm⟩
    · exact (hn z).trans_lt (mul_lt_of_lt_one_right (by norm_num) h2)
    · linarith [hn z, mem_closedBall_zero_iff.1 h3]
  have hnr : ∀ r : ℝ, 0 < r → ‖((-r : ℝ) : ℂ)‖ = r := fun r hr => by
    rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg hr.le]
  have hUT : ∀ s r : ℝ, |s - t₀| < η → 0 < r → r < η →
      T' (e j) (s, ((-r : ℝ) : ℂ)) ∈ pagePoint T j t₀ σ '' outerPart := fun s r hs hr hrη => by
    have h1 : T j (s, ((-r : ℝ) : ℂ)) = roundMap T j t₀ σ ⟨(s - t₀) / σ, r / σ - 40⟩ π := by
      rw [roundMap, Complex.exp_pi_mul_I, mul_neg_one, ← Complex.ofReal_neg, add_sub_cancel,
        mul_div_cancel₀ _ hσ.ne', mul_div_cancel₀ _ hσ.ne', add_sub_cancel]
    have h2 : r / σ < 1 := (div_lt_one hσ).2 (hrη.trans_le hησ)
    have h3 : (⟨(s - t₀) / σ, r / σ - 40⟩ : ℂ) ∈ outerPart := by
      refine Or.inr ⟨?_, ?_, ?_⟩
      · show |(s - t₀) / σ| < 1
        rw [abs_div, abs_of_pos hσ, div_lt_one hσ]
        exact hs.trans_le hησ
      · show -40 < r / σ - 40
        exact lt_sub_iff_add_lt.2 (lt_of_le_of_lt (by norm_num) (div_pos hr hσ))
      · show r / σ - 40 < -30
        exact sub_lt_iff_lt_add.2 (h2.trans_le (by norm_num))
    rw [hr₁' j s _ (by rw [hnr r hr]; exact hrη.le.trans hηr), h1, ← pagePoint_of_le
        (le_trans (by norm_num) (hU20 _ h3).le)]
    exact mem_image_of_mem _ h3
  have hVT : ∀ s r : ℝ, |s - π| < η → 0 < r → r < η →
      T' a (s, ((-r : ℝ) : ℂ)) ∈ pagePoint T j t₀ σ '' innerPart := fun s r hs hr hrη => by
    rw [h.image_pagePoint hT hσ hσ1 hV]
    refine ⟨⟨_, pairPoint_mem_innerPart (mul_pos hκ hr)
        ((mul_le_mul_of_nonneg_left hrη.le hκ.le).trans hηκ) (u := π - s) ?_, s, ?_⟩,
      h.isTurnedBook.tube_mem_openPage a s hr⟩
    · rw [abs_sub_comm]
      exact hs.le.trans hη5
    · rw [hκ' s _ (by rw [hnr r hr]; linarith)]
      congr 2
      rw [Complex.ofReal_sub, sub_mul, sub_eq_add_neg, Complex.exp_add, Complex.exp_pi_mul_I]
      push_cast
      ring_nf
  obtain ⟨f, δ, ε, hε, hε1, hf, hfO, hf1, hf2⟩ :=
    (h.isTwistAnnulus hT hσ hσ1 hP).exists_crossingStrip h.isTurnedBook.preservesOrientation
      h.isTurnedBook.isOpenBook.1 h.isTurnedBook.angle_tube
      (isOpen_roundImage T j t₀ hσ isOpen_outerPart fun ζ hζ => (hU ζ hζ).2.1)
      (h.image_pagePoint hT hσ hσ1 hU)
      (isPreconnected_outerPart.image _ (continuousOn_pagePoint.mono fun ζ hζ => (hU ζ hζ).2.2))
      (isOpen_roundImage T j t₀ hσ isOpen_innerPart fun ζ hζ => (hV ζ hζ).2.1)
      (h.image_pagePoint hT hσ hσ1 hV)
      (isPreconnected_innerPart.image _ (continuousOn_pagePoint.mono fun ζ hζ => (hV ζ hζ).2.2))
      hUV hUR hVR hη (by linarith) hAU hAV hUT hVT
  -- the points of the strip
  have hin : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∃ ζ θ, -40 < ζ.im ∧ (‖ζ‖ ≤ 4 → ζ.im < 0) ∧
      IsStripPoint ζ θ ∧ f p = roundMap T j t₀ σ ζ θ := fun p hp => by
    obtain ⟨ζ, hζ, he⟩ : f p ∈ pagePoint T j t₀ σ ''
        (outerPart ∪ innerPart ∪ (closedBall 0 20 \ ball 0 10)) := by
      rw [image_union, image_union]
      exact union_subset_union_right _ hR (hfO p hp)
    obtain ⟨-, h1, h2, h3, h4⟩ := mem_strip hζ
    exact ⟨ζ, _, h1, h3, h4, he.symm.trans (pagePoint_eq h2)⟩
  have hall : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∃ ζ θ, IsStripPoint ζ θ ∧
      f p = roundMap T j t₀ σ ζ θ := by
    rintro ⟨s, u⟩ ⟨hs, hu⟩
    rcases hs.1.eq_or_lt with rfl | h0
    · obtain ⟨i, t, c, k, -, hk, -, h1⟩ := hf.exists_end_zero ()
      rw [h1 0 ⟨le_rfl, hf.pos.le⟩ u hu, mul_zero, neg_zero, Complex.ofReal_zero, T'.core]
      refine h.exists_end hσ hσ1 ?_
      filter_upwards [Ioo_mem_nhdsGT (mul_pos hk hf.pos)] with r hr
      have h2 : r / k < δ := (div_lt_iff₀' hk).2 hr.2
      have h3 := h1 (r / k) ⟨(div_pos hr.1 hk).le, h2.le⟩ u hu
      rw [mul_div_cancel₀ _ hk.ne'] at h3
      rw [← h3]
      exact hin _ ⟨⟨div_pos hr.1 hk, h2.trans_le (hf.le_quarter.trans (by norm_num))⟩, hu⟩
    rcases hs.2.eq_or_lt with rfl | h1
    · obtain ⟨i, t, c, k, -, hk, -, h1⟩ := hf.exists_end_one ()
      rw [h1 1 ⟨sub_le_self _ hf.pos.le, le_rfl⟩ u hu, sub_self, mul_zero, neg_zero,
        Complex.ofReal_zero, T'.core]
      refine h.exists_end hσ hσ1 ?_
      filter_upwards [Ioo_mem_nhdsGT (mul_pos hk hf.pos)] with r hr
      have h2 : r / k < δ := (div_lt_iff₀' hk).2 hr.2
      have h3 := h1 (1 - r / k) ⟨sub_le_sub (by norm_num) h2.le, sub_le_self _ (div_pos hr.1 hk).le⟩
          u hu
      rw [sub_sub_cancel, mul_div_cancel₀ _ hk.ne'] at h3
      rw [← h3]
      exact hin _ ⟨⟨sub_pos.2 (h2.trans_le (hf.le_quarter.trans (by norm_num))), sub_lt_self _
          (div_pos hr.1 hk)⟩, hu⟩
    · obtain ⟨ζ, θ, -, -, h2⟩ := hin _ ⟨⟨h0, h1⟩, hu⟩
      exact ⟨ζ, θ, h2⟩
  refine ⟨ε, δ, f, hε, hε1, hf, fun p hp => ?_, hf1, fun p hp ζ h1 h2 he => ?_⟩
  · obtain ⟨ζ, θ, ⟨h1, h2, h3, h4⟩, h5⟩ := hall p hp
    exact ⟨ζ, θ, h1, h2, h3, h5, h4⟩
  · have h3 : ‖Complex.I / 10 * ζ‖ = ‖ζ‖ / 10 := by
      rw [norm_mul, norm_div, Complex.norm_I]
      norm_num
      ring
    refine hf2 p hp (Complex.I / 10 * ζ) (((one_le_div₀ (by norm_num)).2 h1).trans_eq h3.symm)
        (by linarith) (he.trans ?_)
    congr 1
    linear_combination ζ * Complex.I_sq

end FurtherProofs.ContactClass
