import Canon.Lemmas.Clasper.TubeShrink
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.MappedFilling
import Canon.Published3.Knot.RolfsenTwist.Witnesses.Wedge

/-!
# Turns of a tube and Rolfsen twists

A turn of a tube is a bijection of a 3-manifold that fixes the last component of a link, turns the
tube of this component by a multiple of the meridian angle and is a diffeomorphism off the
component. A Rolfsen twist does the same in a chart and fixes all points off the chart. So when the
component is the unit circle of a chart, with its standard tube, the turns of the tube are the
diffeomorphisms off the component that agree on the tube with one Rolfsen twist.

## Main results

* `Published3.Links.TubeTurn.exists_isRolfsenTwist_forall_tubeTurn_iff`: the turns of order `q` are
  the Rolfsen twist of order `q` on the tube.
* `Published3.Links.TubeTurn.exists_meridianAngle_eq_arg`: the standard tube of the unit circle.
-/

open scoped Manifold ContDiff Topology

open Complex Knot SeibergWitten.TorsionSide Topology

noncomputable section

namespace Published3.Links.TubeTurn

/-- The meridian angle, made zero in a ball around the unit disc, is continuous. -/
theorem continuous_damped (n : ℤ) : Continuous fun q : ℝ × ℝ =>
    n * (Real.smoothTransition (q.1 ^ 2 + q.2 ^ 2 - 4) *
      arg ⟨q.1 ^ 2 + q.2 ^ 2 - 1, 2 * q.2⟩) := by
  refine continuous_iff_continuousAt.2 fun q => continuousAt_const.mul ?_
  have hc : Continuous fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2 := by fun_prop
  rcases lt_or_ge (q.1 ^ 2 + q.2 ^ 2) 4 with h | h
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h] with x hx
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · have hw : Continuous fun q : ℝ × ℝ => (⟨q.1 ^ 2 + q.2 ^ 2 - 1, 2 * q.2⟩ : ℂ) := by
      have h3 : (fun q : ℝ × ℝ => (⟨q.1 ^ 2 + q.2 ^ 2 - 1, 2 * q.2⟩ : ℂ)) = fun q =>
          ((q.1 ^ 2 + q.2 ^ 2 - 1 : ℝ) : ℂ) + ((2 * q.2 : ℝ) : ℂ) * I :=
        funext fun p => mk_eq_add_mul_I _ _
      rw [h3]
      fun_prop
    refine (Real.smoothTransition.continuous.comp (hc.sub continuous_const)).continuousAt.mul
      (ContinuousAt.comp (f := fun q : ℝ × ℝ => (⟨q.1 ^ 2 + q.2 ^ 2 - 1, 2 * q.2⟩ : ℂ))
        (continuousAt_arg (mem_slitPlane_iff.2 (Or.inl ?_))) hw.continuousAt)
    change 0 < q.1 ^ 2 + q.2 ^ 2 - 1
    linarith

/-- The damped angle tends to zero at infinity. -/
theorem tendsto_damped (n : ℤ) : Filter.Tendsto (fun q : ℝ × ℝ =>
    n * (Real.smoothTransition (q.1 ^ 2 + q.2 ^ 2 - 4) *
      arg ⟨q.1 ^ 2 + q.2 ^ 2 - 1, 2 * q.2⟩)) (Filter.cocompact (ℝ × ℝ)) (𝓝 0) := by
  have h := TwistAngle.tendsto_arg.const_mul (n : ℝ)
  rw [mul_zero] at h
  refine squeeze_zero_norm (fun q => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 h)
  rw [mul_left_comm, norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)

/-- In every chart there is a Rolfsen twist of order `n` that turns the points of the ball of radius
`2` by `-n` times the meridian angle. -/
theorem exists_isRolfsenTwist_meridianAngle {M : Type*} [TopologicalSpace M] [T2Space M]
    {φ : ℂ × ℝ → M} (hφ : IsOpenEmbedding φ) (n : ℤ) :
    ∃ R : M ≃ M, IsRolfsenTwist φ n R ∧ ∀ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 4 →
      R (φ p) = φ (exp ((-(n * meridianAngle p) : ℝ) * I) * p.1, p.2) := by
  let b : ℝ × ℝ → ℝ := fun q =>
    n * (Real.smoothTransition (q.1 ^ 2 + q.2 ^ 2 - 4) * arg ⟨q.1 ^ 2 + q.2 ^ 2 - 1, 2 * q.2⟩)
  have hb : ContinuousOn b {q | 0 ≤ q.1 ∧ q ≠ (1, 0)} :=
    (continuous_damped n).continuousOn
  let L : Equiv.Perm (ℂ × ℝ) :=
    RolfsenTwist.turn fun r t => b (r, t) - n * arg ⟨r ^ 2 + t ^ 2 - 1, 2 * t⟩
  have hK : IsCompact (Metric.closedBall (0 : ℂ) 3 ×ˢ Set.Icc (-3 : ℝ) 3) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hid : ∀ p ∉ Metric.closedBall (0 : ℂ) 3 ×ˢ Set.Icc (-3 : ℝ) 3, L p = p := by
    intro p hp
    have h : 5 ≤ ‖p.1‖ ^ 2 + p.2 ^ 2 := by
      by_contra! h
      exact hp ⟨by simpa using (by nlinarith [sq_nonneg p.2] : ‖p.1‖ ≤ 3),
        by nlinarith [sq_nonneg ‖p.1‖], by nlinarith [sq_nonneg ‖p.1‖]⟩
    change (exp ((b (‖p.1‖, p.2) - n * meridianAngle p : ℝ) * I) * p.1, p.2) = p
    have hb : b (‖p.1‖, p.2) = n * meridianAngle p := by
      change n * (Real.smoothTransition _ * _) = _
      rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
      rfl
    rw [hb, sub_self, ofReal_zero, zero_mul, exp_zero, one_mul]
  have hin : ∀ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 4 →
      L p = (exp ((-(n * meridianAngle p) : ℝ) * I) * p.1, p.2) := fun p hp => by
    change (exp ((b (‖p.1‖, p.2) - n * meridianAngle p : ℝ) * I) * p.1, p.2) = _
    have hb : b (‖p.1‖, p.2) = 0 := by
      change n * (Real.smoothTransition _ * _) = _
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, mul_zero]
    rw [hb, zero_sub]
  refine ⟨RolfsenTwist.extend hφ L, ⟨hφ, fun y hy => ?_,
    RolfsenTwist.continuousOn_extend hφ hK (RolfsenTwist.continuousOn_turn hb n) hid, ?_, b, 0, hb,
    tendsto_damped n, fun p _ => RolfsenTwist.extend_apply hφ L p⟩, fun p hp => ?_⟩
  · by_cases h : y ∈ Set.range φ
    · obtain ⟨p, rfl⟩ := h
      have hp : p ∈ modelCircle := by_contra fun hp => hy ⟨p, hp, rfl⟩
      have h0 : meridianAngle p = 0 :=
        (congrArg arg (Complex.ext (by simp [hp.1, hp.2]) (by simp [hp.2]))).trans arg_zero
      rw [RolfsenTwist.extend_apply, hin p (by rw [hp.1, hp.2]; norm_num), h0]
      simp
    · exact RolfsenTwist.extend_of_notMem hφ _ h
  · rw [RolfsenTwist.extend_symm]
    refine RolfsenTwist.continuousOn_extend hφ hK
      ((RolfsenTwist.continuousOn_turn hb.neg (-n)).congr fun p _ => ?_) fun p hp =>
        (Equiv.symm_apply_eq _).2 (hid p hp).symm
    change (exp (-((b (‖p.1‖, p.2) - n * meridianAngle p : ℝ) : ℂ) * I) * p.1, p.2) =
      (exp ((-b (‖p.1‖, p.2) - (-n : ℤ) * meridianAngle p : ℝ) * I) * p.1, p.2)
    push_cast
    ring_nf
  · rw [RolfsenTwist.extend_apply, hin p hp]

/-- There are coordinates of the solid torus around the unit circle in which the meridian angle is
the argument. -/
theorem exists_meridianAngle_eq_arg : ∃ z : ℂ → ℂ, ContDiff ℝ ∞ z ∧ Function.Injective z ∧
    z 0 = 1 ∧ (∀ w, 0 < (z w).re ∧ (z w).re ^ 2 + (z w).im ^ 2 ≤ 4) ∧
      ∀ w ≠ 0, meridianAngle ((z w).re, (z w).im) = arg w := by
  let v : ℂ → ℂ := fun w => (3⁻¹ : ℝ) • Clasper.discShrink w
  have hv : ∀ w, ‖v w‖ < 1 / 3 := fun w => by
    have h := Clasper.norm_discShrink_lt_one w
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hs : ContDiff ℝ ∞ v := Clasper.contDiff_discShrink.const_smul _
  have h1 : ∀ w, 1 - v w ≠ 0 := fun w h => by
    have h2 := hv w
    rw [← sub_eq_zero.1 h, norm_one] at h2
    norm_num at h2
  have hN : ∀ w, 0 < normSq (1 - v w) := fun w => normSq_pos.2 (h1 w)
  have hre : ∀ w, ((1 + v w) * (1 - v w)⁻¹).re = (1 - normSq (v w)) / normSq (1 - v w) :=
    fun w => by
      simp only [mul_re, inv_re, inv_im, add_re, sub_re, one_re, add_im, sub_im, one_im,
        normSq_apply (v w)]
      ring
  have him : ∀ w, ((1 + v w) * (1 - v w)⁻¹).im = 2 * (v w).im / normSq (1 - v w) := fun w => by
    simp only [mul_im, inv_re, inv_im, add_re, sub_re, one_re, add_im, sub_im, one_im]
    ring
  have hpos : ∀ w, 0 < ((1 + v w) * (1 - v w)⁻¹).re := fun w => by
    rw [hre, normSq_eq_norm_sq (v w)]
    exact div_pos (by nlinarith [hv w, norm_nonneg (v w)]) (hN w)
  refine ⟨fun w => (1 + v w) * (1 - v w)⁻¹, (contDiff_const.add hs).mul
    ((contDiff_const.sub hs).inv h1), fun w w' h => ?_, ?_, fun w => ⟨hpos w, ?_⟩, fun w hw => ?_⟩
  · dsimp only at h
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (h1 w) (h1 w')] at h
    exact Clasper.discShrink_injective (smul_right_injective ℂ (by norm_num : (3⁻¹ : ℝ) ≠ 0)
      (show v w = v w' by linear_combination h / 2))
  · simp [v, Clasper.discShrink_zero]
  · dsimp only
    have h2 := (norm_add_le 1 (v w)).trans (add_le_add norm_one.le (hv w).le)
    have h3 := norm_sub_norm_le 1 (v w)
    rw [norm_one] at h3
    have h4 : ‖(1 + v w) * (1 - v w)⁻¹‖ ≤ 2 := by
      rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_iff₀ (norm_pos_iff.2 (h1 w))]
      linarith [hv w]
    nlinarith [sq_norm_sub_sq_re ((1 + v w) * (1 - v w)⁻¹), norm_nonneg ((1 + v w) * (1 - v w)⁻¹)]
  · have h2 : normSq (1 - v w) = (1 - (v w).re) ^ 2 + (v w).im ^ 2 := by
      rw [normSq_apply, sub_re, sub_im, one_re, one_im]
      ring
    have h3 := (hN w).ne'
    have h4 : (⟨‖(((1 + v w) * (1 - v w)⁻¹).re : ℂ)‖ ^ 2 + ((1 + v w) * (1 - v w)⁻¹).im ^ 2 - 1,
        2 * ((1 + v w) * (1 - v w)⁻¹).im⟩ : ℂ) = (4 / normSq (1 - v w) : ℝ) * v w := by
      rw [norm_real, Real.norm_of_nonneg (hpos w).le, hre, him]
      apply Complex.ext
      · rw [re_ofReal_mul]
        dsimp only
        field_simp
        rw [h2, normSq_apply]
        ring
      · rw [im_ofReal_mul]
        dsimp only
        ring
    refine (congrArg arg h4).trans ?_
    rw [arg_real_mul _ (div_pos four_pos (hN w))]
    simp only [v, Clasper.discShrink, OpenPartialHomeomorph.univUnitBall_apply, real_smul]
    rw [arg_real_mul _ (by norm_num), arg_real_mul _ (by positivity)]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {n : ℕ} {L : Link (𝓡 3) M (n + 1)}

/-- **Turns of a tube are Rolfsen twists near the last component**, when this component is the unit
circle of a chart `φ` and its tube consists of the circles of the points `(r w, s w)`, on which the
meridian angle is the argument of `w`. One Rolfsen twist of order `q` agrees on the tube with all
turns of order `q`, and they are the orientation-preserving diffeomorphisms off the component that
agree with it there. -/
theorem exists_isRolfsenTwist_forall_tubeTurn_iff (T : Tube L) (o : Manifold.Orientation (𝓡 3) M)
    (q : ℤ) {φ : ℂ × ℝ → M} (hφ : IsOpenEmbedding φ) {r s : ℂ → ℝ}
    (hT : ∀ t w, T (Fin.last n) (t, w) = φ (r w * exp (t * I), s w)) (h0 : r 0 = 1 ∧ s 0 = 0)
    (hr : ∀ w, 0 ≤ r w) (hle : ∀ w, r w ^ 2 + s w ^ 2 ≤ 4)
    (harg : ∀ w ≠ 0, meridianAngle (r w, s w) = arg w) :
    ∃ R : M ≃ M, IsRolfsenTwist φ q R ∧ ∀ F : M → M, TubeTurn T o q F ↔
      Function.Bijective F ∧ Set.EqOn F R (Set.range (T (Fin.last n))) ∧
        (∀ x ∉ Set.range (L (Fin.last n)), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x) ∧
          ∀ x ∉ Set.range (L (Fin.last n)), o.PreservesAt o F x := by
  obtain ⟨R, hR, hturn⟩ := exists_isRolfsenTwist_meridianAngle hφ q
  have hcore : ∀ t, R (L (Fin.last n) t) = L (Fin.last n) t := fun t => by
    rw [← T.core, hT, h0.1, h0.2]
    refine hR.2.1 _ ?_
    rintro ⟨p, hp, e⟩
    refine hp ?_
    rw [hφ.injective e]
    exact ⟨by simp [norm_exp_ofReal_mul_I], rfl⟩
  have htube : ∀ t w, w ≠ 0 →
      R (T (Fin.last n) (t, w)) = T (Fin.last n) (t - q * arg w, w) := fun t w hw => by
    have hn : ‖(r w * exp (t * I) : ℂ)‖ = r w := by
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (hr w)]
    have ha : meridianAngle (r w * exp (t * I), s w) = arg w := by
      rw [← harg w hw, meridianAngle, meridianAngle, hn, norm_real, Real.norm_of_nonneg (hr w)]
    rw [hT, hT, hturn _ (by rw [hn]; exact hle w), ha, mul_left_comm, ← exp_add]
    push_cast
    ring_nf
  refine ⟨R, hR, fun F => ⟨fun h => ⟨h.bijective, ?_, h.isLocalDiffeomorphAt, h.preservesAt⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, fun t => ?_, fun t w hw => ?_, h₃, h₄⟩⟩⟩
  · rintro _ ⟨⟨t, w⟩, rfl⟩
    rcases eq_or_ne w 0 with rfl | hw
    · rw [T.core, h.apply_core, hcore]
    · rw [h.apply_tube t w hw, htube t w hw]
  · exact (congrArg F (T.core _ t).symm).trans
      ((h₂ ⟨_, rfl⟩).trans ((congrArg R (T.core _ t)).trans (hcore t)))
  · exact (h₂ ⟨_, rfl⟩).trans (htube t w hw)

end Published3.Links.TubeTurn
