/-
Where the functional is Morse, the square of the speed of nearby trajectories is convex.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Continuation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Gap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.GradientBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Orthogonal

/-!
# The speed near a stationary pair

The velocity of a trajectory is minus the gradient, so the second derivative of its square is given
by the first and the second derivative of the gradient.  Near a pair where the functional is Morse
the first one is bounded below and the velocity is small, so the square of the speed is convex.

## Main results

* `FurtherProofs.MonopoleKnot.iteratedDeriv_two_fieldInner`: the second derivative.
* `FurtherProofs.MonopoleKnot.IsMorseAt.exists_convex_speed`: the convexity.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory MonopoleFloer Filter
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- **The second derivative of the square of the speed** of a trajectory. -/
theorem iteratedDeriv_two_fieldInner {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {t : ℝ}
    (h : ∀ᶠ s in 𝓝 t, timeDeriv 1 z s = -gradient he u q (z s)) :
    iteratedDeriv 2 (fun s => fieldInner e (timeDeriv 1 z s) (timeDeriv 1 z s)) t =
      4 * fieldInner e (fieldDerivative (gradient he u q) ![timeDeriv 1 z t] (z t))
        (fieldDerivative (gradient he u q) ![timeDeriv 1 z t] (z t)) -
      2 * fieldInner e (fieldDerivative (gradient he u q) ![timeDeriv 1 z t, timeDeriv 1 z t] (z t))
        (timeDeriv 1 z t) := by
  have hG := isSmoothMap_gradient (contMDiff_direction he u hu hu0) hq.smooth
  obtain ⟨L, hL⟩ := exists_isGradientOf_gradient hu hu0 hq
  set G := gradient he u q
  set v := timeDeriv 1 z
  have hv : IsSmoothFamily v := MonopoleFloer.isSmoothFamily_timeDeriv hz 1
  set w := timeDeriv 1 v
  have hw : IsSmoothFamily w := MonopoleFloer.isSmoothFamily_timeDeriv hv 1
  have hvt : IsSmoothField (v t) := isSmoothField_slice hv t
  have hcomm : ∀ a b : MonopoleFloer.Field Y, fieldInner e a b = fieldInner e b a := fun a b => by
    simp only [fieldInner, real_inner_comm, mul_comm]
  have hneg : ∀ a b : MonopoleFloer.Field Y, fieldInner e (-a) b = -fieldInner e a b := by
    intro a b
    rw [fieldInner, fieldInner, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, inner_neg_left, neg_mul,
      Finset.sum_neg_distrib]
    ring
  have h1 : ∀ᶠ s in 𝓝 t, w s = -fieldDerivative G ![v s] (z s) :=
    h.eventually_nhds.mono fun s hs => by
      have h2 := fun y => hasDerivAt_timeDeriv hv s y
      have h3 := fun y => hG.hasDerivAt_comp hz s y
      exact Prod.ext
        (funext fun y => (h2 y).1.unique ((h3 y).1.neg.congr_of_eventuallyEq
          (hs.mono fun r hr => congrFun (congrArg Prod.fst hr) y)))
        (funext fun y => (h2 y).2.unique ((h3 y).2.neg.congr_of_eventuallyEq
          (hs.mono fun r hr => congrFun (congrArg Prod.snd hr) y)))
  set D := fieldDerivative G ![v t] (z t)
  set E := fieldDerivative G ![v t, v t] (z t)
  set P : ℝ → MonopoleFloer.Field Y := fun s => fieldDerivative G ![v t] (z s)
  have hc : ∀ i : Fin 1, IsSmoothField ((![v t] : Fin 1 → MonopoleFloer.Field Y) i) := fun i => by
    fin_cases i
    exact hvt
  have hQ : IsSmoothMap fun y => fieldDerivative G ![v t] y := fun n Z hZ =>
    isSmoothFamily_fieldDerivative hG (fun i => isSmoothFamily_const (hc i)) hZ
  have hPs : IsSmoothFamily P :=
    isSmoothFamily_fieldDerivative hG (fun i => isSmoothFamily_const (hc i)) hz
  have hPt : timeDeriv 1 P t = E := (timeDeriv_one P t).trans (Prod.ext
    (funext fun y => (hQ.hasDerivAt_comp hz t y).1.deriv)
    (funext fun y => (hQ.hasDerivAt_comp hz t y).2.deriv))
  have hwt : w t = -D := h1.self_of_nhds
  have h2 : fieldInner e (timeDeriv 1 w t) (v t) = fieldInner e D D - fieldInner e E (v t) := by
    have h3 := (hasDerivAt_fieldInner_path he hPs hv t).neg
    have h4 : HasDerivAt (fun s => fieldInner e (w s) (v t)) _ t :=
      hasDerivAt_fieldInner_left he hw hvt t
    refine h4.unique ((h3.congr_of_eventuallyEq (h1.mono fun s hs => ?_)).congr_deriv ?_)
    · rw [hs, hneg, hL.fieldInner_fieldDerivative he hG (isSmoothField_slice hz s)
        (isSmoothField_slice hv s) hvt]
      rfl
    · rw [hPt, show timeDeriv 1 v t = -D from hwt, hcomm _ (-D), hneg]
      ring
  have h3 : ∀ s, HasDerivAt (fun s => fieldInner e (v s) (v s)) (2 * fieldInner e (w s) (v s)) s :=
    fun s => (hasDerivAt_fieldInner_path he hv hv s).congr_deriv (by rw [hcomm (v s), two_mul])
  have h4 := (hasDerivAt_fieldInner_path he hw hv t).const_mul 2
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun s => (h3 s).deriv, h4.deriv, h2,
    show timeDeriv 1 v t = -D from hwt, hwt, hneg, hcomm D (-D), hneg]
  ring

omit [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] hq in
/-- The second derivative of the perturbed gradient. -/
theorem fieldDerivative_gradient_two (hq : IsSmoothMap q) {x h : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (hh : IsSmoothField h) : fieldDerivative (gradient he u q) ![h, h] x =
      (2 : ℝ) • quadraticPart he u h + fieldDerivative q ![h, h] x := by
  have hn := contMDiff_direction he u hu hu0
  have hc : ∀ i : Fin 1, IsSmoothField ((![h] : Fin 1 → MonopoleFloer.Field Y) i) := fun i => by
    fin_cases i
    exact hh
  have hQ : ∀ {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}, IsSmoothMap q →
      IsSmoothMap fun y => fieldDerivative q ![h] y := fun hq n Z hZ =>
    isSmoothFamily_fieldDerivative hq (fun i => isSmoothFamily_const (hc i)) hZ
  have h1 := (hQ (isSmoothMap_gradient hn isSmoothMap_zero (he := he))).hasDerivAt_line hx hh
  have h2 := (hQ hq).hasDerivAt_line hx hh
  have h3 := fun s : ℝ => fieldDerivative_gradient_eq_add hn hq (isSmoothField_add_smul hx hh s) hh
  rw [← fieldDerivative_gradient_zero_two hx hh]
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
  · refine HasDerivAt.deriv (((h1 y).1.add (h2 y).1).congr_of_eventuallyEq (Eventually.of_forall
      fun s => congrFun (congrArg Prod.fst (h3 s)) y))
  · refine HasDerivAt.deriv (((h1 y).2.add (h2 y).2).congr_of_eventuallyEq (Eventually.of_forall
      fun s => congrFun (congrArg Prod.snd (h3 s)) y))

/-- Near a pair the cubic form of the second derivative of the gradient is small on small
variations. -/
theorem exists_abs_fieldInner_two_le [ConnectedSpace Y] {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) : ∃ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, IsSmoothField y →
      fieldNorm e 2 (y - x) ≤ ε → ∀ h, IsSmoothField h →
        |fieldInner e (fieldDerivative (gradient he u q) ![h, h] y) h| ≤
          C * fieldNorm e 2 h * fieldInner e h h := by
  obtain ⟨ε, hε, C, h1⟩ := exists_le_of_extendsContinuously he hq.smooth
    (hq.derivative_sobolev 2 le_rfl 0 (Nat.zero_le 2) 1) hx
  obtain ⟨K, hK, h2⟩ := exists_norm_le_fieldNorm he
  refine ⟨ε, hε, 4 * (2 * K + |C|), by positivity, fun y hy hyε h hh => ?_⟩
  have hD : IsSmoothField (fieldDerivative q ![h, h] y) :=
    isSmoothField_of_family (P := ℝ) (isSmoothFamily_fieldDerivative hq.smooth
      (h := fun i _ => ![h, h] i) (fun i => isSmoothFamily_const (by fin_cases i <;> exact hh))
        (isSmoothFamily_const hy))
  have hQ := isSmoothField_quadraticPart he u hu hu0 hh
  set a := fieldNorm e 0 h
  set b := fieldNorm e 2 h
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have h3 : fieldNorm e 0 (fieldDerivative q ![h, h] y) ≤ |C| * (a * b) := by
    have h4 := h1 y hy hyε ![h, h] fun i => by fin_cases i <;> exact hh
    rw [Fin.prod_univ_two] at h4
    replace h4 : _ ≤ C * (pathNormNat e 0 (fun _ => h) * pathNormNat e 2 fun _ => h) := h4
    rw [pathNormNat_const, pathNormNat_const] at h4
    exact h4.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg ha hb))
  have h4 : √(∫ y, ‖h.2 y‖ ^ 4 ∂frameVolume e) ≤ K * b * a := by
    have h5 : ∫ y, ‖h.2 y‖ ^ 4 ∂frameVolume e ≤
        (K * b) ^ 2 * ∫ y, ‖h.2 y‖ ^ 2 ∂frameVolume e := by
      rw [← integral_const_mul]
      refine integral_mono (integrable_frameVolume he (hh.2.continuous.norm.pow 4))
        ((integrable_frameVolume he (hh.2.continuous.norm.pow 2)).const_mul _) fun y => ?_
      have h6 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h2 h hh y).2 2)
        (sq_nonneg ‖h.2 y‖)
      exact (by ring : ‖h.2 y‖ ^ 4 = ‖h.2 y‖ ^ 2 * ‖h.2 y‖ ^ 2).trans_le h6
    refine (Real.sqrt_le_sqrt h5).trans ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hK hb)]
    exact mul_le_mul_of_nonneg_left (sqrt_integral_spinor_le he hh) (mul_nonneg hK hb)
  have h5 := abs_fieldInner_quadraticPart_le he u hu0 hh
  have h6 := abs_fieldInner_le he hD hh
  have h7 := fieldNorm_zero_sq_le_fieldInner he hh
  rw [fieldDerivative_gradient_two hu hu0 hq.smooth hy hh, two_smul, fieldInner_add_left he
    ⟨hQ.1.add hQ.1, hQ.2.add hQ.2⟩ hD hh, fieldInner_add_left he hQ hQ hh]
  have h8 : |fieldInner e (quadraticPart he u h) h| ≤ K * b * a ^ 2 :=
    (h5.trans (mul_le_mul_of_nonneg_left h4 ha)).trans_eq (by ring)
  have h9 : |fieldInner e (fieldDerivative q ![h, h] y) h| ≤ |C| * b * a ^ 2 :=
    (h6.trans (mul_le_mul_of_nonneg_right h3 ha)).trans_eq (by ring)
  have h10 : (2 * K + |C|) * b * a ^ 2 ≤ (2 * K + |C|) * b * (4 * fieldInner e h h) :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) h9).trans ?_)
  linarith

/-- **Near a pair where the functional is Morse** the square of the speed of a trajectory is
convex. -/
theorem IsMorseAt.exists_convex_speed [PreconnectedSpace Y] {x : MonopoleFloer.Field Y}
    (hx : IsMorseAt he u q x) :
    ∃ ε > 0, ∃ δ > 0, ∀ (z : ℝ → MonopoleFloer.Field Y) (t : ℝ), IsSmoothFamily z →
      (∀ᶠ s in 𝓝 t, timeDeriv 1 z s = -gradient he u q (z s)) → fieldNorm e 3 (z t - x) ≤ ε →
        δ ^ 2 * fieldInner e (timeDeriv 1 z t) (timeDeriv 1 z t) ≤
          iteratedDeriv 2 (fun s => fieldInner e (timeDeriv 1 z s) (timeDeriv 1 z s)) t := by
  have hn := contMDiff_direction he u hu hu0
  cases isEmpty_or_nonempty Y
  · exact ⟨1, one_pos, 1, one_pos, fun z t _ _ _ => by
      simp [fieldInner, Measure.eq_zero_of_isEmpty (frameVolume e)]⟩
  have : ConnectedSpace Y := ⟨‹_›⟩
  obtain ⟨ε₁, hε₁, c, hc, h1⟩ := hx.exists_gap_near hu hu0 hq
  obtain ⟨ε₂, hε₂, A, hA, h2⟩ := exists_abs_fieldInner_two_le hu hu0 hq hx.smooth
  obtain ⟨ε₃, hε₃, B, hB, h3⟩ := exists_fieldNorm_gradient_near hu hu0 hq le_rfl hx.smooth
  refine ⟨min (min ε₁ ε₂) (min ε₃ (c / (A * B + 1))), by positivity, √c, by positivity,
    fun z t hz hflow hzt => ?_⟩
  have hzs := isSmoothField_slice hz t
  have h4 := (fieldNorm_mono (e := e) (show 2 ≤ 3 by simp) (z t - x)).trans hzt
  have hv : IsSmoothField (timeDeriv 1 z t) :=
    isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hz 1) t
  have hg := isSmoothField_apply (isSmoothMap_gradient hn hq.smooth) hzs
  have hvt : timeDeriv 1 z t = (-1 : ℝ) • gradient he u q (z t) :=
    hflow.self_of_nhds.trans (neg_one_smul ℝ _).symm
  have h5 : orbitAdjoint he u (z t) (timeDeriv 1 z t) = 0 := by
    have h6 : orbitAdjoint he u (z t) ((-1 : ℝ) • gradient he u q (z t)) =
        (-1 : ℝ) • orbitAdjoint he u (z t) (gradient he u q (z t)) :=
      congrArg Prod.fst (pairHessian_smul hn hq.smooth hzs (w := ((0 : Y → ℝ), _))
        ⟨contMDiff_const, hg⟩ (-1))
    rw [hvt, h6, orbitAdjoint_gradient hu hu0 hq hzs, smul_zero]
  have h6 : fieldNorm e 2 (timeDeriv 1 z t) ≤ B * fieldNorm e 3 (z t - x) := by
    have h7 := h3 _ hzs (h4.trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [hx.gradient_eq_zero, sub_zero] at h7
    rwa [hvt, fieldNorm_smul he 2 hg, abs_neg, abs_one, one_mul]
  have h7 := h1 _ hzs (h4.trans ((min_le_left _ _).trans (min_le_left _ _))) _ hv h5
  have h8 := h2 _ hzs (h4.trans ((min_le_left _ _).trans (min_le_right _ _))) _ hv
  rw [iteratedDeriv_two_fieldInner hu hu0 hq hz hflow, Real.sq_sqrt hc.le]
  set N := fieldInner e (timeDeriv 1 z t) (timeDeriv 1 z t)
  have hN0 : 0 ≤ N := by
    linarith [fieldNorm_zero_sq_le_fieldInner he hv, sq_nonneg (fieldNorm e 0 (timeDeriv 1 z t))]
  have h9 : A * fieldNorm e 2 (timeDeriv 1 z t) ≤ c := by
    have h10 := (le_div_iff₀ (by positivity)).1
      (hzt.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h11 := mul_le_mul_of_nonneg_left h6 hA
    nlinarith [show 0 ≤ fieldNorm e 3 (z t - x) from Real.sqrt_nonneg _]
  have h10 := (abs_le.1 (h8.trans (mul_le_mul_of_nonneg_right h9 hN0))).2
  linarith [mul_nonneg hc.le hN0]

end FurtherProofs.MonopoleKnot
