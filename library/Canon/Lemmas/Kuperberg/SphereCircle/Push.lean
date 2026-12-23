/-
A half space pushed onto the complement of two half balls.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Pushing a half space off two half balls

For two discs in the boundary plane with disjoint interiors the half space is taken onto itself
minus the two half balls over them by a map which moves points along vertical lines, is smooth
in the open half space, continuous up to the boundary and the identity far away.

## Main definitions

* `Kuperberg.SphereCircle.lift₁ u t`: for a parameter `u ≤ 1/8`, an increasing function of
  `t ≥ 0` with the value `max u 0` at `0` and the value `t` for `t ≥ 1`.
-/

open scoped ContDiff Topology
open Set Filter

namespace Kuperberg.SphereCircle

/-- The amount by which the squared height is raised over a point with parameter `u`. -/
noncomputable def raise (u t : ℝ) : ℝ :=
  if t = 0 then max u 0 else u * expNegInvGlue (u * (expNegInvGlue (1 - t) * Real.exp 1) / t)

/-- The raised squared height. -/
noncomputable def lift₁ (u t : ℝ) : ℝ := t + raise u t

/-- The glue function is at most one. -/
private theorem expNegInvGlue_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  unfold expNegInvGlue
  split_ifs with hx
  · exact zero_le_one
  · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 hx).le))

/-- The raise lies between `0` and `max u 0`. -/
theorem raise_mem {u t : ℝ} (ht : 0 ≤ t) : 0 ≤ raise u t ∧ raise u t ≤ max u 0 := by
  unfold raise
  split_ifs with h
  · exact ⟨le_max_right _ _, le_rfl⟩
  rcases le_or_gt u 0 with hu | hu
  · rw [expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hu (mul_nonneg (expNegInvGlue.nonneg _)
        (Real.exp_pos 1).le)) ht), mul_zero]
    exact ⟨le_rfl, le_max_right _ _⟩
  · refine ⟨mul_nonneg hu.le (expNegInvGlue.nonneg _), ?_⟩
    exact le_trans (mul_le_of_le_one_right hu.le (expNegInvGlue_le_one _)) (le_max_left _ _)

/-- Nothing is raised over a non-positive parameter. -/
theorem raise_of_nonpos {u t : ℝ} (hu : u ≤ 0) (ht : 0 ≤ t) : raise u t = 0 := by
  have h := raise_mem (u := u) ht
  rw [max_eq_right hu] at h
  linarith [h.1, h.2]

/-- Nothing is raised at a squared height of at least one. -/
theorem raise_of_one_le {u t : ℝ} (ht : 1 ≤ t) : raise u t = 0 := by
  rw [raise, if_neg (by linarith), expNegInvGlue.zero_of_nonpos (x := 1 - t) (by linarith)]
  simp

/-- The raised squared height at zero. -/
theorem lift₁_zero (u : ℝ) : lift₁ u 0 = max u 0 := by simp [lift₁, raise]

/-- The raise in the middle range, as an exponential. -/
theorem raise_eq {u t : ℝ} (hu : 0 < u) (ht : 0 ≤ t) (ht1 : t < 1) :
    raise u t = u * Real.exp (-(t * Real.exp ((1 - t)⁻¹ - 1) / u)) := by
  rcases ht.eq_or_lt with rfl | ht0
  · simp [raise, hu.le]
  have h1 : 0 < 1 - t := by linarith
  have hpos : 0 < u * (Real.exp (-(1 - t)⁻¹) * Real.exp 1) / t := by positivity
  rw [raise, if_neg ht0.ne']
  congr 1
  rw [show expNegInvGlue (1 - t) = Real.exp (-(1 - t)⁻¹) by simp [expNegInvGlue, h1.not_ge],
    expNegInvGlue, if_neg hpos.not_ge]
  congr 1
  rw [Real.exp_sub, Real.exp_neg]
  field_simp

/-- The raise is continuous in both variables where the squared height is not negative. -/
theorem continuousOn_raise :
    ContinuousOn (fun a : ℝ × ℝ => raise a.1 a.2) {a | 0 ≤ a.2} := by
  intro a ha
  rcases (show 0 ≤ a.2 from ha).eq_or_lt with h0 | h0
  · rcases le_or_gt a.1 0 with hu | hu
    · have hval : raise a.1 a.2 = 0 := raise_of_nonpos hu ha
      show Tendsto (fun b : ℝ × ℝ => raise b.1 b.2) (𝓝[{b | 0 ≤ b.2}] a) (𝓝 (raise a.1 a.2))
      rw [hval]
      refine squeeze_zero' (eventually_nhdsWithin_of_forall fun b hb => (raise_mem hb).1)
        (eventually_nhdsWithin_of_forall fun b hb => (raise_mem hb).2) ?_
      have hc : Continuous fun b : ℝ × ℝ => max b.1 0 := continuous_fst.max continuous_const
      simpa [max_eq_right hu] using (hc.tendsto a).mono_left nhdsWithin_le_nhds
    · have hev : ∀ᶠ b : ℝ × ℝ in 𝓝 a, 0 < b.1 ∧ b.2 < 1 :=
        (isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_snd continuous_const) |>.mem_nhds
            ⟨hu, show a.2 < 1 by rw [← h0]; exact one_pos⟩
      have hc : ContinuousAt
          (fun b : ℝ × ℝ => b.1 * Real.exp (-(b.2 * Real.exp ((1 - b.2)⁻¹ - 1) / b.1))) a := by
        have h2 : ContinuousAt (fun b : ℝ × ℝ => (1 - b.2)⁻¹) a :=
          (continuousAt_const.sub continuousAt_snd).inv₀
            (show (1 : ℝ) - a.2 ≠ 0 by rw [← h0]; norm_num)
        exact continuousAt_fst.mul (Real.continuous_exp.continuousAt.comp
          (((continuousAt_snd.mul (Real.continuous_exp.continuousAt.comp
            (h2.sub continuousAt_const))).div continuousAt_fst hu.ne').neg))
      refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (raise_eq hu ha (by linarith))
      filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with b hb hb'
      exact raise_eq hb.1 hb' hb.2
  · refine ContinuousAt.continuousWithinAt ?_
    have hg : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 0)).continuous
    have hc : ContinuousAt (fun b : ℝ × ℝ =>
        b.1 * expNegInvGlue (b.1 * (expNegInvGlue (1 - b.2) * Real.exp 1) / b.2)) a :=
      continuousAt_fst.mul (hg.continuousAt.comp ((continuousAt_fst.mul ((hg.continuousAt.comp
        (continuousAt_const.sub continuousAt_snd)).mul continuousAt_const)).div continuousAt_snd
          h0.ne'))
    refine hc.congr ?_
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h0] with b hb
    rw [raise, if_neg (ne_of_gt hb)]

/-- The raise is smooth where the squared height is positive. -/
theorem contDiffAt_raise {a : ℝ × ℝ} (h0 : 0 < a.2) :
    ContDiffAt ℝ ∞ (fun b : ℝ × ℝ => raise b.1 b.2) a := by
  have hc : ContDiffAt ℝ ∞ (fun b : ℝ × ℝ =>
      b.1 * expNegInvGlue (b.1 * (expNegInvGlue (1 - b.2) * Real.exp 1) / b.2)) a :=
    contDiffAt_fst.mul (expNegInvGlue.contDiff.contDiffAt.comp a
      ((contDiffAt_fst.mul ((expNegInvGlue.contDiff.contDiffAt.comp a
        (contDiffAt_const.sub contDiffAt_snd)).mul contDiffAt_const)).div contDiffAt_snd h0.ne'))
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h0] with b hb
  rw [raise, if_neg (ne_of_gt hb)]

/-- The raised squared height is differentiable at a positive squared height. -/
theorem differentiableAt_lift₁ (u : ℝ) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (lift₁ u) t :=
  differentiableAt_id.add (((contDiffAt_raise (a := (u, t)) ht).differentiableAt (by simp)).comp t
    ((differentiableAt_const u).prodMk differentiableAt_id))

/-- The raised squared height has a positive derivative at every positive squared height. -/
theorem deriv_lift₁_pos {u t : ℝ} (hu : u ≤ 1 / 8) (ht : 0 < t) : 0 < deriv (lift₁ u) t := by
  rcases lt_or_ge t 1 with ht1 | ht1
  · rcases le_or_gt u 0 with hu0 | hu0
    · have e : lift₁ u =ᶠ[𝓝 t] id := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        simp [lift₁, raise_of_nonpos hu0 (le_of_lt hs)]
      rw [e.deriv_eq]
      simp
    have e : lift₁ u =ᶠ[𝓝 t]
        fun s => s + u * Real.exp (-(s * Real.exp ((1 - s)⁻¹ - 1) / u)) := by
      filter_upwards [Ioo_mem_nhds ht ht1] with s hs
      rw [lift₁, raise_eq hu0 hs.1.le hs.2]
    have h1 : 1 - t ≠ 0 := by linarith
    set a := (1 - t)⁻¹ - 1 with ha
    have hd : HasDerivAt (fun s => s + u * Real.exp (-(s * Real.exp ((1 - s)⁻¹ - 1) / u)))
        (1 - Real.exp (-(t * Real.exp a / u)) * (Real.exp a * (1 + t * ((1 - t) ^ 2)⁻¹))) t := by
      have h2 : HasDerivAt (fun s : ℝ => (1 - s)⁻¹) ((1 - t) ^ 2)⁻¹ t :=
        (((hasDerivAt_id t).const_sub 1).inv h1).congr_deriv (by simp)
      have h3 := (((hasDerivAt_id t).mul ((h2.sub_const 1).exp)).div_const u).neg.exp
      refine ((hasDerivAt_id t).add (h3.const_mul u)).congr_deriv ?_
      simp only [id, ← ha, Pi.mul_apply, Pi.neg_apply]
      field_simp
      ring
    rw [e.deriv_eq, hd.deriv]
    have h0 : 0 < 1 - t := by linarith
    have hv : a = t / (1 - t) := by
      rw [ha]
      field_simp
      ring
    have hv0 : 0 < a := by rw [hv]; positivity
    have hS : a ≤ t * Real.exp a := by
      have : a * (1 - t) = t := by rw [hv]; field_simp
      nlinarith [Real.add_one_le_exp a]
    have hq : 1 + t * ((1 - t) ^ 2)⁻¹ = 1 + a + a ^ 2 := by
      rw [hv]
      field_simp
      ring
    have hb : 1 + a + a ^ 2 ≤ Real.exp (2 * a) := by
      nlinarith [Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * a by linarith), sq_nonneg a]
    have hS' : 8 * (t * Real.exp a) ≤ t * Real.exp a / u := by
      rw [le_div_iff₀ hu0]
      nlinarith [mul_pos ht (Real.exp_pos a)]
    rw [hq, sub_pos]
    calc Real.exp (-(t * Real.exp a / u)) * (Real.exp a * (1 + a + a ^ 2))
        ≤ Real.exp (-(t * Real.exp a / u)) * (Real.exp a * Real.exp (2 * a)) := by gcongr
      _ = Real.exp (-(t * Real.exp a / u) + (a + 2 * a)) := by rw [Real.exp_add, Real.exp_add]
      _ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  · have h : derivWithin (lift₁ u) (Ici t) t = 1 :=
      (((hasDerivAt_id t).hasDerivWithinAt).congr
        (fun s hs => by simp [lift₁, raise_of_one_le (le_trans ht1 hs)])
        (by simp [lift₁, raise_of_one_le ht1])).derivWithin (uniqueDiffWithinAt_Ici t)
    rw [(differentiableAt_lift₁ u ht).derivWithin (uniqueDiffWithinAt_Ici t)] at h
    rw [h]
    exact one_pos

/-- The raised squared height increases strictly. -/
theorem strictMonoOn_lift₁ {u : ℝ} (hu : u ≤ 1 / 8) : StrictMonoOn (lift₁ u) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ fun t ht => ?_
  · exact continuousOn_id.add (continuousOn_raise.comp
      (continuousOn_const.prodMk continuousOn_id) fun t ht => ht)
  · rw [interior_Ici] at ht
    exact deriv_lift₁_pos hu ht

/-- Above its parameter every squared height is reached exactly. -/
theorem exists_lift₁_eq {u s : ℝ} (hs0 : 0 < s) (hs : u < s) :
    ∃ t, 0 < t ∧ lift₁ u t = s := by
  have hc : ContinuousOn (lift₁ u) (Icc 0 (max s 1)) :=
    continuousOn_id.add (continuousOn_raise.comp
      (continuousOn_const.prodMk continuousOn_id) fun t ht => ht.1)
  have hM : lift₁ u (max s 1) = max s 1 := by simp [lift₁, raise_of_one_le (le_max_right s 1)]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (by positivity) hc
    (show s ∈ Icc (lift₁ u 0) (lift₁ u (max s 1)) by
      rw [lift₁_zero, hM]
      exact ⟨(max_lt hs hs0).le, le_max_left _ _⟩)
  refine ⟨t, ht.1.lt_of_ne fun h => ?_, he⟩
  rw [← h, lift₁_zero] at he
  exact (max_lt hs hs0).ne he

/-! ### The map of the half space -/

/-- The parameter of a point of the plane over the disc with centre `(a, b)` and squared radius
`r`. -/
def discParam (a b r : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ := r - (v 0 - a) ^ 2 - (v 1 - b) ^ 2

/-- The parameter of the half balls: the larger of the parameters of the two discs, which do not
overlap, restricted to a point of one of them. -/
noncomputable def pushSq (p₁ p₂ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  v 2 ^ 2 + raise (p₁ v) (v 2 ^ 2) + raise (p₂ v) (v 2 ^ 2)

/-- The map of the half space with the sign `σ`. -/
noncomputable def push (σ : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[v 0, v 1, σ * √(pushSq p₁ p₂ v)]

/-- Hypotheses on two parameters: they depend on the first two coordinates only and smoothly,
they are at most `1/8`, and at most one is positive at a point. -/
def IsPushPair (p₁ p₂ : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ContDiff ℝ ∞ p₁ ∧ ContDiff ℝ ∞ p₂ ∧
    (∀ v w : EuclideanSpace ℝ (Fin 3), v 0 = w 0 → v 1 = w 1 → p₁ v = p₁ w ∧ p₂ v = p₂ w) ∧
    (∀ v, p₁ v ≤ 1 / 8 ∧ p₂ v ≤ 1 / 8) ∧ ∀ v, p₁ v ≤ 0 ∨ p₂ v ≤ 0

variable {σ : ℝ} {p₁ p₂ : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- The two parameters act as one, the larger one. -/
theorem IsPushPair.pushSq_eq (h : IsPushPair p₁ p₂) (v : EuclideanSpace ℝ (Fin 3)) :
    pushSq p₁ p₂ v = lift₁ (max (p₁ v) (p₂ v)) (v 2 ^ 2) := by
  have ht := sq_nonneg (v 2)
  unfold pushSq lift₁
  rcases h.2.2.2.2 v with h1 | h1
  · rw [raise_of_nonpos h1 ht, add_zero]
    rcases le_or_gt (p₂ v) 0 with h2 | h2
    · rw [raise_of_nonpos h2 ht, raise_of_nonpos (max_le h1 h2) ht]
    · rw [max_eq_right (h1.trans h2.le)]
  · rw [raise_of_nonpos h1 ht, add_zero]
    rcases le_or_gt (p₁ v) 0 with h2 | h2
    · rw [raise_of_nonpos h2 ht, raise_of_nonpos (max_le h2 h1) ht]
    · rw [max_eq_left (h1.trans h2.le)]

/-- The common parameter is at most `1/8`. -/
theorem IsPushPair.max_le (h : IsPushPair p₁ p₂) (v : EuclideanSpace ℝ (Fin 3)) :
    max (p₁ v) (p₂ v) ≤ 1 / 8 :=
  _root_.max_le (h.2.2.2.1 v).1 (h.2.2.2.1 v).2

/-- A pushed squared height is at least the squared height and both parameters; it is larger
than the parameters at a positive height. -/
theorem IsPushPair.le_pushSq (h : IsPushPair p₁ p₂) (v : EuclideanSpace ℝ (Fin 3)) :
    v 2 ^ 2 ≤ pushSq p₁ p₂ v ∧ max (p₁ v) (p₂ v) ≤ pushSq p₁ p₂ v ∧
      (v 2 ≠ 0 → max (p₁ v) (p₂ v) < pushSq p₁ p₂ v) ∧
      (v 2 = 0 → pushSq p₁ p₂ v = max (max (p₁ v) (p₂ v)) 0) := by
  rw [h.pushSq_eq v]
  have ht := sq_nonneg (v 2)
  have h0 := lift₁_zero (max (p₁ v) (p₂ v))
  refine ⟨le_add_of_nonneg_right (raise_mem ht).1, ?_, fun hv => ?_, fun hv => ?_⟩
  · exact (le_max_left _ 0).trans (h0 ▸
      (strictMonoOn_lift₁ (h.max_le v)).monotoneOn self_mem_Ici ht ht)
  · exact (le_max_left _ 0).trans_lt (h0 ▸
      strictMonoOn_lift₁ (h.max_le v) self_mem_Ici ht (by positivity))
  · rw [hv, zero_pow two_ne_zero, h0]

/-- The pushed squared height is continuous. -/
theorem IsPushPair.continuous_pushSq (h : IsPushPair p₁ p₂) : Continuous (pushSq p₁ p₂) := by
  have hz : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v 2 ^ 2 := by fun_prop
  exact (hz.add (continuousOn_raise.comp_continuous (h.1.continuous.prodMk hz)
    fun v => sq_nonneg (v 2))).add
      (continuousOn_raise.comp_continuous (h.2.1.continuous.prodMk hz) fun v => sq_nonneg (v 2))

/-- The map of the half space is continuous. -/
theorem IsPushPair.continuous_push (h : IsPushPair p₁ p₂) : Continuous (push σ p₁ p₂) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (0 : Fin 3)).continuous
  · exact (EuclideanSpace.proj (1 : Fin 3)).continuous
  · exact continuous_const.mul h.continuous_pushSq.sqrt

/-- The map of the half space is smooth off the plane. -/
theorem IsPushPair.contDiffAt_push (h : IsPushPair p₁ p₂) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v 2 ≠ 0) : ContDiffAt ℝ ∞ (push σ p₁ p₂) v := by
  have hp : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) => w i) v := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have ht : (0 : ℝ) < v 2 ^ 2 := by positivity
  have hr : ∀ p : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ p →
      ContDiffAt ℝ ∞ (fun w => raise (p w) (w 2 ^ 2)) v := fun p hp' =>
    ContDiffAt.comp (g := fun b : ℝ × ℝ => raise b.1 b.2) v
      (contDiffAt_raise (a := (p v, v 2 ^ 2)) ht) (hp'.contDiffAt.prodMk ((hp 2).pow 2))
  have hsq : ContDiffAt ℝ ∞ (pushSq p₁ p₂) v :=
    (((hp 2).pow 2).add (hr p₁ h.1)).add (hr p₂ h.2.1)
  have hpos : 0 < pushSq p₁ p₂ v := lt_of_lt_of_le (by positivity) (h.le_pushSq v).1
  rw [contDiffAt_piLp]
  intro i
  fin_cases i
  · exact hp 0
  · exact hp 1
  · exact contDiffAt_const.mul (hsq.sqrt hpos.ne')

/-- Away from the ball of radius two the map of the half space is the identity, when both
parameters vanish outside the unit disc. -/
theorem IsPushPair.push_eq_self (hσ : σ ^ 2 = 1)
    (hout : ∀ v : EuclideanSpace ℝ (Fin 3), 1 ≤ v 0 ^ 2 + v 1 ^ 2 → p₁ v ≤ 0 ∧ p₂ v ≤ 0)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 ≤ σ * v 2) (h2 : 2 ≤ ‖v‖) : push σ p₁ p₂ v = v := by
  have hn : 4 ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    have : (2 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
    simp only [Real.norm_eq_abs, sq_abs] at this
    linarith
  have e : pushSq p₁ p₂ v = v 2 ^ 2 := by
    rcases le_or_gt 1 (v 2 ^ 2) with h | h
    · simp [pushSq, raise_of_one_le h]
    · obtain ⟨h1, h1'⟩ := hout v (by linarith)
      simp [pushSq, raise_of_nonpos h1 (sq_nonneg _), raise_of_nonpos h1' (sq_nonneg _)]
  ext i
  fin_cases i
  · rfl
  · rfl
  · show σ * √(pushSq p₁ p₂ v) = v 2
    rw [e, show v 2 ^ 2 = (σ * v 2) ^ 2 by rw [mul_pow, hσ, one_mul], Real.sqrt_sq hv,
      ← mul_assoc, ← sq, hσ, one_mul]

/-- The map of the half space is injective on the open half space. -/
theorem IsPushPair.injOn_push (h : IsPushPair p₁ p₂) (hσ : σ ≠ 0) :
    InjOn (push σ p₁ p₂) {v | 0 < σ * v 2} := by
  intro v hv w hw e
  have e0 : v 0 = w 0 := by
    simpa [push] using congrArg (fun a : EuclideanSpace ℝ (Fin 3) => a 0) e
  have e1 : v 1 = w 1 := by
    simpa [push] using congrArg (fun a : EuclideanSpace ℝ (Fin 3) => a 1) e
  have e2 : σ * √(pushSq p₁ p₂ v) = σ * √(pushSq p₁ p₂ w) :=
    congrArg (fun a : EuclideanSpace ℝ (Fin 3) => a 2) e
  have e3 : pushSq p₁ p₂ v = pushSq p₁ p₂ w :=
    (Real.sqrt_inj ((sq_nonneg _).trans (h.le_pushSq v).1)
      ((sq_nonneg _).trans (h.le_pushSq w).1)).1 (mul_left_cancel₀ hσ e2)
  rw [h.pushSq_eq v, h.pushSq_eq w, (h.2.2.1 v w e0 e1).1, (h.2.2.1 v w e0 e1).2] at e3
  have e4 : v 2 ^ 2 = w 2 ^ 2 :=
    (strictMonoOn_lift₁ (h.max_le w)).injOn (mem_Ici.2 (sq_nonneg _)) (mem_Ici.2 (sq_nonneg _)) e3
  have hv' : (0 : ℝ) < σ * v 2 := hv
  have hw' : (0 : ℝ) < σ * w 2 := hw
  have e5 : σ * v 2 = σ * w 2 :=
    (sq_eq_sq₀ hv'.le hw'.le).1 (by rw [mul_pow, mul_pow, e4])
  ext i
  fin_cases i
  exacts [e0, e1, mul_left_cancel₀ hσ e5]

/-- Every point above both parameters is the image of a point of the open half space. -/
theorem IsPushPair.exists_push_eq (h : IsPushPair p₁ p₂) (hσ : σ ^ 2 = 1)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : 0 < σ * w 2) (hw' : max (p₁ w) (p₂ w) < w 2 ^ 2) :
    ∃ v : EuclideanSpace ℝ (Fin 3), 0 < σ * v 2 ∧ push σ p₁ p₂ v = w := by
  have hw2 : w 2 ≠ 0 := fun h0 => by simp [h0] at hw
  obtain ⟨t, ht, he⟩ := exists_lift₁_eq (s := w 2 ^ 2) (by positivity) hw'
  refine ⟨!₂[w 0, w 1, σ * √t], ?_, ?_⟩
  · show 0 < σ * (σ * √t)
    rw [← mul_assoc, ← sq, hσ, one_mul]
    exact Real.sqrt_pos.2 ht
  · have h0 := h.2.2.1 !₂[w 0, w 1, σ * √t] w rfl rfl
    ext i
    fin_cases i
    · rfl
    · rfl
    · show σ * √(pushSq p₁ p₂ !₂[w 0, w 1, σ * √t]) = w 2
      rw [h.pushSq_eq, h0.1, h0.2]
      show σ * √(lift₁ _ ((σ * √t) ^ 2)) = w 2
      rw [mul_pow, hσ, one_mul, Real.sq_sqrt ht.le, he,
        show w 2 ^ 2 = (σ * w 2) ^ 2 by rw [mul_pow, hσ, one_mul], Real.sqrt_sq hw.le,
        ← mul_assoc, ← sq, hσ, one_mul]

/-- At a point of the open half space the differential of the map sends the vertical vector to
a positive multiple of itself, and it is injective. -/
theorem IsPushPair.fderiv_push (h : IsPushPair p₁ p₂) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : 0 < σ * v 2) :
    ∃ c : ℝ, 0 < c ∧
      fderiv ℝ (push σ p₁ p₂) v (EuclideanSpace.single 2 1) = c • EuclideanSpace.single 2 1 ∧
      Function.Injective (fderiv ℝ (push σ p₁ p₂) v) := by
  have hv2 : v 2 ≠ 0 := fun h0 => by simp [h0] at hv
  have hd : DifferentiableAt ℝ (push σ p₁ p₂) v :=
    (h.contDiffAt_push hv2).differentiableAt (by simp)
  set f := fderiv ℝ (push σ p₁ p₂) v
  have hcomp : ∀ i : Fin 3, i ≠ 2 → ∀ w, f w i = w i := by
    intro i hi w
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp v hd.hasFDerivAt)
    have e : (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ push σ p₁ p₂) =
        ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i) := by
      funext a
      fin_cases i
      · rfl
      · rfl
      · exact absurd rfl hi
    rw [e] at h1
    exact congrArg (fun g : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => g w)
      (h1.unique (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt)
  set u := max (p₁ v) (p₂ v)
  have hline : HasDerivAt (fun z : ℝ => v + (z - v 2) • EuclideanSpace.single 2 (1 : ℝ))
      (EuclideanSpace.single 2 1) (v 2) := by
    simpa using (((hasDerivAt_id (v 2)).sub_const (v 2)).smul_const
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add v
  have hF : HasDerivAt (fun z : ℝ => σ * √(lift₁ u (z ^ 2))) (f (EuclideanSpace.single 2 1) 2)
      (v 2) := by
    have hd' : HasFDerivAt (push σ p₁ p₂) f (v + (v 2 - v 2) • EuclideanSpace.single 2 (1 : ℝ)) := by
      simpa using hd.hasFDerivAt
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt (v 2)
      (hd'.comp_hasDerivAt (v 2) hline)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    show σ * √(lift₁ u (z ^ 2)) =
      σ * √(pushSq p₁ p₂ (v + (z - v 2) • EuclideanSpace.single 2 (1 : ℝ)))
    have h0 := h.2.2.1 (v + (z - v 2) • EuclideanSpace.single 2 (1 : ℝ)) v (by simp) (by simp)
    rw [h.pushSq_eq, h0.1, h0.2]
    simp [u]
  have ht : 0 < v 2 ^ 2 := by positivity
  have hpos : 0 < lift₁ u (v 2 ^ 2) := by
    rw [← h.pushSq_eq v]
    exact lt_of_lt_of_le ht (h.le_pushSq v).1
  have hG := ((differentiableAt_lift₁ u ht).hasDerivAt.comp (h := fun z : ℝ => z ^ 2) (v 2)
    (hasDerivAt_pow 2 (v 2))).sqrt
    hpos.ne' |>.const_mul σ
  have hc := hF.unique hG
  refine ⟨f (EuclideanSpace.single 2 1) 2, ?_, ?_, ?_⟩
  · rw [hc]
    have := deriv_lift₁_pos (h.max_le v) ht
    have hs : 0 < √(lift₁ u (v 2 ^ 2)) := Real.sqrt_pos.2 hpos
    calc (0 : ℝ) < σ * v 2 * (2 * deriv (lift₁ u) (v 2 ^ 2)) / (2 * √(lift₁ u (v 2 ^ 2))) := by
          positivity
      _ = _ := by simp [Function.comp_apply]; ring
  · ext i
    fin_cases i
    · simpa using hcomp 0 (by decide) (EuclideanSpace.single 2 1)
    · simpa using hcomp 1 (by decide) (EuclideanSpace.single 2 1)
    · simp
  · rw [injective_iff_map_eq_zero]
    intro w hw
    have w0 : w 0 = 0 := by rw [← hcomp 0 (by decide) w, hw]; rfl
    have w1 : w 1 = 0 := by rw [← hcomp 1 (by decide) w, hw]; rfl
    have e : w = w 2 • EuclideanSpace.single 2 (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [w0, w1]
    have h2 : w 2 * f (EuclideanSpace.single 2 1) 2 = 0 := by
      have := congrArg (fun a : EuclideanSpace ℝ (Fin 3) => a 2) hw
      rw [e, map_smul] at this
      simpa using this
    have hpos2 : f (EuclideanSpace.single 2 1) 2 ≠ 0 := by
      rw [hc]
      have := deriv_lift₁_pos (h.max_le v) ht
      have hs : 0 < √(lift₁ u (v 2 ^ 2)) := Real.sqrt_pos.2 hpos
      refine ne_of_gt ?_
      calc (0 : ℝ) < σ * v 2 * (2 * deriv (lift₁ u) (v 2 ^ 2)) / (2 * √(lift₁ u (v 2 ^ 2))) := by
            positivity
        _ = _ := by simp [Function.comp_apply]; ring
    rw [e, (mul_eq_zero.1 h2).resolve_right hpos2, zero_smul]

end Kuperberg.SphereCircle
