/-
Loops of injections of a plane disc that fix its centre.
-/
import Canon.Lemmas.HandleCalculus.LineField.PuncturedTube
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Loops of injections of a punctured disc

An injection of a plane disc that fixes the centre is, off the centre, the first or the inverse
power of the identity times an exponential.  For a closed family over the segment of maps of the
disc that vanish only at the centre, injective at the start, the turning of a point off the centre is one integer `n`, and along a curve of points the
logarithm changes by `± 1` times the change along the curve plus `2 π i n`; for a pair of curves
which may change places at the end the product changes likewise with `2 n`.

## Main results

* `Complex.exponent_eq_one_or_neg_one`: the exponent of an injection is a unit.
* `Complex.exists_loop_law`: the changes along a closed family.
* `Complex.exists_twist_law`: the change along pairs of curves near a circle, moved by such a
  family over a punctured disc.
-/

open Set Metric
open scoped Real

namespace Complex

/-- If an injection of a disc that fixes the centre is a power of the identity times an exponential
off the centre, then the power is the first or the inverse one. -/
theorem exponent_eq_one_or_neg_one {r : ℝ} (hr : 0 < r) {h : ℂ → ℂ}
    (hc : ContinuousOn h (ball 0 r)) (hi : InjOn h (ball 0 r)) (h0 : h 0 = 0) {m : ℤ}
    {l : ℂ → ℂ} (hl : ContinuousOn l (ball 0 r \ {0}))
    (he : ∀ z ∈ ball (0 : ℂ) r \ {0}, h z = z ^ m * exp (l z)) : m = 1 ∨ m = -1 := by
  have hr2 : 0 < r / 2 := half_pos hr
  have hsub : closedBall (0 : ℂ) (r / 2) ⊆ ball 0 r := closedBall_subset_ball (half_lt_self hr)
  have hopen : IsOpen (h '' ball 0 (r / 2)) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl isOpen_ball
      (hc.mono (ball_subset_closedBall.trans hsub)) (hi.mono (ball_subset_closedBall.trans hsub))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1 hopen 0 ⟨0, mem_ball_self hr2, h0⟩
  set k := Function.invFunOn h (closedBall 0 (r / 2))
  have hk : ∀ w ∈ ball (0 : ℂ) δ, k w ∈ closedBall 0 (r / 2) ∧ h (k w) = w := fun w hw => by
    have hw' : w ∈ h '' closedBall 0 (r / 2) := image_mono ball_subset_closedBall (hδsub hw)
    exact ⟨Function.invFunOn_mem hw', Function.invFunOn_eq hw'⟩
  have hkc : ContinuousOn k (ball 0 δ) := by
    refine ContinuousOn.mono (s := h '' closedBall 0 (r / 2)) ?_ fun w hw =>
      image_mono ball_subset_closedBall (hδsub hw)
    refine continuousOn_iff_isClosed.2 fun t ht => ⟨h '' (closedBall 0 (r / 2) ∩ t),
      (((isCompact_closedBall 0 _).inter_right ht).image_of_continuousOn
        (hc.mono (inter_subset_left.trans hsub))).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, p, hp, rfl⟩
      exact ⟨⟨p, ⟨hp, by simpa [k, (hi.mono hsub).leftInvOn_invFunOn hp] using hy⟩, rfl⟩, p, hp, rfl⟩
    · rintro ⟨⟨p, ⟨hp, hpt⟩, rfl⟩, -⟩
      exact ⟨by simpa [k, (hi.mono hsub).leftInvOn_invFunOn hp] using hpt, p, hp, rfl⟩
  -- the inverse is a power times an exponential as well
  obtain ⟨j, l', hl', he'⟩ := exists_zpow_mul_exp (K := ({0} : Set ℂ)) (convex_singleton 0) hδ
    (F := fun p => k p.2) (hkc.comp continuousOn_snd fun p hp => hp.2.1)
    fun p hp e => hp.2.2 (by
      have h1 := (hk _ hp.2.1).2
      rwa [e, h0, eq_comm] at h1)
  -- a small circle
  obtain ⟨η, hη, hηsub⟩ := Metric.continuousWithinAt_iff.1 (hc 0 (mem_ball_self hr)) δ hδ
  obtain ⟨ρ, hρ, hρη, hρr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < η ∧ ρ < r / 2 :=
    ⟨min η (r / 2) / 2, by positivity, by linarith [min_le_left η (r / 2)],
      by linarith [min_le_right η (r / 2)]⟩
  let c : unitInterval → ℂ := fun s => (ρ : ℂ) * exp (2 * π * I * s)
  have hρ0 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hcc : Continuous c := by fun_prop
  have hcn : ∀ s, ‖c s‖ = ρ := fun s => by
    rw [norm_mul, norm_exp, norm_real, Real.norm_of_nonneg hρ.le]
    simp
  have hcmem : ∀ s, c s ∈ ball (0 : ℂ) r \ {0} := fun s =>
    ⟨mem_ball_zero_iff.2 ((hcn s).trans_lt (hρr.trans (half_lt_self hr))),
      mul_ne_zero hρ0 (exp_ne_zero _)⟩
  have hcl : c 0 = c 1 := by simp [c, exp_two_pi_mul_I]
  have hturn : logChange c = 2 * π * I := by
    rw [logChange_const_mul hρ0 (by fun_prop) fun s => exp_ne_zero _, logChange_exp_two_pi]
  have himg : ∀ s, h (c s) ∈ ball (0 : ℂ) δ \ {0} := fun s => by
    refine ⟨?_, fun e => (hcmem s).2 (hi (hcmem s).1 (mem_ball_self hr) (e.trans h0.symm))⟩
    have := hηsub (hcmem s).1 (by rw [dist_zero_right, hcn]; exact hρη)
    rwa [h0] at this
  have hkh : ∀ s, k (h (c s)) = c s := fun s => hi (hsub (hk _ (himg s).1).1) (hcmem s).1
    (hk _ (himg s).1).2
  have h₁ : logChange (fun s => h (c s)) = m * logChange c := by
    have := logChange_zpow_mul_exp (X := ℂ) (S := univ ×ˢ (ball 0 r \ {0}))
      (fun p hp => hp.2.2) (F := fun p => h p.2) (l := fun p => l p.2)
      (hl.comp continuousOn_snd fun p hp => hp.2) (fun p hp => he _ hp.2)
      (γ := fun s => (0, c s)) (by fun_prop) fun s => ⟨mem_univ _, hcmem s⟩
    simpa [hcl] using this
  have h₂ : logChange (fun s => k (h (c s))) = j * logChange (fun s => h (c s)) := by
    have := logChange_zpow_mul_exp (X := ℂ) (S := ({0} : Set ℂ) ×ˢ (ball 0 δ \ {0}))
      (fun p hp => hp.2.2) (F := fun p => k p.2) (l := l') hl' he'
      (γ := fun s => (0, h (c s)))
      (continuous_const.prodMk (hc.comp_continuous hcc fun s => (hcmem s).1))
      fun s => ⟨rfl, himg s⟩
    simpa [hcl] using this
  simp only [hkh] at h₂
  rw [h₁, hturn, ← mul_assoc] at h₂
  have h₃ : ((j * m : ℤ) : ℂ) = 1 := by
    push_cast
    exact (mul_right_cancel₀ two_pi_I_ne_zero (by rw [one_mul]; exact h₂)).symm
  exact Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact_mod_cast h₃)

/-- **Changes along a closed family of injections.** -/
theorem exists_loop_law {r : ℝ} (hr : 0 < r) {F : ℝ × ℂ → ℂ}
    (hF : ContinuousOn F (Icc 0 1 ×ˢ ball 0 r))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) r \ {0}, F (t, z) ≠ 0)
    (hi : InjOn (fun z => F (0, z)) (ball 0 r)) (h0 : F (0, 0) = 0) (hper : ∀ z ∈ ball (0 : ℂ) r, F (1, z) = F (0, z)) :
    ∃ m n : ℤ, (m = 1 ∨ m = -1) ∧
      ((∃ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) r, F (t, z) = z) → m = 1) ∧
      (∀ a : unitInterval → ℂ, Continuous a → (∀ s, a s ∈ ball (0 : ℂ) r \ {0}) → a 1 = a 0 →
        logChange (fun s => F (s, a s)) = m * logChange a + n * (2 * π * I)) ∧
      ∀ a b : unitInterval → ℂ, Continuous a → Continuous b →
        (∀ s, a s ∈ ball (0 : ℂ) r \ {0}) → (∀ s, b s ∈ ball (0 : ℂ) r \ {0}) →
        (a 1 = a 0 ∧ b 1 = b 0 ∨ a 1 = b 0 ∧ b 1 = a 0) →
        logChange (fun s => F (s, a s) * F (s, b s)) =
          m * logChange (fun s => a s * b s) + (2 * n : ℤ) * (2 * π * I) := by
  set S := Icc (0 : ℝ) 1 ×ˢ (ball (0 : ℂ) r \ {0})
  have hne : ∀ p ∈ S, F p ≠ 0 := fun p hp => hne p.1 hp.1 p.2 hp.2
  obtain ⟨m, l, hl, he⟩ := exists_zpow_mul_exp (convex_Icc (0 : ℝ) 1) hr
    (hF.mono (prod_mono_right sdiff_subset)) hne
  have hm : m = 1 ∨ m = -1 := exponent_eq_one_or_neg_one hr
    (hF.comp (continuousOn_const.prodMk continuousOn_id) fun z hz =>
      ⟨left_mem_Icc.2 zero_le_one, hz⟩) hi h0
    (hl.comp (continuousOn_const.prodMk continuousOn_id) fun z hz =>
      ⟨left_mem_Icc.2 zero_le_one, hz⟩)
    fun z hz => he (0, z) ⟨left_mem_Icc.2 zero_le_one, hz⟩
  -- the difference of the logarithm at the two ends is one integer
  have hpc : IsPreconnected (ball (0 : ℂ) r \ {0}) := by
    have heq : exp '' {w : ℂ | w.re < Real.log r} = ball (0 : ℂ) r \ {0} := by
      ext z
      refine ⟨?_, fun hz => ⟨log z, ?_, exp_log hz.2⟩⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨by rw [mem_ball_zero_iff, norm_exp]; exact (Real.lt_log_iff_exp_lt hr).1 hw,
          exp_ne_zero _⟩
      · simp only [mem_ofPred_eq, log_re]
        exact Real.log_lt_log (norm_pos_iff.2 hz.2) (by simpa using hz.1)
    rw [← heq]
    exact (convex_halfSpace_re_lt (Real.log r)).isPreconnected.image _ continuous_exp.continuousOn
  have : PreconnectedSpace (ball (0 : ℂ) r \ {0} : Set ℂ) := isPreconnected_iff_preconnectedSpace.1 hpc
  let d : ℂ → ℂ := fun z => l (1, z) - l (0, z)
  have hd : ∀ z : (ball (0 : ℂ) r \ {0} : Set ℂ), ∃ n : ℤ, d z = n * (2 * π * I) := fun z => by
    refine exp_eq_one_iff.1 ?_
    have h1 := he (1, z.1) ⟨right_mem_Icc.2 zero_le_one, z.2⟩
    have h2 := he (0, z.1) ⟨left_mem_Icc.2 zero_le_one, z.2⟩
    rw [hper _ z.2.1, h2] at h1
    rw [exp_sub, div_eq_one_iff_eq (exp_ne_zero _)]
    exact (mul_left_cancel₀ (zpow_ne_zero _ z.2.2) h1).symm
  have hdc : Continuous fun z : (ball (0 : ℂ) r \ {0} : Set ℂ) => d z := by
    refine Continuous.sub ?_ ?_
    · exact hl.comp_continuous (by fun_prop) fun z => ⟨right_mem_Icc.2 zero_le_one, z.2⟩
    · exact hl.comp_continuous (by fun_prop) fun z => ⟨left_mem_Icc.2 zero_le_one, z.2⟩
  have hz₀ : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r \ {0} :=
    ⟨by rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (half_pos hr).le]; linarith,
      ofReal_ne_zero.2 (half_pos hr).ne'⟩
  obtain ⟨n, hn⟩ := hd ⟨_, hz₀⟩
  have hdn : ∀ z ∈ ball (0 : ℂ) r \ {0}, l (1, z) = l (0, z) + n * (2 * π * I) := fun z hz => by
    have := eq_of_continuous_of_forall_exists_int_mul
      (g := fun z : (ball (0 : ℂ) r \ {0} : Set ℂ) => d z) hdc hd ⟨z, hz⟩ ⟨_, hz₀⟩
    simp only [d] at this hn
    linear_combination this + hn
  have hlaw : ∀ a : unitInterval → ℂ, Continuous a → (∀ s, a s ∈ ball (0 : ℂ) r \ {0}) →
      logChange (fun s => F (s, a s)) =
        m * logChange a + (l (0, a 1) - l (0, a 0)) + n * (2 * π * I) := fun a ha ham => by
    have := logChange_zpow_mul_exp (X := ℝ) (S := S) (fun p hp => hp.2.2) (F := F) hl he
      (γ := fun s => ((s : ℝ), a s)) (by fun_prop) fun s => ⟨s.2, ham s⟩
    rw [this]
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero, hdn _ (ham 1)]
    ring
  refine ⟨m, n, hm, ?_, fun a ha ham hloop => by rw [hlaw a ha ham, hloop]; ring,
    fun a b ha hb ham hbm hend => ?_⟩
  · rintro ⟨t, ht, hid⟩
    -- on a circle in the fibre over `t` the turning is `m` and is one
    let c : unitInterval → ℂ := fun s => ((r / 2 : ℝ) : ℂ) * exp (2 * π * I * s)
    have hcc : Continuous c := by fun_prop
    have hcm : ∀ s, c s ∈ ball (0 : ℂ) r \ {0} := fun s => by
      refine ⟨?_, mul_ne_zero hz₀.2 (exp_ne_zero _)⟩
      rw [mem_ball_zero_iff, norm_mul, norm_exp, norm_real, Real.norm_of_nonneg (half_pos hr).le]
      simp only [mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re, I_im]
      norm_num
      linarith
    have hcl : c 1 = c 0 := by simp [c, exp_two_pi_mul_I]
    have hturn : logChange c = 2 * π * I := by
      rw [logChange_const_mul hz₀.2 (by fun_prop) fun s => exp_ne_zero _, logChange_exp_two_pi]
    have := logChange_zpow_mul_exp (X := ℝ) (S := S) (fun p hp => hp.2.2) (F := F) hl he
      (γ := fun s => (t, c s)) (by fun_prop) fun s => ⟨ht, hcm s⟩
    simp only [hid _ (hcm _).1, hcl, sub_self, add_zero, hturn] at this
    have h1 : (1 : ℂ) * (2 * π * I) = (m : ℂ) * (2 * π * I) := by rw [one_mul]; exact this
    exact_mod_cast (mul_right_cancel₀ two_pi_I_ne_zero h1).symm
  · have hF' : ∀ c : unitInterval → ℂ, Continuous c → (∀ s, c s ∈ ball (0 : ℂ) r \ {0}) →
        Continuous (fun s : unitInterval => F (s, c s)) ∧ ∀ s : unitInterval, F (s, c s) ≠ 0 :=
      fun c hc hcm => ⟨hF.comp_continuous (by fun_prop) fun s => ⟨s.2, (hcm s).1⟩,
        fun s => hne _ ⟨s.2, hcm s⟩⟩
    rw [logChange_mul (hF' a ha ham).1 (hF' a ha ham).2 (hF' b hb hbm).1 (hF' b hb hbm).2,
      logChange_mul ha (fun s => (ham s).2) hb (fun s => (hbm s).2), hlaw a ha ham, hlaw b hb hbm]
    rcases hend with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;> push_cast <;> ring

/-- **Pairs moved by a family over a punctured disc.**  The logarithm of the product of the moved
pair changes by that of the pair and twice the turning `n` of a point over the circle; over every
closed curve of the punctured disc a point turns `n` times as often as the curve. -/
theorem exists_twist_law {r R δ : ℝ} (hr : 0 < r) (hrR : 2 * r ≤ R) (hδ : 0 < δ) {ρ : ℂ × ℂ → ℂ}
    (hρ : ContinuousOn ρ ((ball (0 : ℂ) R \ {0}) ×ˢ ball 0 δ))
    (hi : ∀ u ∈ ball (0 : ℂ) R \ {0}, InjOn (fun z => ρ (u, z)) (ball 0 δ))
    (h0 : ∀ u ∈ ball (0 : ℂ) R \ {0}, ρ (u, 0) = 0)
    (hid : ∃ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) δ, ρ (r * exp (2 * π * I * t), z) = z) :
    ∃ n : ℤ,
      (∀ (ua ub za zb : unitInterval → ℂ), Continuous ua → Continuous ub → Continuous za →
        Continuous zb → (∀ t : unitInterval, ‖ua t - r * exp (2 * π * I * t)‖ < r / 2 ∧
          ‖ub t - r * exp (2 * π * I * t)‖ < r / 2 ∧
          za t ∈ ball 0 δ \ {0} ∧ zb t ∈ ball 0 δ \ {0}) →
        (ua 1 = ua 0 ∧ ub 1 = ub 0 ∧ za 1 = za 0 ∧ zb 1 = zb 0 ∨
          ua 1 = ub 0 ∧ ub 1 = ua 0 ∧ za 1 = zb 0 ∧ zb 1 = za 0) →
        logChange (fun t => ρ (ua t, za t) * ρ (ub t, zb t)) =
          logChange (fun t => za t * zb t) + (2 * n : ℤ) * (2 * π * I)) ∧
      ∀ γ : unitInterval → ℂ, Continuous γ → (∀ t, γ t ∈ ball 0 R \ {0}) → γ 1 = γ 0 →
        ∀ z ∈ ball (0 : ℂ) δ \ {0}, logChange (fun t => ρ (γ t, z)) = n * logChange γ := by
  let c : ℝ → ℂ := fun t => r * exp (2 * π * I * t)
  have hcc : Continuous c := by fun_prop
  have hcn : ∀ t, ‖c t‖ = r := fun t => by
    rw [norm_mul, norm_exp, norm_real, Real.norm_of_nonneg hr.le]
    simp
  have hnear : ∀ (u : ℂ) (t : ℝ), ‖u - c t‖ < r / 2 → u ∈ ball (0 : ℂ) R \ {0} := fun u t hu => by
    have h1 := norm_sub_norm_le u (c t)
    have h2 := norm_sub_norm_le (c t) u
    rw [norm_sub_rev (c t) u, hcn] at h2
    rw [hcn] at h1
    exact ⟨mem_ball_zero_iff.2 (by linarith), fun e => by
      rw [mem_singleton_iff.1 e, zero_sub, norm_neg, hcn] at hu
      linarith⟩
  have hcm : ∀ t, c t ∈ ball (0 : ℂ) R \ {0} := fun t => hnear _ t (by simp [hr])
  have hne : ∀ u ∈ ball (0 : ℂ) R \ {0}, ∀ z ∈ ball (0 : ℂ) δ \ {0}, ρ (u, z) ≠ 0 :=
    fun u hu z hz e => hz.2 (hi u hu hz.1 (mem_ball_self hδ) (e.trans (h0 u hu).symm))
  obtain ⟨m, n, -, hm, hone, hpair⟩ := exists_loop_law hδ (F := fun p => ρ (c p.1, p.2))
    (hρ.comp ((hcc.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp => ⟨hcm _, hp.2⟩)
    (fun t _ z hz => hne _ (hcm t) z hz) (hi _ (hcm 0)) (h0 _ (hcm 0))
    fun z _ => by simp [c, exp_two_pi_mul_I]
  obtain rfl : m = 1 := hm hid
  refine ⟨n, fun ua ub za zb hua hub hza hzb hmem hend => ?_, fun γ hγ hγm hγl z hz => ?_⟩
  · -- move the base points to the circle along segments
    let mv : (unitInterval → ℂ) → unitInterval × unitInterval → ℂ := fun u w =>
      u w.1 + (w.2 : ℝ) • (c w.1 - u w.1)
    have hmv : ∀ u : unitInterval → ℂ, (∀ t : unitInterval, ‖u t - c t‖ < r / 2) →
        ∀ w, mv u w ∈ ball (0 : ℂ) R \ {0} := fun u hu w => by
      refine hnear _ w.1 ?_
      have : mv u w - c w.1 = (1 - (w.2 : ℝ)) • (u w.1 - c w.1) := by
        simp only [mv, real_smul]
        push_cast
        ring
      rw [this, norm_smul, Real.norm_of_nonneg (by linarith [w.2.2.2])]
      nlinarith [hu w.1, norm_nonneg (u w.1 - c w.1), w.2.2.1]
    have hua' := hmv ua fun t => (hmem t).1
    have hub' := hmv ub fun t => (hmem t).2.1
    let G : unitInterval × unitInterval → ℂ := fun w =>
      ρ (mv ua w, za w.1) * ρ (mv ub w, zb w.1)
    have hmvc : ∀ u : unitInterval → ℂ, Continuous u → Continuous (mv u) := fun u hu => by
      fun_prop
    have hG : Continuous G :=
      (hρ.comp_continuous ((hmvc ua hua).prodMk (hza.comp continuous_fst))
        fun w => ⟨hua' w, (hmem w.1).2.2.1.1⟩).mul
      (hρ.comp_continuous ((hmvc ub hub).prodMk (hzb.comp continuous_fst))
        fun w => ⟨hub' w, (hmem w.1).2.2.2.1⟩)
    have key := logChange_boundary hG fun w => mul_ne_zero
      (hne _ (hua' w) _ (hmem w.1).2.2.1) (hne _ (hub' w) _ (hmem w.1).2.2.2)
    have hside : (fun s => G (1, s)) = fun s => G (0, s) := funext fun s => by
      have hc1 : c ((1 : unitInterval) : ℝ) = c ((0 : unitInterval) : ℝ) := by
        simp [c, exp_two_pi_mul_I]
      rcases hend with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
      · simp only [G, mv, e1, e2, e3, e4, hc1]
      · simp only [G, mv, e1, e2, e3, e4, hc1]
        ring
    rw [hside] at key
    have hlaw := hpair za zb hza hzb (fun s => (hmem s).2.2.1) (fun s => (hmem s).2.2.2) (by
      rcases hend with ⟨-, -, e3, e4⟩ | ⟨-, -, e3, e4⟩
      exacts [Or.inl ⟨e3, e4⟩, Or.inr ⟨e3, e4⟩])
    have e0 : (fun s => G (s, 0)) = fun t => ρ (ua t, za t) * ρ (ub t, zb t) :=
      funext fun s => by simp [G, mv]
    have e1 : (fun s => G (s, 1)) = fun s : unitInterval => ρ (c s, za s) * ρ (c s, zb s) :=
      funext fun s => by simp [G, mv]
    rw [e0, e1, hlaw, Int.cast_one, one_mul] at key
    linear_combination key
  · -- as a function of the base point it has no turning
    have hcont : ContinuousOn (fun p : ℂ × ℂ => ρ (p.2, z))
        (({0} : Set ℂ) ×ˢ (ball 0 R \ {0})) :=
      hρ.comp (continuousOn_snd.prodMk continuousOn_const) fun p hp => ⟨hp.2, hz.1⟩
    obtain ⟨j, l, hl, he⟩ := exists_zpow_mul_exp (convex_singleton (0 : ℂ))
      (r := R) (by linarith) hcont fun p hp => hne _ hp.2 _ hz
    have hlaw : ∀ u : unitInterval → ℂ, Continuous u → (∀ t, u t ∈ ball 0 R \ {0}) →
        u 1 = u 0 → logChange (fun t => ρ (u t, z)) = j * logChange u := fun u hu hum hul => by
      have := logChange_zpow_mul_exp (X := ℂ) (S := ({0} : Set ℂ) ×ˢ (ball 0 R \ {0}))
        (fun p hp => hp.2.2) (F := fun p => ρ (p.2, z)) (l := l) hl he
        (γ := fun t => (0, u t)) (by fun_prop) fun t => ⟨rfl, hum t⟩
      simpa [hul] using this
    have hcirc := hlaw (fun t => c t) (by fun_prop) (fun t => hcm t) (by simp [c, exp_two_pi_mul_I])
    have hz1 := hone (fun _ => z) continuous_const (fun _ => hz) rfl
    rw [logChange_const hz.2] at hz1
    have hturn : logChange (fun t : unitInterval => c t) = 2 * π * I := by
      rw [logChange_const_mul (ofReal_ne_zero.2 hr.ne') (by fun_prop) fun s => exp_ne_zero _,
        logChange_exp_two_pi]
    rw [hturn] at hcirc
    have hj : (j : ℂ) = n := mul_right_cancel₀ two_pi_I_ne_zero
      (by rw [← hcirc]; simpa using hz1)
    rw [hlaw γ hγ hγm hγl, hj]

end Complex
