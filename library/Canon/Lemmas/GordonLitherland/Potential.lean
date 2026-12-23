/-
Real potentials of circle-valued functions without periods.
-/
import Canon.Lemmas.GordonLitherland.Increments
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Potentials of circle-valued functions

A circle-valued function on a subset of a normed space has a continuous real lift on it when it
has local lifts, the set is locally joined by smooth paths, and the function has no increase round
smooth closed curves of period `2π` in the set.

## Main results

* `SmoothPath.contDiff_join`, `SmoothPath.exists_loop`: joining and closing smooth paths that are
  constant outside `[0, 1]`.
* `AddCircle.exists_continuousOn_lift_of_smooth_loops`, and for open sets
  `AddCircle.exists_continuousOn_lift_of_isOpen`.
-/

open Set Topology
open scoped ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth path in `X` from `x` to `y`: a smooth curve that stays at `x` before time `0` and at
`y` after time `1`. -/
def IsSmoothPathIn (X : Set E) (x y : E) (γ : ℝ → E) : Prop :=
  ContDiff ℝ ∞ γ ∧ (∀ t ≤ 0, γ t = x) ∧ (∀ t, 1 ≤ t → γ t = y) ∧ ∀ t, γ t ∈ X

namespace SmoothPath

variable {X : Set E} {x y z : E}

/-- A constant path. -/
theorem isSmoothPathIn_const (hx : x ∈ X) : IsSmoothPathIn X x x fun _ => x :=
  ⟨contDiff_const, fun _ _ => rfl, fun _ _ => rfl, fun _ => hx⟩

/-- The path run backwards. -/
theorem isSmoothPathIn_reverse {γ : ℝ → E} (h : IsSmoothPathIn X x y γ) :
    IsSmoothPathIn X y x fun t => γ (1 - t) :=
  ⟨h.1.comp (contDiff_const.sub contDiff_id), fun _ ht => h.2.2.1 _ (by linarith),
    fun _ ht => h.2.1 _ (by linarith), fun _ => h.2.2.2 _⟩

/-- Two paths one after the other form a smooth path. -/
theorem contDiff_join {γ δ : ℝ → E} (h : IsSmoothPathIn X x y γ) (h' : IsSmoothPathIn X y z δ) :
    IsSmoothPathIn X x z fun t => γ (2 * t) + δ (2 * t - 1) - y := by
  have hsmall : ∀ t, 2 * t ≤ 1 → γ (2 * t) + δ (2 * t - 1) - y = γ (2 * t) := fun t ht => by
    rw [h'.2.1 (2 * t - 1) (by linarith), add_sub_cancel_right]
  have hbig : ∀ t, 1 ≤ 2 * t → γ (2 * t) + δ (2 * t - 1) - y = δ (2 * t - 1) := fun t ht => by
    rw [h.2.2.1 _ ht, add_sub_cancel_left]
  refine ⟨((h.1.comp (contDiff_const.mul contDiff_id)).add
    (h'.1.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub contDiff_const,
    fun t ht => ?_, fun t ht => ?_, fun t => ?_⟩
  · change γ (2 * t) + δ (2 * t - 1) - y = x
    rw [hsmall t (by linarith)]
    exact h.2.1 _ (by linarith)
  · change γ (2 * t) + δ (2 * t - 1) - y = z
    rw [hbig t (by linarith)]
    exact h'.2.2.1 _ (by linarith)
  · change γ (2 * t) + δ (2 * t - 1) - y ∈ X
    rcases le_total (2 * t) 1 with ht | ht
    · rw [hsmall t ht]; exact h.2.2.2 _
    · rw [hbig t ht]; exact h'.2.2.2 _

/-- A path from a point to itself closes up to a smooth curve of period `T`, which runs through
the path over the period `[0, T]`. -/
theorem exists_loop {γ : ℝ → E} (h : IsSmoothPathIn X x x γ) {T : ℝ} (hT : 0 < T) :
    ∃ g : ℝ → E, ContDiff ℝ ∞ g ∧ Function.Periodic g T ∧ (∀ t, g t ∈ X) ∧
      ∀ t ∈ Icc 0 T, g t = γ (t / T) := by
  refine ⟨fun t => γ (toIcoMod hT 0 t / T), ?_, fun t => by
    simp only [toIcoMod_add_right], fun t => h.2.2.2 _, fun t ht => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
    set k : ℤ := toIcoDiv hT 0 t₀ with hk
    have hsm : ContDiff ℝ ∞ fun t => γ ((t - k • T) / T) + γ ((t - k • T) / T + 1) - x :=
      ((h.1.comp ((contDiff_id.sub contDiff_const).div_const _)).add
        (h.1.comp (((contDiff_id.sub contDiff_const).div_const _).add contDiff_const))).sub
          contDiff_const
    refine hsm.contDiffAt.congr_of_eventuallyEq ?_
    have hmem := toIcoMod_mem_Ico hT 0 t₀
    rw [zero_add] at hmem
    have hnear : ∀ᶠ t in 𝓝 t₀, -T < t - k • T ∧ t - k • T < T := by
      have h0 : t₀ - k • T = toIcoMod hT 0 t₀ := self_sub_toIcoDiv_zsmul hT 0 t₀
      have hm0 := Ioo_mem_nhds (show -T < t₀ - k • T by rw [h0]; linarith [hmem.1])
        (show t₀ - k • T < T by rw [h0]; exact hmem.2)
      exact ((continuous_id.sub continuous_const).tendsto t₀).eventually hm0
    refine hnear.mono fun t ht => ?_
    rcases lt_or_ge (t - k • T) 0 with hneg | hpos
    · have hm : toIcoMod hT 0 t = t - k • T + T :=
        (toIcoMod_eq_iff hT).2 ⟨⟨by linarith, by linarith⟩, k - 1, by rw [sub_smul, one_smul]; abel⟩
      simp only [hm, add_div, div_self hT.ne']
      rw [h.2.1 ((t - k • T) / T) (div_nonpos_of_nonpos_of_nonneg hneg.le hT.le),
        add_sub_cancel_left]
    · have hm : toIcoMod hT 0 t = t - k • T :=
        (toIcoMod_eq_iff hT).2 ⟨⟨hpos, by linarith⟩, k, by abel⟩
      simp only [hm]
      rw [h.2.2.1 ((t - k • T) / T + 1) (by linarith [div_nonneg hpos hT.le]),
        add_sub_cancel_right]
  · change γ (toIcoMod hT 0 t / T) = γ (t / T)
    rcases ht.2.eq_or_lt with heq | hlt
    · rw [heq]
      have h0 : toIcoMod hT 0 T = 0 :=
        (toIcoMod_eq_iff hT).2 ⟨⟨le_rfl, by linarith⟩, 1, by rw [one_smul, zero_add]⟩
      rw [h0, zero_div, div_self hT.ne', h.2.1 0 le_rfl, h.2.2.1 1 le_rfl]
    · rw [(toIcoMod_eq_iff hT).2 ⟨⟨ht.1, by linarith⟩, 0, by rw [zero_smul, add_zero]⟩]

/-- The straight segment, run at smooth speed. -/
theorem isSmoothPathIn_segment (h : segment ℝ x y ⊆ X) :
    IsSmoothPathIn X x y fun t => x + Real.smoothTransition t • (y - x) :=
  ⟨contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const),
    fun t ht => by simp [Real.smoothTransition.zero_of_nonpos ht],
    fun t ht => by simp [Real.smoothTransition.one_of_one_le ht],
    fun t => h (segment_eq_image' ℝ x y ▸
      ⟨_, ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩, rfl⟩)⟩

end SmoothPath

namespace AddCircle

open SmoothPath

variable {p : ℝ} {X : Set E} {Φ : E → AddCircle p}

/-- The increases along two paths one after the other add up. -/
theorem liftIncrease_join {x y z : E} {γ δ : ℝ → E} (h : IsSmoothPathIn X x y γ)
    (h' : IsSmoothPathIn X y z δ) (hΦ : ContinuousOn Φ X) :
    liftIncrease (fun t => Φ (γ (2 * t) + δ (2 * t - 1) - y)) 0 1 =
      liftIncrease (fun t => Φ (γ t)) 0 1 + liftIncrease (fun t => Φ (δ t)) 0 1 := by
  have hj := contDiff_join h h'
  obtain ⟨θ, hθ, hlift⟩ := exists_lift_uIcc (Φ := fun t => Φ (γ (2 * t) + δ (2 * t - 1) - y))
    (a := 0) (b := 1) (hΦ.comp hj.1.continuous.continuousOn fun t _ => hj.2.2.2 t)
  rw [liftIncrease_eq (c := 0) hθ fun t ht => by rw [hlift t ht, add_zero],
    liftIncrease_eq (Φ := fun t => Φ (γ t)) (c := 0) (θ := fun t => θ (t / 2))
      (hθ.comp (by fun_prop) fun t ht => ?_) fun t ht => ?_,
    liftIncrease_eq (Φ := fun t => Φ (δ t)) (c := 0) (θ := fun t => θ ((t + 1) / 2))
      (hθ.comp (by fun_prop) fun t ht => ?_) fun t ht => ?_]
  · norm_num
  all_goals rw [uIcc_of_le zero_le_one, mem_Icc] at ht
  all_goals try (rw [uIcc_of_le zero_le_one, mem_Icc]; constructor <;> linarith)
  · rw [hlift _ (by rw [uIcc_of_le zero_le_one, mem_Icc]; constructor <;> linarith), add_zero,
      show 2 * ((t + 1) / 2) = t + 1 by ring, h.2.2.1 (t + 1) (by linarith),
      add_sub_cancel_left, show t + 1 - 1 = t by ring]
  · rw [hlift _ (by rw [uIcc_of_le zero_le_one, mem_Icc]; constructor <;> linarith), add_zero,
      show 2 * (t / 2) = t by ring, h'.2.1 (t - 1) (by linarith), add_sub_cancel_right]

/-- The increase along the path run backwards is the negative of the increase. -/
theorem liftIncrease_reverse {x y : E} {γ : ℝ → E} (h : IsSmoothPathIn X x y γ)
    (hΦ : ContinuousOn Φ X) :
    liftIncrease (fun t => Φ (γ (1 - t))) 0 1 = -liftIncrease (fun t => Φ (γ t)) 0 1 := by
  obtain ⟨θ, hθ, hlift⟩ := exists_lift_uIcc (Φ := fun t => Φ (γ t)) (a := 0) (b := 1)
    (hΦ.comp h.1.continuous.continuousOn fun t _ => h.2.2.2 t)
  rw [liftIncrease_eq (Φ := fun t => Φ (γ t)) (c := 0) hθ fun t ht => by rw [hlift t ht, add_zero],
    liftIncrease_eq (Φ := fun t => Φ (γ (1 - t))) (c := 0) (θ := fun t => θ (1 - t))
      (hθ.comp (by fun_prop) fun t ht => ?_) fun t ht => ?_]
  · norm_num
  all_goals rw [uIcc_of_le zero_le_one, mem_Icc] at ht
  · rw [uIcc_of_le zero_le_one, mem_Icc]; constructor <;> linarith
  · rw [hlift _ (by rw [uIcc_of_le zero_le_one, mem_Icc]; constructor <;> linarith), add_zero]

/-- **Potentials.**  If `Φ` is continuous on `X`, near each point of `X` has a lift and can be
followed along smooth paths, and has no increase round smooth loops of period `2π` in `X`, then it
has a continuous real lift on `X`. -/
theorem exists_continuousOn_lift_of_smooth_loops (hΦ : ContinuousOn Φ X)
    (hloc : ∀ x ∈ X, ∃ (U : Set E) (θ : E → ℝ), U ∈ 𝓝[X] x ∧ x ∈ U ∧ ContinuousOn θ U ∧
      (∀ y ∈ U, (θ y : AddCircle p) = Φ y) ∧ U ⊆ X ∧ ∀ y ∈ U, ∃ γ, IsSmoothPathIn U x y γ)
    (hloop : ∀ g : ℝ → E, ContDiff ℝ ∞ g → Function.Periodic g (2 * Real.pi) → (∀ t, g t ∈ X) →
      liftIncrease (fun t => Φ (g t)) 0 (2 * Real.pi) = 0) :
    ∃ f : E → ℝ, ContinuousOn f X ∧ ∀ x ∈ X, (f x : AddCircle p) = Φ x := by
  classical
  let r : Setoid X := ⟨fun x y => ∃ γ, IsSmoothPathIn X (x : E) y γ,
    ⟨fun x => ⟨_, isSmoothPathIn_const x.2⟩, fun ⟨_, h⟩ => ⟨_, isSmoothPathIn_reverse h⟩,
      fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, contDiff_join h h'⟩⟩⟩
  let base : X → X := fun x => (Quotient.mk r x).out
  have hbase : ∀ x : X, ∃ γ, IsSmoothPathIn X (base x : E) x γ := fun x =>
    (Quotient.exact (Quotient.out_eq (Quotient.mk r x)) : r (base x) x)
  choose path hpath using hbase
  choose val hval using fun x : X => QuotientAddGroup.mk_surjective (Φ (x : E))
  let f₀ : X → ℝ := fun x => val (base x) + liftIncrease (fun t => Φ (path x t)) 0 1
  have hcl : ∀ {x : E} {γ : ℝ → E}, IsSmoothPathIn X x x γ →
      liftIncrease (fun t => Φ (γ t)) 0 1 = 0 := by
    intro x γ h
    obtain ⟨g, hg, hper, hmem, hgγ⟩ := exists_loop h Real.two_pi_pos
    obtain ⟨θ, hθ, hlift⟩ := exists_lift_uIcc (Φ := fun t => Φ (g t)) (a := 0) (b := 2 * Real.pi)
      (hΦ.comp hg.continuous.continuousOn fun t _ => hmem t)
    have h0 := hloop g hg hper hmem
    rw [liftIncrease_eq (Φ := fun t => Φ (g t)) (c := 0) hθ fun t ht => by
      rw [hlift t ht, add_zero]] at h0
    rw [liftIncrease_eq (Φ := fun t => Φ (γ t)) (c := 0) (θ := fun t => θ (2 * Real.pi * t))
        (hθ.comp (by fun_prop) fun t ht => ?_) fun t ht => ?_]
    · simpa using h0
    all_goals rw [uIcc_of_le zero_le_one, mem_Icc] at ht
    all_goals have hmem' : 2 * Real.pi * t ∈ Icc 0 (2 * Real.pi) :=
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    · rw [uIcc_of_le Real.two_pi_pos.le]; exact hmem'
    · rw [hlift _ (by rw [uIcc_of_le Real.two_pi_pos.le]; exact hmem'), add_zero, hgγ _ hmem',
        mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  refine ⟨fun x => if hx : x ∈ X then f₀ ⟨x, hx⟩ else 0, ?_, ?_⟩
  · intro x hx
    obtain ⟨U, θ, hU, hxU, hθ, hθΦ, hUX, hjoin⟩ := hloc x hx
    have key : ∀ y ∈ U, (if hy : y ∈ X then f₀ ⟨y, hy⟩ else 0) =
        f₀ ⟨x, hx⟩ + (θ y - θ x) := by
      intro y hy
      rw [dif_pos (hUX hy)]
      obtain ⟨γ, hγ⟩ := hjoin y hy
      have hγX : IsSmoothPathIn X x y γ := ⟨hγ.1, hγ.2.1, hγ.2.2.1, fun t => hUX (hγ.2.2.2 t)⟩
      have hr : r ⟨x, hx⟩ ⟨y, hUX hy⟩ := ⟨γ, hγX⟩
      have hb : base ⟨x, hx⟩ = base ⟨y, hUX hy⟩ := congrArg Quotient.out (Quotient.sound hr)
      have hi : liftIncrease (fun t => Φ (γ t)) 0 1 = θ y - θ x := by
        rw [liftIncrease_comp_eq (c := 0) hθ (fun z hz => by rw [hθΦ z hz, add_zero])
          hγ.1.continuous.continuousOn fun t _ => hγ.2.2.2 t, hγ.2.1 0 le_rfl, hγ.2.2.1 1 le_rfl]
      have hj := contDiff_join (hpath ⟨x, hx⟩) hγX
      have hy' := hpath ⟨y, hUX hy⟩
      rw [← hb] at hy'
      have h0 := hcl (contDiff_join hj (isSmoothPathIn_reverse hy'))
      rw [liftIncrease_join hj (isSmoothPathIn_reverse hy') hΦ, liftIncrease_reverse hy' hΦ,
        liftIncrease_join (hpath ⟨x, hx⟩) hγX hΦ] at h0
      simp only [f₀, ← hb]
      linarith
    have hc : ContinuousWithinAt (fun y => f₀ ⟨x, hx⟩ + (θ y - θ x)) X x :=
      continuousWithinAt_const.add (((hθ x hxU).mono_of_mem_nhdsWithin hU).sub
        continuousWithinAt_const)
    exact hc.congr_of_eventuallyEq (Filter.mem_of_superset hU key) (key x hxU)
  · intro x hx
    simp only [dif_pos hx, f₀, AddCircle.coe_add]
    have hp' := hpath ⟨x, hx⟩
    rw [coe_liftIncrease (Φ := fun t => Φ (path ⟨x, hx⟩ t))
      (hΦ.comp hp'.1.continuous.continuousOn fun t _ => hp'.2.2.2 t), hp'.2.1 0 le_rfl,
      hp'.2.2.1 1 le_rfl, hval, add_sub_cancel]

/-- **Potentials on an open set.**  A continuous circle-valued function on an open set without
increases round smooth loops has a continuous real lift there. -/
theorem exists_continuousOn_lift_of_isOpen [FiniteDimensional ℝ E] (hX : IsOpen X)
    (hΦ : ContinuousOn Φ X)
    (hloop : ∀ g : ℝ → E, ContDiff ℝ ∞ g → Function.Periodic g (2 * Real.pi) → (∀ t, g t ∈ X) →
      liftIncrease (fun t => Φ (g t)) 0 (2 * Real.pi) = 0) :
    ∃ f : E → ℝ, ContinuousOn f X ∧ ∀ x ∈ X, (f x : AddCircle p) = Φ x := by
  refine exists_continuousOn_lift_of_smooth_loops hΦ (fun x hx => ?_) hloop
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hX.mem_nhds hx)
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨θ, hθ, hθΦ⟩ := exists_continuousOn_lift_image (p := p) (b := fun y : E => y)
    (isCompact_closedBall x ε) (convex_closedBall x ε) ⟨x, Metric.mem_closedBall_self hε.le⟩
    continuousOn_id Function.injective_id.injOn (Ω := Φ) (by simpa using hΦ.mono hball)
  rw [image_id'] at hθ hθΦ
  refine ⟨_, θ, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x hε),
    Metric.mem_closedBall_self hε.le, hθ, hθΦ, hball, fun y hy => ⟨_, isSmoothPathIn_segment
      ((convex_closedBall x ε).segment_subset (Metric.mem_closedBall_self hε.le) hy)⟩⟩

end AddCircle
