/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.TwistingLifts

/-!
# Transport of frames along paths

Frames of a twisting along a path over one point differ from the frame at its start by unitary
operators that are unique up to scalars.  There is a choice of them which depends only on the path
and continuously on parameters, if these are in effect compact: in small steps, each with a
positive diagonal coefficient at a fixed vector.

## Main results

* `KTheory.CompactOperatorBundle.exists_transport`: the transport.
-/

noncomputable section

open Filter Set Topology

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

/-- The diagonal coefficient of the unitary operator at the vector `e` is positive. -/
def IsPositiveAt (e : H) (w : unitary (H →L[ℂ] H)) : Prop :=
  ∃ r : ℝ, 0 < r ∧ inner ℂ e ((w : H →L[ℂ] H) e) = (r : ℂ)

omit [Nontrivial H] in
/-- The phase of the diagonal coefficient of a multiple of a positive operator. -/
theorem IsPositiveAt.toCircle_eq {e : H} {w u : unitary (H →L[ℂ] H)} (hw : IsPositiveAt e w)
    {θ : UnitAddCircle} (h : u = phase θ * w) :
    (AddCircle.toCircle θ : ℂ) =
      inner ℂ e ((u : H →L[ℂ] H) e) / ‖inner ℂ e ((u : H →L[ℂ] H) e)‖ := by
  obtain ⟨r, hr, h0⟩ := hw
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have h1 : inner ℂ e ((u : H →L[ℂ] H) e) = (AddCircle.toCircle θ : ℂ) * r := by
    rw [h, coe_phase_mul, smul_apply, inner_smul_right, h0]
  rw [h1, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
    mul_div_cancel_right₀ _ hr']

/-- Two positive operators that move a frame alike are equal. -/
theorem eq_of_act_eq_of_isPositiveAt {e : H} {p : P} {u w : unitary (H →L[ℂ] H)}
    (hu : IsPositiveAt e u) (hw : IsPositiveAt e w) (h : τ.act p u = τ.act p w) : u = w := by
  obtain ⟨θ, hθ⟩ := τ.exists_phase_of_act_eq h
  have h1 := hw.toCircle_eq hθ
  rw [← hu.toCircle_eq (θ := 0) (by rw [phase_zero, one_mul])] at h1
  rw [hθ, AddCircle.injective_toCircle one_ne_zero (Subtype.ext h1), phase_zero, one_mul]

/-- The positive operators between two continuous families of frames are strongly continuous. -/
theorem isStrongOn_of_isPositiveAt {Y : Type*} [TopologicalSpace Y] {f g : Y → P}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ y, τ.proj (f y) = τ.proj (g y)) {e : H}
    {w : Y → unitary (H →L[ℂ] H)} {s : Set Y} (hw : ∀ y ∈ s, IsPositiveAt e (w y))
    (hfg : ∀ y ∈ s, τ.act (g y) (w y) = f y) : IsStrongOn w s := by
  intro v y hy
  obtain ⟨O, hO, hyO, -, u, hu, hug⟩ := τ.exists_act_lift_near isOpen_univ hf.continuousOn
    hg.continuousOn (fun y _ => h y) (mem_univ y)
  have hex : ∀ y, ∃ θ, y ∈ s ∩ O → u y = phase θ * w y := fun y => by
    by_cases hy : y ∈ s ∩ O
    · exact (τ.exists_phase_of_act_eq ((hug y hy.2).trans (hfg y hy.1).symm)).imp fun θ h _ => h
    · exact ⟨0, fun h => absurd h hy⟩
  choose θ hθ using hex
  have hu' : IsStrongOn u (s ∩ O) := hu.mono inter_subset_right
  have hne : ∀ y ∈ s ∩ O, (‖inner ℂ e ((u y : H →L[ℂ] H) e)‖ : ℂ) ≠ 0 := fun y hy h => by
    have h1 := (hw y hy.1).toCircle_eq (hθ y hy)
    rw [h, div_zero] at h1
    exact Circle.coe_ne_zero _ h1
  have hθc : ContinuousOn θ (s ∩ O) := continuousOn_of_toCircle <|
    (ContinuousOn.div (continuousOn_const.inner (hu' e))
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.inner (hu' e)).norm)
      hne).congr fun y hy => (hw y hy.1).toCircle_eq (hθ y hy)
  refine (continuousWithinAt_inter (hO.mem_nhds hyO)).1 ?_
  refine ((hu'.phase_mul hθc.neg).congr fun y hy => ?_) v y ⟨hy, hyO⟩
  rw [hθ y hy, ← mul_assoc, ← phase_add, Pi.neg_apply, neg_add_cancel, phase_zero, one_mul]

omit [Nontrivial H] in
/-- An operator with a diagonal coefficient that is not zero has a positive multiple. -/
theorem exists_isPositiveAt {e : H} {u : unitary (H →L[ℂ] H)}
    (h : inner ℂ e ((u : H →L[ℂ] H) e) ≠ 0) : ∃ θ, IsPositiveAt e (phase θ * u) := by
  set c : ℂ := inner ℂ e ((u : H →L[ℂ] H) e)
  have hc : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 h
  obtain ⟨θ, hθ⟩ := exists_toCircle_eq (z := (starRingEnd ℂ) c / ‖c‖) (by
    rw [norm_div, Complex.norm_conj, Complex.norm_real, norm_norm, div_self hc])
  refine ⟨θ, ‖c‖, norm_pos_iff.2 h, ?_⟩
  rw [coe_phase_mul, smul_apply, inner_smul_right, hθ, div_mul_eq_mul_div, Complex.conj_mul', sq,
    mul_div_assoc, div_self (Complex.ofReal_ne_zero.2 hc), mul_one]

/-- **Near frames differ by positive operators**, uniformly over compact sets. -/
theorem exists_forall_isPositiveAt {Z : Type*} [TopologicalSpace Z] {p : Z → ℝ → P}
    (hp : Continuous fun q : Z × ℝ => p q.1 q.2) (hproj : ∀ z t, τ.proj (p z t) = τ.proj (p z 0))
    {K : Set Z} (hK : IsCompact K) {e : H} (he : ‖e‖ = 1) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ w, IsPositiveAt e w ∧ τ.act (p z t) w = p z (t + δ) := by
  have h := (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ)) (P := fun δ q => ∃ w, IsPositiveAt e w ∧ τ.act (p q.1 q.2) w = p q.1 (q.2 + δ))
    fun q hq => ?_
  · exact h.mono fun δ hδ z hz t ht => hδ (z, t) ⟨hz, ht⟩
  let f : ℝ × (Z × ℝ) → P := fun y => p y.2.1 (y.2.2 + y.1)
  let g : ℝ × (Z × ℝ) → P := fun y => p y.2.1 y.2.2
  have hf : Continuous f := hp.comp <| (continuous_fst.comp continuous_snd).prodMk <|
    (continuous_snd.comp continuous_snd).add continuous_fst
  have hg : Continuous g := hp.comp continuous_snd
  obtain ⟨O, hO, hyO, -, u, hu, hug⟩ := τ.exists_act_lift_near isOpen_univ hf.continuousOn
    hg.continuousOn (fun y _ => (hproj _ _).trans (hproj _ _).symm) (mem_univ (0, q))
  obtain ⟨θ, hθ⟩ := τ.exists_phase_of_act_eq (p := g (0, q)) (u := u (0, q)) (w := 1) (by
    rw [hug _ hyO, τ.act_one]
    exact congrArg _ (add_zero _))
  have hne : inner ℂ e ((u (0, q) : H →L[ℂ] H) e) ≠ 0 := by
    have h := inner_phase_mul_apply θ (1 : unitary (H →L[ℂ] H)) he
    rw [← hθ] at h
    exact h.trans_ne (Circle.coe_ne_zero _)
  filter_upwards [((continuousOn_const.inner (hu e)).continuousAt
    (hO.mem_nhds hyO)).eventually_ne hne, hO.mem_nhds hyO] with y hy hy'
  obtain ⟨θ, hθ⟩ := exists_isPositiveAt hy
  exact ⟨_, hθ, by rw [τ.act_phase_mul]; exact hug y hy'⟩

/-- **Transport of frames.**  Frames along paths over one point differ from the frames at the start
by unitary operators which depend only on the path, and continuously on parameters. -/
theorem exists_transport {Z : Type*} [TopologicalSpace Z] {p : Z → ℝ → P}
    (hp : Continuous fun q : Z × ℝ => p q.1 q.2) (hproj : ∀ z t, τ.proj (p z t) = τ.proj (p z 0))
    {K : Set Z} (hK : IsCompact K) (hKp : ∀ z, ∃ z' ∈ K, p z' = p z) :
    ∃ T : (ℝ → P) → ℝ → unitary (H →L[ℂ] H),
      IsStrongOn (fun q : Z × ℝ => T (p q.1) q.2) (univ ×ˢ Icc 0 1) ∧ (∀ z, T (p z) 0 = 1) ∧
      ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, τ.act (p z 0) (T (p z) t) = p z t := by
  classical
  obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
  obtain ⟨ε, hε, hnear⟩ :=
    Metric.eventually_nhds_iff.1 (τ.exists_forall_isPositiveAt hp hproj hK he)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hn0 : (0 : ℝ) < n := (one_div_pos.2 hε).trans hn
  let W : P → P → unitary (H →L[ℂ] H) := fun a b =>
    if h : ∃ w, IsPositiveAt e w ∧ τ.act a w = b then h.choose else 1
  have hW : ∀ {a b}, (∃ w, IsPositiveAt e w ∧ τ.act a w = b) →
      IsPositiveAt e (W a b) ∧ τ.act a (W a b) = b := fun h => by
    simp only [W, dif_pos h]
    exact h.choose_spec
  have hstep : ∀ k < n, ∀ z, ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ w, IsPositiveAt e w ∧ τ.act (p z (k * t / n)) w = p z ((k + 1 : ℕ) * t / n) := by
    intro k hk z t ht
    obtain ⟨z', hz', hpz⟩ := hKp z
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk.le
    obtain ⟨w, hw, hwp⟩ := hnear (y := t / n) (by
      rw [dist_zero_right, norm_div, Real.norm_natCast, Real.norm_of_nonneg ht.1]
      exact (div_le_div_of_nonneg_right ht.2 hn0.le).trans_lt ((one_div_lt hε hn0).1 hn)) z' hz'
      (k * t / n) ⟨by have := ht.1; positivity,
        (div_le_one hn0).2 ((mul_le_of_le_one_right (Nat.cast_nonneg k) ht.2).trans hkn)⟩
    refine ⟨w, hw, ?_⟩
    rw [← hpz, hwp, ← add_div, Nat.cast_succ, add_one_mul]
  suffices h : ∀ k ≤ n, ∃ T : (ℝ → P) → ℝ → unitary (H →L[ℂ] H),
      IsStrongOn (fun q : Z × ℝ => T (p q.1) q.2) (univ ×ˢ Icc 0 1) ∧ (∀ z, T (p z) 0 = 1) ∧
      ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, τ.act (p z 0) (T (p z) t) = p z (k * t / n) by
    obtain ⟨T, hT, hT0, hTp⟩ := h n le_rfl
    exact ⟨T, hT, hT0, fun z t ht => by rw [hTp z t ht, mul_div_cancel_left₀ _ hn0.ne']⟩
  intro k
  induction k with
  | zero =>
    refine fun _ => ⟨fun _ _ => 1, isStrongOn_const 1 _, fun _ => rfl, fun z t _ => ?_⟩
    rw [τ.act_one, Nat.cast_zero, zero_mul, zero_div]
  | succ k ih =>
    intro hk
    obtain ⟨T, hT, hT0, hTp⟩ := ih (by omega)
    refine ⟨fun γ t => T γ t * W (γ (k * t / n)) (γ ((k + 1 : ℕ) * t / n)), ?_, fun z => ?_,
      fun z t ht => ?_⟩
    · have hc : ∀ j : ℕ, Continuous fun q : Z × ℝ => p q.1 (j * q.2 / n) := fun j =>
        hp.comp (continuous_fst.prodMk ((continuous_const.mul continuous_snd).div_const _))
      exact hT.mul (τ.isStrongOn_of_isPositiveAt (hc (k + 1)) (hc k)
        (fun q => (hproj _ _).trans (hproj _ _).symm) (fun q hq => (hW (hstep k hk q.1 q.2 hq.2)).1)
        fun q hq => (hW (hstep k hk q.1 q.2 hq.2)).2)
    · have h := hW (hstep k hk z 0 (by simp))
      have h1 : W (p z (k * 0 / n)) (p z ((k + 1 : ℕ) * 0 / n)) = 1 :=
        τ.eq_of_act_eq_of_isPositiveAt h.1
          ⟨1, one_pos, by simp [he]⟩ (by rw [h.2, τ.act_one, mul_zero, mul_zero])
      exact (congrArg₂ (· * ·) (hT0 z) h1).trans (one_mul 1)
    · rw [← τ.act_mul, hTp z t ht]
      exact (hW (hstep k hk z t ht)).2

end KTheory.CompactOperatorBundle
