/-
The turns of a path about the origin, and their changes in a family of paths.
-/
import Canon.Lemmas.ContinuousLog.SignedZeros

/-!
# Turns of a path about the origin

A path in the plane without the origin has a continuous argument; the change of the argument,
divided by `2π` and rounded down, is its number of turns.  In a family of paths with fixed ends the
number of turns only changes when a path passes the origin, and then by the sign of the passage.

## Main definitions

* `SymplecticKhovanov.turns γ`: the turns of `γ` on the unit interval.

## Main results

* `SymplecticKhovanov.turns_sub_turns`: the change of the turns is the signed number of zeros.
-/

open Set Complex ContinuousLog
open scoped Real ComplexConjugate

noncomputable section

namespace SymplecticKhovanov

/-- On the interval from `a` to `b` the function `γ` has a continuous logarithm that changes by
`w`. -/
def HasLogChange (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ) : Prop :=
  ∃ φ : ℝ → ℂ, ContinuousOn φ (Icc a b) ∧ (∀ t ∈ Icc a b, γ t = exp (φ t)) ∧ φ b - φ a = w

theorem HasLogChange.mul {γ δ : ℝ → ℂ} {a b : ℝ} {v w : ℂ} (hγ : HasLogChange γ a b v)
    (hδ : HasLogChange δ a b w) : HasLogChange (fun t => γ t * δ t) a b (v + w) := by
  obtain ⟨φ, hφ, hφγ, rfl⟩ := hγ
  obtain ⟨ψ, hψ, hψδ, rfl⟩ := hδ
  exact ⟨fun t => φ t + ψ t, hφ.add hψ, fun t ht => by
    simp only [hφγ t ht, hψδ t ht, Complex.exp_add], by ring⟩

theorem HasLogChange.inv {γ : ℝ → ℂ} {a b : ℝ} {w : ℂ} (hγ : HasLogChange γ a b w) :
    HasLogChange (fun t => (γ t)⁻¹) a b (-w) := by
  obtain ⟨φ, hφ, hφγ, rfl⟩ := hγ
  exact ⟨fun t => -φ t, hφ.neg, fun t ht => by simp only [hφγ t ht, Complex.exp_neg], by ring⟩

theorem HasLogChange.congr {γ δ : ℝ → ℂ} {a b : ℝ} {w : ℂ} (hγ : HasLogChange γ a b w)
    (h : ∀ t ∈ Icc a b, δ t = γ t) : HasLogChange δ a b w := by
  obtain ⟨φ, hφ, hφγ, hw⟩ := hγ
  exact ⟨φ, hφ, fun t ht => (h t ht).trans (hφγ t ht), hw⟩

theorem HasLogChange.unique {γ : ℝ → ℂ} {a b : ℝ} {v w : ℂ} (hab : a ≤ b)
    (hv : HasLogChange γ a b v) (hw : HasLogChange γ a b w) : v = w := by
  obtain ⟨φ, hφ, hφγ, rfl⟩ := hv
  obtain ⟨ψ, hψ, hψγ, rfl⟩ := hw
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq isPreconnected_Icc hφ hψ
    (fun t ht => (hφγ t ht).symm.trans (hψγ t ht)) (left_mem_Icc.2 hab)
  rw [hn a (left_mem_Icc.2 hab), hn b (right_mem_Icc.2 hab)]
  ring

/-- The number of turns about the origin of the path `γ` on the unit interval: the change of its
argument, divided by `2π` and rounded down. -/
def turns (γ : ℝ → ℂ) : ℤ :=
  ⌊(Classical.epsilon (HasLogChange γ 0 1)).im / (2 * π)⌋

theorem HasLogChange.turns_eq {γ : ℝ → ℂ} {w : ℂ} (h : HasLogChange γ 0 1 w) :
    turns γ = ⌊w.im / (2 * π)⌋ := by
  rw [turns, (Classical.epsilon_spec ⟨w, h⟩ : HasLogChange γ 0 1 _).unique zero_le_one h]

/-- A continuous logarithm of `h` on the sides of the rectangle over `[a, b]` of height one changes
by `w` around it, when each side has its own. -/
def HasTurning (h : ℂ → ℂ) (a b : ℝ) (w : ℂ) : Prop :=
  ∃ r l u d : ℂ, HasLogChange (fun y => h (b + y * I)) 0 1 r ∧
    HasLogChange (fun y => h (a + y * I)) 0 1 l ∧ HasLogChange (fun x => h (x + I)) a b u ∧
    HasLogChange (fun x => h x) a b d ∧ r - l - u + d = w

variable {a b : ℝ} {g h : ℂ → ℂ} {v w z : ℂ}

theorem HasTurning.mul (hg : HasTurning g a b v) (hh : HasTurning h a b w) :
    HasTurning (fun p => g p * h p) a b (v + w) := by
  obtain ⟨r, l, u, d, hr, hl, hu, hd, rfl⟩ := hg
  obtain ⟨r', l', u', d', hr', hl', hu', hd', rfl⟩ := hh
  exact ⟨_, _, _, _, hr.mul hr', hl.mul hl', hu.mul hu', hd.mul hd', by ring⟩

theorem HasTurning.inv (hg : HasTurning g a b v) : HasTurning (fun p => (g p)⁻¹) a b (-v) := by
  obtain ⟨r, l, u, d, hr, hl, hu, hd, rfl⟩ := hg
  exact ⟨_, _, _, _, hr.inv, hl.inv, hu.inv, hd.inv, by ring⟩

/-- The sides of the rectangle over `[a, b]` of height one. -/
def rectangleSides (a b : ℝ) : Set ℂ :=
  {p | p ∈ Icc a b ×ℂ Icc 0 1 ∧ (p.re = a ∨ p.re = b ∨ p.im = 0 ∨ p.im = 1)}

theorem HasTurning.congr (hab : a ≤ b) (hg : HasTurning g a b v)
    (hgh : ∀ p ∈ rectangleSides a b, h p = g p) : HasTurning h a b v := by
  obtain ⟨r, l, u, d, hr, hl, hu, hd, rfl⟩ := hg
  refine ⟨r, l, u, d, hr.congr fun t ht => hgh _ ⟨?_, ?_⟩, hl.congr fun t ht => hgh _ ⟨?_, ?_⟩,
    hu.congr fun t ht => hgh _ ⟨?_, ?_⟩, hd.congr fun t ht => hgh _ ⟨?_, ?_⟩, rfl⟩ <;>
  simp [mem_reProdIm, hab, ht.1, ht.2]

theorem hasTurning_zero (hab : a ≤ b) (hg : HasLogOn g (rectangleSides a b)) :
    HasTurning g a b 0 := by
  obtain ⟨φ, hφ, hφg⟩ := hg
  have hc : ∀ c : ℂ, Continuous fun y : ℝ => c + y * I := fun c => by fun_prop
  have hc' : ∀ c : ℂ, Continuous fun x : ℝ => (x : ℂ) + c := fun c => by fun_prop
  have hr : MapsTo (fun y : ℝ => (b : ℂ) + y * I) (Icc 0 1) (rectangleSides a b) := fun t ht => by
    simp [rectangleSides, mem_reProdIm, hab, ht.1, ht.2]
  have hl : MapsTo (fun y : ℝ => (a : ℂ) + y * I) (Icc 0 1) (rectangleSides a b) := fun t ht => by
    simp [rectangleSides, mem_reProdIm, hab, ht.1, ht.2]
  have hu : MapsTo (fun x : ℝ => (x : ℂ) + I) (Icc a b) (rectangleSides a b) := fun t ht => by
    simp [rectangleSides, mem_reProdIm, ht.1, ht.2]
  have hd : MapsTo (fun x : ℝ => (x : ℂ)) (Icc a b) (rectangleSides a b) := fun t ht => by
    simp [rectangleSides, mem_reProdIm, ht.1, ht.2]
  refine ⟨_, _, _, _, ⟨_, hφ.comp (hc b).continuousOn hr, fun t ht => hφg _ (hr ht), rfl⟩,
    ⟨_, hφ.comp (hc a).continuousOn hl, fun t ht => hφg _ (hl ht), rfl⟩,
    ⟨_, hφ.comp (hc' I).continuousOn hu, fun t ht => hφg _ (hu ht), rfl⟩,
    ⟨_, hφ.comp continuous_ofReal.continuousOn hd, fun t ht => hφg _ (hd ht), rfl⟩, ?_⟩
  simp
  ring

/-- In the first quadrant a quarter turn to the right changes the logarithm by `π i / 2`. -/
theorem log_sub_log_neg_I_mul {q : ℂ} (hr : 0 < q.re) (hi : 0 < q.im) :
    log q - log (-I * q) = π / 2 * I := by
  have hq : q ≠ 0 := fun h => by simp [h] at hr
  have h₁ := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hr)
  have h₂ := Complex.arg_nonneg_iff.2 hi.le
  rw [Complex.log_mul (by simp) hq, Complex.log_neg_I]
  · ring
  · rw [Complex.arg_neg_I]
    exact ⟨by linarith [Real.pi_pos], by linarith [(abs_lt.1 h₁).2, Real.pi_pos]⟩

/-- The rectangle goes once round an inner point. -/
theorem hasTurning_sub (hz : z ∈ Ioo a b ×ℂ Ioo 0 1) :
    HasTurning (fun p => p - z) a b (2 * π * I) := by
  obtain ⟨⟨ha, hb⟩, h0, h1⟩ := hz
  have side : ∀ {f : ℝ → ℂ} {c d : ℝ} (k : ℂ), k ≠ 0 → Continuous f →
      (∀ t ∈ Icc c d, 0 < (k * f t).re) →
      HasLogChange f c d (log (k * f d) - log (k * f c)) := fun k hk hf hk' =>
    ⟨fun t => log (k * _) - log k, ((continuous_const.mul hf).continuousOn.clog fun t ht =>
      Or.inl (hk' t ht)).sub continuousOn_const, fun t ht => by
        have hne : k * _ ≠ 0 := fun h => (hk' t ht).ne' (by rw [h, zero_re])
        rw [Complex.exp_sub, exp_log hne, exp_log hk, mul_div_cancel_left₀ _ hk], by ring⟩
  refine ⟨_, _, _, _, side 1 one_ne_zero (by fun_prop) fun t ht => ?_,
    side (-1) (by simp) (by fun_prop) fun t ht => ?_,
    side (-I) (by simp) (by fun_prop) fun t ht => ?_,
    side I I_ne_zero (by fun_prop) fun t ht => ?_, ?_⟩
  · simpa using hb
  · simpa using ha
  · simpa using h1
  · simpa using h0
  · have q₁ := log_sub_log_neg_I_mul (q := b + I - z) (by simpa using hb) (by simpa using h1)
    have q₂ := log_sub_log_neg_I_mul (q := -I * (a + I - z)) (by simpa using h1) (by simpa using ha)
    have q₃ := log_sub_log_neg_I_mul (q := -(a - z)) (by simpa using ha) (by simpa using h0)
    have q₄ := log_sub_log_neg_I_mul (q := I * (b - z)) (by simpa using h0) (by simpa using hb)
    rw [← mul_assoc, neg_mul_neg, I_mul_I, neg_one_mul] at q₂
    rw [neg_mul_neg] at q₃
    rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul] at q₄
    simp only [ofReal_one, ofReal_zero, one_mul, zero_mul, add_zero, neg_one_mul]
    linear_combination q₁ + q₂ + q₃ + q₄

/-- A real linear isomorphism turns once round an inner point, by its sign. -/
theorem hasTurning_differential (hz : z ∈ Ioo a b ×ℂ Ioo 0 1) {L : ℂ →L[ℝ] ℂ}
    (hL : planeDet L ≠ 0) :
    HasTurning (fun p => L (p - z)) a b (orientationSign L * (2 * π * I)) := by
  have hab : a ≤ b := hz.1.1.le.trans hz.1.2.le
  have hq : ∀ p ∈ rectangleSides a b, p - z ≠ 0 := by
    rintro p ⟨-, h⟩ hp
    obtain rfl := sub_eq_zero.1 hp
    obtain ⟨⟨ha, hb⟩, h0, h1⟩ := hz
    rcases h with h | h | h | h
    exacts [ha.ne' h, hb.ne h, h0.ne' h, h1.ne h]
  have hq' : ∀ p ∈ rectangleSides a b, conj (p - z) ≠ 0 := fun p hp => (map_ne_zero _).2 (hq p hp)
  have hc : Continuous fun p : ℂ => conj (p - z) :=
    Complex.continuous_conj.comp (continuous_id.sub continuous_const)
  have hs : Continuous fun p : ℂ => p - z := by fun_prop
  rcases lt_or_gt_of_ne hL with hneg | hpos
  · have hlt : ‖linearPart L‖ < ‖antiPart L‖ := by
      rw [planeDet_eq] at hneg
      nlinarith [norm_nonneg (linearPart L), norm_nonneg (antiPart L)]
    have hb : antiPart L ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hlt)
    have hu : HasLogOn (fun p => 1 + linearPart L / antiPart L * ((p - z) / conj (p - z)))
        (rectangleSides a b) :=
      hasLogOn_one_add (continuousOn_const.mul (hs.continuousOn.div hc.continuousOn hq'))
        fun p hp => by
          rw [norm_mul, norm_div, norm_div, Complex.norm_conj,
            div_self (norm_ne_zero_iff.2 (hq p hp)), mul_one, div_lt_one (norm_pos_iff.2 hb)]
          exact hlt
    have hn : HasLogOn (fun p => (p - z) * conj (p - z)) (rectangleSides a b) := by
      refine ⟨fun p => (Real.log (‖p - z‖ ^ 2) : ℂ), continuous_ofReal.comp_continuousOn
        ((hs.norm.pow 2).continuousOn.log fun p hp => ?_), fun p hp => ?_⟩
      · exact pow_ne_zero 2 (norm_ne_zero_iff.2 (hq p hp))
      · rw [← ofReal_exp, Real.exp_log (by have := norm_pos_iff.2 (hq p hp); positivity)]
        simpa using Complex.mul_conj' (p - z)
    refine cast ?_ (((hasTurning_zero hab (((hasLogOn_const hb _).mul hu).mul hn)).mul
      (hasTurning_sub hz).inv).congr hab (h := fun p => L (p - z)) fun p hp => ?_)
    · rw [orientationSign, sign_neg hneg]
      simp
    · have h1 := hq p hp
      have h2 := hq' p hp
      rw [apply_eq]
      field_simp
      ring
  · have hlt : ‖antiPart L‖ < ‖linearPart L‖ := by
      rw [planeDet_eq] at hpos
      nlinarith [norm_nonneg (linearPart L), norm_nonneg (antiPart L)]
    have ha : linearPart L ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hlt)
    have hu : HasLogOn (fun p => 1 + antiPart L / linearPart L * (conj (p - z) / (p - z)))
        (rectangleSides a b) :=
      hasLogOn_one_add (continuousOn_const.mul (hc.continuousOn.div hs.continuousOn hq))
        fun p hp => by
          rw [norm_mul, norm_div, norm_div, Complex.norm_conj,
            div_self (norm_ne_zero_iff.2 (hq p hp)), mul_one, div_lt_one (norm_pos_iff.2 ha)]
          exact hlt
    refine cast ?_ (((hasTurning_zero hab ((hasLogOn_const ha _).mul hu)).mul
      (hasTurning_sub hz)).congr hab (h := fun p => L (p - z)) fun p hp => ?_)
    · rw [orientationSign, sign_pos hpos]
      simp
    · have h1 := hq p hp
      rw [apply_eq]
      field_simp

theorem hasTurning_prod (hab : a ≤ b) (Z : Finset ℂ) {f : ℂ → ℂ → ℂ} {n : ℂ → ℂ}
    (hf : ∀ z ∈ Z, HasTurning (f z) a b (n z)) :
    HasTurning (fun p => ∏ z ∈ Z, f z p) a b (∑ z ∈ Z, n z) := by
  classical
  induction Z using Finset.induction_on with
  | empty => simpa using hasTurning_zero hab (hasLogOn_const one_ne_zero _)
  | insert z Z hz ih =>
    simp only [Finset.prod_insert hz, Finset.sum_insert hz]
    exact (hf z (Finset.mem_insert_self z Z)).mul
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

/-- **Turns in a family.**  Let the paths `t ↦ f (s + t i)`, for `s` from `a` to `b`, have the same
ends, and let `f` have finitely many zeros, none at `a` and `b`, with invertible differentials.
Then the turns of the last path are those of the first one and the signed number of zeros. -/
theorem turns_sub_turns {f : ℂ → ℂ} {p q : ℂ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b ×ℂ Icc 0 1)) (hp : ∀ s ∈ Icc a b, f s = p)
    (hq : ∀ s ∈ Icc a b, f (s + I) = q) (Z : Finset ℂ) (hZ : ∀ z ∈ Z, z ∈ Ioo a b ×ℂ Ioo 0 1)
    (hfZ : ∀ z ∈ Icc a b ×ℂ Icc 0 1, f z = 0 → z ∈ Z) (L : ℂ → ℂ →L[ℝ] ℂ)
    (hL : ∀ z ∈ Z, f z = 0 ∧ HasFDerivAt f (L z) z ∧ planeDet (L z) ≠ 0) :
    turns (fun t => f (b + t * I)) - turns (fun t => f (a + t * I)) =
      ∑ z ∈ Z, orientationSign (L z) := by
  obtain ⟨g, hg, hg0, hfg⟩ := exists_eq_prod_mul hf Z hfZ L hL
  have hconv : Convex ℝ (Icc a b ×ℂ Icc 0 1) := ((convex_Icc a b).linear_preimage reLm).inter
    ((convex_Icc 0 1).linear_preimage imLm)
  have hsub : rectangleSides a b ⊆ Icc a b ×ℂ Icc 0 1 := fun p hp => hp.1
  obtain ⟨r, l, u, d, hr, hl, hu, hd, hw⟩ := ((hasTurning_prod hab Z fun z hz =>
    hasTurning_differential (hZ z hz) (hL z hz).2.2).mul (hasTurning_zero hab
      ((hasLogOn_of_isCompact_convex (isCompact_Icc.reProdIm isCompact_Icc) hconv hg hg0).mono
        hsub))).congr hab fun z hz => hfg z (hsub hz)
  have hconst : ∀ {γ : ℝ → ℂ} {c w : ℂ}, (∀ s ∈ Icc a b, γ s = c) → HasLogChange γ a b w →
      w = 0 := by
    rintro γ c w hγ ⟨φ, hφ, hφγ, hw⟩
    have hc : c ≠ 0 := by
      rw [← hγ a (left_mem_Icc.2 hab), hφγ a (left_mem_Icc.2 hab)]
      exact exp_ne_zero _
    exact HasLogChange.unique hab ⟨φ, hφ, hφγ, hw⟩ ⟨fun _ => log c, continuousOn_const,
      fun t ht => (hγ t ht).trans (exp_log hc).symm, sub_self _⟩
  rw [hconst hq hu, hconst hp hd, sub_zero, add_zero, add_zero, ← Finset.sum_mul] at hw
  rw [hr.turns_eq, hl.turns_eq, sub_eq_iff_eq_add, ← Int.floor_intCast_add]
  congr 1
  rw [sub_eq_iff_eq_add.1 hw]
  have : ((∑ z ∈ Z, (orientationSign (L z) : ℂ)) * (2 * π * I)).im =
      (∑ z ∈ Z, orientationSign (L z) : ℤ) * (2 * π) := by
    rw [← Int.cast_sum, ← ofReal_intCast, ← mul_assoc, mul_I_im]
    norm_cast
  rw [add_im, this, add_div, mul_div_cancel_right₀ _ (by positivity)]

end SymplecticKhovanov
