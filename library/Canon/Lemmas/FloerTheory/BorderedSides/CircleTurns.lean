/-
Two parametrisations of one embedded circle with the same first point.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Turns between two parametrisations of a circle

Two injective parametrisations of one circle that start at the same point differ by a turn that
goes once round in one of the two senses, so the straight change from one turn to the other is a
homotopy of the loops inside the circle.

## Main results

* `FloerTheory.BorderedSides.exists_turn`: the turn.
-/

open Set Function Filter Topology
open scoped Real unitInterval

noncomputable section

namespace FloerTheory.BorderedSides

/-- An injective circle with the range and the first point of another one, run backwards, is the
other one along a turn which goes once round in one of the two senses. -/
theorem exists_turn {X : Type*} [TopologicalSpace X] [T2Space X] {L C : Circle → X}
    (hL : Continuous L) (hLi : Injective L) (hC : Continuous C) (hCi : Injective C)
    (hrange : range C ⊆ range L) (h1 : C 1 = L 1) :
    ∃ (g : ℝ → ℝ) (n : ℝ), |n| = 1 ∧ Continuous g ∧ g 0 = 0 ∧ g 1 = n ∧
      (∀ t ∈ Icc (0 : ℝ) 1, C (Circle.exp (-(2 * π * t))) = L (Circle.exp (2 * π * g t))) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, 0 < n * g t := by
  have hpi := Real.two_pi_pos
  choose h hh using fun u => hrange (mem_range_self u)
  have hLe : Topology.IsEmbedding L := (hL.isClosedEmbedding hLi).isEmbedding
  have hhc : Continuous h := hLe.continuous_iff.2 ((show L ∘ h = C from funext hh) ▸ hC)
  have hhi : Injective h := fun a b e => hCi (by rw [← hh a, ← hh b, e])
  have hh1 : h 1 = 1 := hLi ((hh 1).trans h1)
  -- the lift
  let γ : C(I, Circle) :=
    ⟨fun t => h (Circle.exp (-(2 * π * t))), hhc.comp (Circle.exp.continuous.comp
      ((continuous_const.mul continuous_subtype_val).neg))⟩
  have hγ0 : γ 0 = Circle.exp (0 : ℝ) := by simp [γ, hh1]
  set l := Circle.isCoveringMap_exp.liftPath γ 0 hγ0
  set g : ℝ → ℝ := fun t => IccExtend zero_le_one l t / (2 * π)
  have hgc : Continuous g := (l.continuous.comp continuous_projIcc).div_const _
  have hlift : ∀ t ∈ Icc (0 : ℝ) 1,
      Circle.exp (2 * π * g t) = h (Circle.exp (-(2 * π * t))) := fun t ht => by
    simp only [g, mul_div_cancel₀ _ hpi.ne', IccExtend_of_mem _ _ ht]
    exact congrFun (Circle.isCoveringMap_exp.liftPath_lifts γ 0 hγ0) ⟨t, ht⟩
  have hg0 : g 0 = 0 := by
    simp only [g, IccExtend_left]
    rw [show l ⟨0, _⟩ = 0 from Circle.isCoveringMap_exp.liftPath_zero γ 0 hγ0, zero_div]
  have hexp : ∀ {a b : ℝ}, Circle.exp (2 * π * a) = Circle.exp (2 * π * b) →
      ∃ m : ℤ, a = b + m := fun {a b} e => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
    refine ⟨m, mul_left_cancel₀ hpi.ne' ?_⟩
    rw [hm]
    ring
  -- the turn is one to one short of a full one
  have hinj : InjOn g (Ico 0 1) := fun a ha b hb e => by
    have h2 : Circle.exp (2 * π * (-a)) = Circle.exp (2 * π * (-b)) := by
      rw [mul_neg, mul_neg]
      exact hhi (by rw [← hlift a (Ico_subset_Icc_self ha), ← hlift b (Ico_subset_Icc_self hb), e])
    obtain ⟨m, hm⟩ := hexp h2
    have : m = 0 := by
      have h3 : ((-1 : ℤ) : ℝ) < (m : ℝ) ∧ (m : ℝ) < ((1 : ℤ) : ℝ) := by
        push_cast
        constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
      have h4 := Int.cast_lt.1 h3.1
      have h5 := Int.cast_lt.1 h3.2
      omega
    rw [this, Int.cast_zero] at hm
    linarith
  have hnot : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ m : ℤ, g t ≠ m := fun t ht m e => by
    have h2 : Circle.exp (-(2 * π * t)) = 1 := hhi <| by
      rw [← hlift t (Ioo_subset_Icc_self ht), hh1, e, Circle.exp_eq_one]
      exact ⟨m, by ring⟩
    obtain ⟨j, hj⟩ := hexp (a := -t) (b := 0) (by simpa using h2)
    have h3 : ((-1 : ℤ) : ℝ) < (j : ℝ) ∧ (j : ℝ) < ((0 : ℤ) : ℝ) := by
      push_cast
      constructor <;> linarith [ht.1, ht.2]
    have h4 := Int.cast_lt.1 h3.1
    have h5 := Int.cast_lt.1 h3.2
    omega
  have hlt : ∀ t ∈ Ioo (0 : ℝ) 1, |g t| < 1 := fun t ht => by
    by_contra hle
    have hm : (1 : ℝ) ∈ Icc |g 0| |g t| := ⟨by simp [hg0], not_lt.1 hle⟩
    obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc ht.1.le hgc.abs.continuousOn hm
    have hs0 : s ≠ 0 := fun e => by simp [e, hg0] at hs1
    have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.lt_of_ne' hs0, hs.2.trans_lt ht.2⟩
    rcases (abs_eq zero_le_one).1 hs1 with e | e
    · exact hnot s hs' 1 (by simpa using e)
    · exact hnot s hs' (-1) (by simpa using e)
  have hne : ∀ t ∈ Ioo (0 : ℝ) 1, g t ≠ 0 := fun t ht => by simpa using hnot t ht 0
  obtain ⟨m, hm⟩ : ∃ m : ℤ, g 1 = m := by
    have h2 := hlift 1 (right_mem_Icc.2 zero_le_one)
    have h3 : Circle.exp (-(2 * π * 1)) = 1 := by simp [mul_one]
    rw [h3, hh1] at h2
    obtain ⟨m, hm⟩ := hexp (b := 0) (by simpa using h2)
    exact ⟨m, by simpa using hm⟩
  have hle : |g 1| ≤ 1 := by
    refine le_of_tendsto ((hgc.abs.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))) ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht using (hlt t ht).le
  -- it does not come back to the start
  have hhalf : g (1 / 2) ≠ 0 := hne _ ⟨by norm_num, by norm_num⟩
  have h10 : g 1 ≠ 0 := fun e => by
    set a := g (1 / 2)
    have hin : ∀ x : ℝ, x = 0 → a / 2 ∈ uIcc x a := fun x hx => by
      rw [hx, mem_uIcc]
      rcases le_total 0 a with h' | h'
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    obtain ⟨s, hs, hsv⟩ := intermediate_value_uIcc hgc.continuousOn (hin _ hg0)
    obtain ⟨t, ht, htv⟩ := intermediate_value_uIcc hgc.continuousOn (hin _ e)
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
    rw [uIcc_of_ge (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
    have hs0 : s ≠ 1 / 2 := fun e' => hhalf (by subst e'; linarith [show a = a / 2 from hsv])
    have ht1 : t ≠ 1 := fun e' => hhalf (by subst e'; linarith [show g 1 = a / 2 from htv])
    have := hinj ⟨hs.1, hs.2.trans_lt (by norm_num)⟩
      ⟨le_trans (by norm_num) ht.1, ht.2.lt_of_ne ht1⟩ (hsv.trans htv.symm)
    exact hs0 (le_antisymm hs.2 (this ▸ ht.1))
  have habs : |g 1| = 1 := by
    rw [hm] at hle h10 ⊢
    have h2 : |m| ≤ 1 := by exact_mod_cast hle
    have h3 : m ≠ 0 := fun e => h10 (by simp [e])
    have h4 : |m| = 1 := le_antisymm h2 (Int.one_le_abs h3)
    exact_mod_cast h4
  refine ⟨g, g 1, habs, hgc, hg0, rfl, fun t ht => by rw [hlift t ht, hh], fun t ht => ?_⟩
  by_contra hle'
  have h2 : (0 : ℝ) ∈ Icc (g 1 * g t) (g 1 * g 1) := ⟨not_lt.1 hle', mul_self_nonneg _⟩
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc ht.2.le
    (continuous_const.mul hgc).continuousOn h2
  rcases mul_eq_zero.1 hu0 with e | e
  · exact h10 e
  · rcases hu.2.eq_or_lt with rfl | hu1
    · exact h10 e
    · exact hne u ⟨ht.1.trans_le hu.1, hu1⟩ e

end FloerTheory.BorderedSides

end
