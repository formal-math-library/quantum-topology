/-
Switching the crossing of a curve winding twice around the first axis.
-/
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Double

/-!
# The switch of the closed curve winding twice

The two closed curves winding twice differ by `z` times the square of the first axis.

## Main results

* `Homfly.TorusLoop.element_double_sub`.
-/

noncomputable section

namespace Homfly.TorusLoop

open Braid Braid.ClosedBraid Skein Set TorusAlgebra
open scoped Manifold ContDiff

/-- The lines moved along the second circle. -/
theorem isLoop_line_add (p : ℕ) [NeZero p] (q : ℤ) (c r : ℝ) :
    IsLoop (linePerm p q) (fun j θ => lineY p q j θ + r) fun _ _ => c := by
  obtain ⟨Y, Z, -, -, hYZ, -, -, e1, e2⟩ := Homotopic.add_const (isLoop_line p q c) r
  rw [← e1, ← e2]
  exact hYZ 1 (right_mem_Icc.2 zero_le_one)

variable {R : Type*} [CommRing R] {a z δ : R}

/-- Moving the lines does not change their element. -/
theorem element_line_add (p : ℕ) [NeZero p] (q : ℤ) (c r : ℝ) :
    element a z δ (isLoop_line_add p q c r) = element a z δ (isLoop_line p q 0) := by
  rw [← element_line_height q c 0]
  exact element_congr (loopClass_eq_of_homotopic (Homotopic.add_const (isLoop_line p q c) r)
    (isLoop_line p q c) (isLoop_line_add p q c r)).symm

/-- In a turn from `0` the two strands meet only at `π`. -/
theorem eq_pi_of_doubleY {θ : ℝ} (hθ : θ ∈ Ico 0 (2 * Real.pi))
    (he : Circle.exp (doubleY 0 θ) = Circle.exp (doubleY 1 θ)) : θ = Real.pi := by
  have hb := abs_le.1 (doubleY_zero (θ := θ)).2.1
  have e := eq_of_exp_eq he (by
    rw [doubleY_one, abs_lt]; constructor <;> linarith [Real.pi_gt_three])
  rw [doubleY_one, doubleY_eq hθ] at e
  rcases lt_trichotomy θ Real.pi with h | h | h
  · linarith [(doubleFun_bounds θ).2.1 h]
  · exact h
  · linarith [(doubleFun_bounds θ).2.2 h]

/-- The straight strands at the crossing. -/
theorem doubleY_cross {θ : ℝ} (hθ : |θ - Real.pi| ≤ 1) :
    doubleY 0 θ = doubleY 0 Real.pi + -(1 / 6) * (θ - Real.pi) ∧
      doubleY 1 θ = doubleY 0 Real.pi + 1 / 6 * (θ - Real.pi) := by
  rw [doubleY_one, (doubleY_zero (θ := θ)).2.2.2 hθ,
    (doubleY_zero (θ := Real.pi)).2.2.2 (by simp)]
  constructor <;> ring

/-- The first height at `π`. -/
theorem doubleH_pi (τ : ℝ) :
    doubleH τ 0 Real.pi = Real.cos (τ / 2) ∧ doubleH τ 1 Real.pi = -Real.cos (τ / 2) := by
  simp only [doubleH]
  rw [show (Real.pi - τ) / 2 = Real.pi / 2 - τ / 2 by ring, Real.sin_pi_div_two_sub]
  simp

/-- **The switch of the crossing** of the curve winding twice. -/
theorem element_double_sub {τ τ' : ℝ} (hτ : 0 < Real.cos (τ / 2)) (hτ' : Real.cos (τ' / 2) < 0) :
    element a z δ (isLoop_double hτ.ne') - element a z δ (isLoop_double hτ'.ne) =
      z • (element a z δ (isLoop_line 1 0 0) * element a z δ (isLoop_line 1 0 0) :
        FramedSkeinAlgebra Surface.torusOrientation a z δ) := by
  have hπ := Real.pi_gt_three
  have h2 : ∀ k : Fin 2, k ≠ 0 → k ≠ 1 → False := by decide
  obtain ⟨y₀, h₀, H₀, e, hlift, hleft, hright, hwin⟩ :=
    exists_switch (a' := a) (z := z) (δ := δ) (isLoop_double hτ.ne') (m := fun _ => 0)
      (fun c θ => by simp [doubleY_add_two_pi]) (a := 0) (b := 1) (by decide) (θ₀ := Real.pi)
      (p := -(1 / 6)) (q := 1 / 6) (w := 1 / 4) (by norm_num) (by norm_num)
      (fun θ hθ => (doubleY_cross (hθ.trans (by norm_num))).1)
      (fun θ hθ => (doubleY_cross (hθ.trans (by norm_num))).2)
      (by rw [(doubleH_pi τ).1, (doubleH_pi τ).2]; linarith)
      (fun k ha hb => (h2 k ha hb).elim) (isLoop_double hτ'.ne)
      (by rw [(doubleH_pi τ').1, (doubleH_pi τ').2]; linarith)
      (fun θ hθ k l hne he hx _ => by
        exfalso
        have hθ' : θ ∈ Ico 0 (2 * Real.pi) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        fin_cases k <;> fin_cases l
        exacts [hne rfl, hx ⟨eq_pi_of_doubleY hθ' he, Or.inl ⟨rfl, rfl⟩⟩,
          hx ⟨eq_pi_of_doubleY hθ' he.symm, Or.inr ⟨rfl, rfl⟩⟩, hne rfl])
  rw [e]
  congr 1
  have hperm : Equiv.swap (0 : Fin 2) 1 * Equiv.swap (0 : Fin 2) 1 =
      stackPerm (linePerm 1 0) (linePerm 1 0) := by
    refine Equiv.ext fun (c : Fin (1 + 1)) => ?_
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_self]
    induction c using Fin.addCases with
    | left i => rw [stackPerm_castAdd, Subsingleton.elim (linePerm 1 0 i) i]
    | right i => rw [stackPerm_natAdd, Subsingleton.elim (linePerm 1 0 i) i]
  rw [hperm] at hlift
  set Y : Fin (1 + 1) → ℝ → ℝ :=
    Fin.append (fun j θ => lineY 1 0 j θ + 1 / 2) (fun j θ => lineY 1 0 j θ + -(1 / 2)) with hY
  have hY0 : ∀ θ, Y 0 θ = 1 / 2 := fun θ => by
    rw [hY, show (0 : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl, Fin.append_left]; simp [lineY]
  have hY1 : ∀ θ, Y 1 θ = -(1 / 2) := fun θ => by
    rw [hY, show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl, Fin.append_right]; simp [lineY]
  have hYp : ∀ c θ, Y c θ = Y c 0 := fun c θ => by fin_cases c <;> simp [hY0, hY1]
  have H₁ : IsLoop (stackPerm (linePerm 1 0) (linePerm 1 0)) y₀ h₀ :=
    { contDiff_y := H₀.contDiff_y
      contDiff_h := H₀.contDiff_h
      inj := H₀.inj
      shift_y := fun c θ => by rw [H₀.shift_y, hperm]
      shift_h := fun c θ => by rw [H₀.shift_h, hperm] }
  have h01 : ∀ c : Fin (1 + 1), c = 0 ∨ c = 1 := by decide
  have hexp : ∀ θ c c', c ≠ c' → Circle.exp (Y c θ) ≠ Circle.exp (Y c' θ) := by
    intro θ c c' hne he
    have e := eq_of_exp_eq he (by
      rcases h01 c with rfl | rfl <;>
        rcases h01 c' with rfl | rfl <;>
        simp only [hY0, hY1, abs_lt] <;> constructor <;> linarith)
    fin_cases c <;> fin_cases c'
    exacts [hne rfl, by norm_num [hY0, hY1] at e, by norm_num [hY0, hY1] at e, hne rfl]
  have Hc : IsLoop (stackPerm (linePerm 1 0) (linePerm 1 0)) Y
      (Fin.append (fun _ _ => (1 : ℝ)) fun _ _ => (0 : ℝ)) :=
    isLoop_append (isLoop_line_add 1 0 1 (1 / 2)) (isLoop_line_add 1 0 0 (-(1 / 2)))
      fun _ _ _ _ => one_ne_zero
  have hid : ∀ c, stackPerm (linePerm 1 0) (linePerm 1 0) c = c := fun c => by
    rw [← hperm, Equiv.Perm.mul_apply, Equiv.swap_apply_self]
  have Hm : IsLoop (stackPerm (linePerm 1 0) (linePerm 1 0)) Y h₀ :=
    { contDiff_y := Hc.contDiff_y
      contDiff_h := H₀.contDiff_h
      inj := fun θ c c' he _ => by_contra fun hne => hexp θ c c' hne he
      shift_y := Hc.shift_y
      shift_h := H₁.shift_h }
  have e1 : loopClass H₀ = loopClass H₁ :=
    (loopClass_relabel H₀ (Equiv.refl _) H₁ (fun _ _ => rfl) fun _ _ => rfl).symm
  have e2 : loopClass H₁ = loopClass Hm := by
    refine loopClass_eq_of_homotopic (Homotopic.of_pattern_Ico H₁ 0 Hm.contDiff_y
      H₀.contDiff_h (fun c θ => ?_) H₁.shift_h fun θ hθ p q hpq => Or.inr ?_) _ _
    · rw [hlift, hid, hYp c (θ + 2 * Real.pi), ← hYp c θ]
      simp
    rw [zero_add] at hθ
    have hgap : y₀ 0 θ - y₀ 1 θ ∈ Ioo 0 (2 * Real.pi) := by
      have hb := abs_le.1 (doubleY_zero (θ := θ)).2.1
      rcases le_or_gt θ (Real.pi - 1 / 4) with h | h
      · rw [(hleft 0 θ (by linarith [hθ.1]) (by linarith)).1,
          (hleft 1 θ (by linarith [hθ.1]) (by linarith)).1, doubleY_one]
        have := (doubleY_zero (θ := θ)).1 ⟨by linarith [hθ.1], by linarith⟩
        constructor <;> linarith
      rcases lt_or_ge θ (Real.pi + 1 / 4) with h' | h'
      · obtain ⟨-, f2, f3, f4, -⟩ := hwin θ (by rw [abs_lt]; constructor <;> linarith)
          ⟨by linarith, by linarith⟩
        rw [(doubleY_zero (θ := Real.pi)).2.2.2 (by simp), sub_self, zero_div, sub_zero] at f3 f4
        norm_num at f3 f4
        have := abs_le.1 f3
        have := abs_le.1 f4
        constructor <;> linarith
      · rw [(hright 0 θ (by linarith) (by linarith [hθ.2])).1,
          (hright 1 θ (by linarith) (by linarith [hθ.2])).1, Equiv.swap_apply_left,
          Equiv.swap_apply_right, doubleY_one]
        have : doubleY 0 θ < 0 := by
          rw [doubleY_eq hθ]; linarith [(doubleFun_bounds θ).2.2 (show Real.pi < θ by linarith)]
        constructor <;> linarith
    have hgap' : Y 0 θ - Y 1 θ ∈ Ioo 0 (2 * Real.pi) := by
      rw [hY0, hY1]; constructor <;> linarith
    fin_cases p <;> fin_cases q
    · exact absurd rfl hpq
    · exact sameGap_of_mem hgap hgap'
    · have := (sameGap_of_mem hgap hgap').neg
      rwa [neg_sub, neg_sub] at this
    · exact absurd rfl hpq
  have e3 : loopClass Hm = loopClass Hc :=
    loopClass_eq_of_homotopic (Homotopic.of_heights (σ := 0) Hm Hc
      fun θ _ k l hne he _ => absurd he (hexp θ k l hne)) _ _
  rw [element_congr (e1.trans (e2.trans e3)),
    ← element_mul (isLoop_line_add 1 0 1 (1 / 2)) (isLoop_line_add 1 0 0 (-(1 / 2)))
      fun _ _ _ => zero_lt_one, element_line_add, element_line_add]

end Homfly.TorusLoop
