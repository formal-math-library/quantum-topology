/-
The bracket of two slopes which form a basis.
-/
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Decorate
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Stack
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Switch

/-!
# The commutator of the slopes `(1, 0)` and `(1, 1)`

The two lines cross once, and smoothing the crossing gives the line of slope `(2, 1)`.

## Main results

* `Homfly.TorusLoop.commutator_unimodular`.
-/

noncomputable section

namespace Homfly.TorusLoop

open Skein TorusAlgebra Set
open scoped Manifold ContDiff

variable {R : Type*} [CommRing R] {a z δ : R}

/-- The monodromy of the two lines is trivial. -/
theorem stackPerm_one_one : stackPerm (linePerm 1 0) (linePerm 1 1) = 1 := by
  refine Equiv.ext fun c => ?_
  induction c using Fin.addCases with
  | left i => rw [stackPerm_castAdd, Subsingleton.elim (linePerm 1 0 i) i]; rfl
  | right i => rw [stackPerm_natAdd, Subsingleton.elim (linePerm 1 1 i) i]; rfl

/-- **The commutator of two lines which cross once.** -/
theorem line_mul_sub_one :
    (element a z δ (isLoop_line 1 0 0) * element a z δ (isLoop_line 1 1 0) -
        element a z δ (isLoop_line 1 1 0) * element a z δ (isLoop_line 1 0 0) :
      FramedSkeinAlgebra Surface.torusOrientation a z δ) =
      z • element a z δ (isLoop_line 2 1 0) := by
  conv_lhs =>
    arg 1
    rw [element_line_height 1 0 (-1), element_mul _ _ fun _ _ _ => neg_one_lt_zero]
  rw [element_line_height 1 0 1, element_mul' _ _ fun _ _ _ => zero_lt_one]
  have hY0 : ∀ θ, Fin.append (lineY 1 0) (lineY 1 1) 0 θ = 0 := fun θ => by
    rw [show (0 : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl, Fin.append_left]; simp [lineY]
  have hY1 : ∀ θ, Fin.append (lineY 1 0) (lineY 1 1) 1 θ = θ := fun θ => by
    rw [show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl, Fin.append_right]; simp [lineY]
  have hπ := Real.two_le_pi
  have hl : ∀ c θ, Fin.append (lineY 1 0) (lineY 1 1) c (θ + 2 * Real.pi) =
      Fin.append (lineY 1 0) (lineY 1 1) (stackPerm (linePerm 1 0) (linePerm 1 1) c) θ +
        2 * Real.pi * ((c.val : ℤ) : ℝ) := by
    intro c θ
    rw [stackPerm_one_one, Equiv.Perm.one_apply]
    fin_cases c <;> simp [hY0, hY1]
  obtain ⟨y₀, h₀, H₀, e, hlift, hleft, hright, hwin⟩ :=
    exists_switch (a' := a) (z := z) (δ := δ)
      (isLoop_append (isLoop_line 1 0 0) (isLoop_line 1 1 (-1)) fun _ _ _ _ => by norm_num)
      hl (a := 0) (b := 1) (by decide) (θ₀ := 0) (p := 0) (q := 1) (w := 1 / 4) zero_lt_one
      (by norm_num) (fun θ _ => by rw [hY0, hY0]; ring) (fun θ _ => by rw [hY1, hY0]; ring)
      (by
        rw [show (0 : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl,
          show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl, Fin.append_left, Fin.append_right]
        norm_num)
      (fun k ha hb => by fin_cases k <;> simp at ha hb)
      (isLoop_append (isLoop_line 1 0 0) (isLoop_line 1 1 1) fun _ _ _ _ => by norm_num)
      (by
        rw [show (0 : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl,
          show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl, Fin.append_left, Fin.append_right]
        norm_num)
      (fun θ hθ k l hne he hx _ => by
        exfalso
        have hθ0 : θ = 0 := by
          have h01 : Circle.exp (Fin.append (lineY 1 0) (lineY 1 1) 0 θ) =
              Circle.exp (Fin.append (lineY 1 0) (lineY 1 1) 1 θ) := by
            fin_cases k <;> fin_cases l
            exacts [absurd rfl hne, he, he.symm, absurd rfl hne]
          rw [hY0, hY1] at h01
          exact (eq_of_exp_eq h01 (by
            rw [zero_sub, abs_neg, abs_lt]
            constructor <;> linarith [hθ.1, hθ.2, Real.pi_pos])).symm
        refine hx ⟨hθ0, ?_⟩
        fin_cases k <;> fin_cases l
        exacts [absurd rfl hne, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, absurd rfl hne])
  rw [e]
  congr 1
  rw [stackPerm_one_one, one_mul] at hlift
  have hperm : linePerm 2 1 = Equiv.swap 0 1 := by decide
  set u : Fin 2 → ℝ → ℝ := fun c θ => y₀ (Equiv.swap 0 1 c) θ
  set g : Fin 2 → ℝ → ℝ := fun c θ => h₀ (Equiv.swap 0 1 c) θ
  have hpow : ∀ c : Fin 2, linePerm 2 1 c = Equiv.swap 0 1 c := fun c => by rw [hperm]
  have H₁ : IsLoop (linePerm 2 1) u g :=
    { contDiff_y := fun c => H₀.contDiff_y _
      contDiff_h := fun c => H₀.contDiff_h _
      inj := fun θ c c' he hz => (Equiv.swap 0 1).injective (H₀.inj θ _ _ he hz)
      shift_y := fun c θ => by
        simp only [u, hpow]
        rw [H₀.shift_y, stackPerm_one_one, one_mul]
      shift_h := fun c θ => by
        simp only [g, hpow]
        rw [H₀.shift_h, stackPerm_one_one, one_mul] }
  rw [← element_congr (loopClass_relabel H₀ (Equiv.swap 0 1) H₁ (fun _ _ => rfl) fun _ _ => rfl)]
  refine element_congr (loopClass_eq_of_homotopic (Homotopic.of_pattern_Ico H₁ (-Real.pi)
    (isLoop_line 2 1 0).contDiff_y (fun _ => contDiff_const) (fun c θ => ?_) (fun _ _ => rfl)
    fun θ hθ p q hpq => ?_) _ _)
  · simp only [u, hlift, lineY_add_two_pi, hpow, Equiv.swap_apply_self]
    fin_cases c <;> simp
  have key : u 1 θ - u 0 θ ∈ Ioo 0 (2 * Real.pi) := by
    simp only [u, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rcases le_or_gt θ (-(1 / 4)) with h1 | h1
    · rw [(hleft 0 θ (by linarith [hθ.1]) (by linarith)).1,
        (hleft 1 θ (by linarith [hθ.1]) (by linarith)).1, hY0, hY1]
      constructor <;> linarith [hθ.1, Real.pi_pos]
    rcases lt_or_ge θ (1 / 4) with h2 | h2
    · obtain ⟨-, f2, f3, f4, -⟩ := hwin θ (by rw [sub_zero, abs_lt]; constructor <;> linarith)
        ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      simp only [hY0, sub_zero, abs_zero, abs_one, zero_add] at f3 f4
      norm_num at f3 f4
      have := abs_le.1 f3
      have := abs_le.1 f4
      constructor <;> linarith
    · rw [(hright 0 θ (by linarith) (by linarith [hθ.2])).1,
        (hright 1 θ (by linarith) (by linarith [hθ.2])).1, Equiv.swap_apply_left,
        Equiv.swap_apply_right, hY0, hY1]
      constructor <;> linarith [hθ.2]
  have key' : lineY 2 1 1 θ - lineY 2 1 0 θ ∈ Ioo 0 (2 * Real.pi) := by
    rw [show lineY 2 1 1 θ - lineY 2 1 0 θ = Real.pi by simp [lineY]; ring]
    exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  right
  fin_cases p <;> fin_cases q
  · exact absurd rfl hpq
  · have := (sameGap_of_mem key key').neg
    rwa [neg_sub, neg_sub] at this
  · exact sameGap_of_mem key key'
  · exact absurd rfl hpq

variable {K : Type*} [Field K] {v s : Kˣ}

/-- **The commutator of the slopes `(1, 0)` and `(1, 1)`.** -/
theorem commutator_unimodular (γ₁ γ₂ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (h₁ : γ₁ 0 0 = 1)
    (h₁' : γ₁ 1 0 = 0) (h₂ : γ₂ 0 0 = 1) (h₂' : γ₂ 1 0 = 1) (h : γ 0 0 = 2) (h' : γ 1 0 = 1) :
    (decorate _ _ _ γ₁ (FramedAnnulus.powerSum v s 1) *
          decorate _ _ _ γ₂ (FramedAnnulus.powerSum v s 1) -
        decorate _ _ _ γ₂ (FramedAnnulus.powerSum v s 1) *
          decorate _ _ _ γ₁ (FramedAnnulus.powerSum v s 1) :
      TorusAlgebra v s) =
      ((s : K) - ↑s⁻¹) • decorate _ _ _ γ (FramedAnnulus.powerSum v s 1) := by
  rw [decorate_powerSum_one (p := 1) γ₁ (by simpa using h₁) h₁' 0,
    decorate_powerSum_one (p := 1) γ₂ (by simpa using h₂) h₂' 0,
    decorate_powerSum_one (p := 2) γ (by simpa using h) h' 0, line_mul_sub_one]

end Homfly.TorusLoop
