/-
A line crossing the curve winding twice around the first axis.
-/
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.DoubleSwitch

/-!
# The line of slope `(1, -1)` with the curve winding twice

The line of slope `(1, -1)` at the height `c` together with the curve winding twice meets the latter
at the angles `-1/2` and `1/2`.

## Main results

* `Homfly.TorusLoop.isLoop_triple`: the loop of the three strands.
* `Homfly.TorusLoop.meet_line`, `Homfly.TorusLoop.element_eq_line_three`: the meeting points, and
  the criterion for the line of slope `(3, -1)`.
-/

noncomputable section

namespace Homfly.TorusLoop

open Braid Braid.ClosedBraid Skein Set TorusAlgebra
open scoped Manifold ContDiff

/-- The angles: the line in the slot `0`, the two strands in the others. -/
def tripleY : Fin (1 + 2) → ℝ → ℝ := Fin.append (lineY 1 (-1)) doubleY

/-- The heights: the line at `c`. -/
def tripleH (c τ : ℝ) : Fin (1 + 2) → ℝ → ℝ := Fin.append (fun _ _ => c) (doubleH τ)

/-- The monodromy. -/
def triplePerm : Equiv.Perm (Fin (1 + 2)) := stackPerm (linePerm 1 (-1)) (Equiv.swap 0 1)

/-- The angles by slots. -/
theorem tripleY_eq (θ : ℝ) :
    tripleY 0 θ = -θ ∧ tripleY 1 θ = doubleY 0 θ ∧ tripleY 2 θ = -doubleY 0 θ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [tripleY, show (0 : Fin (1 + 2)) = Fin.castAdd 2 0 from rfl, Fin.append_left]; simp [lineY]
  · rw [tripleY, show (1 : Fin (1 + 2)) = Fin.natAdd 1 0 from rfl, Fin.append_right]
  · rw [tripleY, show (2 : Fin (1 + 2)) = Fin.natAdd 1 1 from rfl, Fin.append_right, doubleY_one]

/-- The heights by slots. -/
theorem tripleH_eq (c τ θ : ℝ) :
    tripleH c τ 0 θ = c ∧ tripleH c τ 1 θ = Real.sin ((θ - τ) / 2) ∧
      tripleH c τ 2 θ = -Real.sin ((θ - τ) / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [tripleH, show (0 : Fin (1 + 2)) = Fin.castAdd 2 0 from rfl, Fin.append_left]
  · rw [tripleH, show (1 : Fin (1 + 2)) = Fin.natAdd 1 0 from rfl, Fin.append_right]
    simp [doubleH]
  · rw [tripleH, show (2 : Fin (1 + 2)) = Fin.natAdd 1 1 from rfl, Fin.append_right]
    simp [doubleH]

/-- The monodromy exchanges the two strands. -/
theorem triplePerm_eq : triplePerm = Equiv.swap (1 : Fin (1 + 2)) 2 := by decide

/-- The windings: `-1` on the line. -/
theorem tripleY_add_two_pi (k : Fin (1 + 2)) (θ : ℝ) :
    tripleY k (θ + 2 * Real.pi) =
      tripleY (triplePerm k) θ + 2 * Real.pi * ((if k = 0 then -1 else 0 : ℤ) : ℝ) := by
  obtain ⟨a0, a1, a2⟩ := tripleY_eq (θ + 2 * Real.pi)
  obtain ⟨b0, b1, b2⟩ := tripleY_eq θ
  have hd := doubleY_add_two_pi 0 θ
  rw [Equiv.swap_apply_left, doubleY_one] at hd
  rw [triplePerm_eq]
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
  rcases hk with rfl | rfl | rfl
  · rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), a0, b0, if_pos rfl]
    push_cast; ring
  · rw [Equiv.swap_apply_left, a1, b2, hd, if_neg (by decide)]
    simp
  · rw [Equiv.swap_apply_right, a2, b1, hd, if_neg (by decide)]
    simp

/-- **The meeting points** of the line with the two strands. -/
theorem meet_line {θ : ℝ} (hθ : |θ| < 3 * Real.pi / 2) :
    (Circle.exp (-θ) = Circle.exp (doubleY 0 θ) → θ = -(1 / 2)) ∧
      (Circle.exp (-θ) = Circle.exp (-doubleY 0 θ) → θ = 1 / 2) := by
  obtain ⟨-, hb, h1, -⟩ := doubleY_zero (θ := θ)
  have hb' := abs_le.1 hb
  have hθ' := abs_lt.1 hθ
  constructor <;> intro he
  · have e := eq_of_exp_eq he (by rw [abs_lt]; constructor <;> linarith [Real.pi_gt_three])
    rw [h1 (abs_le.2 ⟨by linarith, by linarith⟩)] at e
    linarith
  · have e := eq_of_exp_eq he (by rw [abs_lt]; constructor <;> linarith [Real.pi_gt_three])
    rw [h1 (abs_le.2 ⟨by linarith, by linarith⟩)] at e
    linarith

/-- **The line with the two strands is a loop** when its height differs from theirs at the two
meeting points. -/
theorem isLoop_triple {c τ : ℝ} (hτ : Real.cos (τ / 2) ≠ 0)
    (h₁ : c ≠ Real.sin ((-(1 / 2) - τ) / 2)) (h₂ : c ≠ -Real.sin ((1 / 2 - τ) / 2)) :
    IsLoop triplePerm tripleY (tripleH c τ) := by
  refine isLoop_append (isLoop_line 1 (-1) c) (isLoop_double hτ) fun θ i j he hc => ?_
  obtain ⟨q, θ₁, hθ₁, rfl⟩ := exists_turn (-Real.pi) θ
  have hlt : |θ₁| < 3 * Real.pi / 2 := by
    rw [abs_lt]; constructor <;> linarith [hθ₁.1, hθ₁.2, Real.pi_pos]
  rw [(add_turns (isLoop_line 1 (-1) c) i θ₁ q).1, (add_turns (isLoop_double hτ) j θ₁ q).1] at he
  rw [(add_turns (isLoop_double hτ) j θ₁ q).2] at hc
  generalize ((Equiv.swap (0 : Fin 2) 1) ^ q) j = k at he hc
  rw [show lineY 1 (-1) ((linePerm 1 (-1) ^ q) i) θ₁ = -θ₁ by
    rw [Subsingleton.elim ((linePerm 1 (-1) ^ q) i) 0]; simp [lineY]] at he
  fin_cases k
  · have e := (meet_line hlt).1 he
    rw [e] at hc
    exact h₁ (by simpa [doubleH] using hc)
  · have he' : Circle.exp (-θ₁) = Circle.exp (-doubleY 0 θ₁) := by rw [← doubleY_one]; exact he
    have e := (meet_line hlt).2 he'
    rw [e] at hc
    exact h₂ (by simpa [doubleH] using hc)

variable {R : Type*} [CommRing R] {a z δ : R}

/-- **A loop of three strands which is the line of slope `(3, -1)`**: its strands go on as those
lines do, and over one turn any two of them are in the order of the lines or at different
heights. -/
theorem element_eq_line_three {π' : Equiv.Perm (Fin (1 + 2))} {y h : Fin (1 + 2) → ℝ → ℝ}
    (H : IsLoop π' y h) (e : Fin 3 ≃ Fin (1 + 2))
    (hperm : ∀ j, π' (e j) = e (linePerm 3 (-1) j))
    (hwind : ∀ j θ, y (e j) (θ + 2 * Real.pi) =
      y (e (linePerm 3 (-1) j)) θ + 2 * Real.pi * ((if j = 0 then -1 else 0 : ℤ) : ℝ))
    (σ : ℝ) (hp : ∀ θ ∈ Ico σ (σ + 2 * Real.pi), ∀ i j : Fin 3, i < j →
      y (e j) θ - y (e i) θ ∈ Ioo 0 (2 * Real.pi) ∨ h (e i) θ ≠ h (e j) θ) :
    element a z δ H = element a z δ (isLoop_line 3 (-1) 0) := by
  have H₁ : IsLoop (linePerm 3 (-1)) (fun j θ => y (e j) θ) (fun j θ => h (e j) θ) :=
    { contDiff_y := fun j => H.contDiff_y _
      contDiff_h := fun j => H.contDiff_h _
      inj := fun θ i j he hz => e.injective (H.inj θ _ _ he hz)
      shift_y := fun j θ => by rw [H.shift_y, hperm]
      shift_h := fun j θ => by rw [H.shift_h, hperm] }
  have hgap : ∀ (i j : Fin 3) θ, i < j →
      lineY 3 (-1) j θ - lineY 3 (-1) i θ ∈ Ioo 0 (2 * Real.pi) := by
    intro i j θ hij
    have h1 : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
    have h2 : (j.val : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
    have h0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    simp only [lineY, ← sub_div]
    push_cast
    constructor
    · exact div_pos (by nlinarith [Real.pi_pos]) (by norm_num)
    · rw [div_lt_iff₀ (by norm_num)]; nlinarith [Real.pi_pos]
  have Hm : IsLoop (linePerm 3 (-1)) (lineY 3 (-1)) (fun j θ => h (e j) θ) :=
    { contDiff_y := (isLoop_line 3 (-1) 0).contDiff_y
      contDiff_h := H₁.contDiff_h
      inj := fun θ i j he _ =>
          eq_of_exp_lineY 3 (-1) (τ := 0) (θ := θ) (by simp) (by simpa using he)
      shift_y := (isLoop_line 3 (-1) 0).shift_y
      shift_h := H₁.shift_h }
  refine element_congr ?_
  rw [← loopClass_relabel H e H₁ (fun _ _ => rfl) fun _ _ => rfl]
  refine (loopClass_eq_of_homotopic (Homotopic.of_pattern_Ico H₁ σ Hm.contDiff_y Hm.contDiff_h
    (fun j θ => ?_) Hm.shift_h fun θ hθ p q hpq => ?_) _ Hm).trans
    (loopClass_eq_of_homotopic (Homotopic.of_heights (σ := 0) Hm (isLoop_line 3 (-1) 0)
      fun θ _ i j hne he _ => absurd
        (eq_of_exp_lineY 3 (-1) (τ := 0) (θ := θ) (by simp) (by simpa using he)) hne) _ _)
  · rw [lineY_add_two_pi, hwind]
    have : ∀ j : Fin 3, (((j : ℕ) : ℤ) + -1) / (3 : ℤ) = if j = 0 then -1 else 0 := by decide
    rw [show ((((j : ℕ) : ℤ) + -1) / ((3 : ℕ) : ℤ) : ℤ) = if j = 0 then -1 else 0 from this j]
    ring
  · have key : ∀ i j : Fin 3, i < j → 0 < (h (e i) θ - h (e j) θ) * (h (e i) θ - h (e j) θ) ∨
        SameGap (y (e i) θ - y (e j) θ) (lineY 3 (-1) i θ - lineY 3 (-1) j θ) := by
      intro i j hij
      rcases hp θ hθ i j hij with hg | hh
      · have := (sameGap_of_mem hg (hgap i j θ hij)).neg
        rw [neg_sub, neg_sub] at this
        exact Or.inr this
      · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 hh))
    rcases lt_or_gt_of_ne hpq with hlt | hlt
    · exact key p q hlt
    · rcases key q p hlt with f | f
      · exact Or.inl (by nlinarith)
      · have := f.neg
        rw [neg_sub, neg_sub] at this
        exact Or.inr this

end Homfly.TorusLoop
