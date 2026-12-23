/-
The anyon model SU(2)_1 of semions.
-/
import Canon.Lemmas.Links2.AnyonModel.SU2Category
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Semions

At `k = 1` the only particle of `SU(2)_k` besides the vacuum is a semion.  The F-symbols have two
braidings, with the phases `i` and `-i` for the exchange of two semions.

* `Published2.AnyonModel.su2F_one`, `su2R_one`: the symbols.
* `Published2.AnyonModel.exists_semion`: the braided fusion categories.
-/

namespace Published2.AnyonModel

open CategoryTheory TensorCat

/-- The F-symbols of `SU(2)_1`. -/
theorem su2F_one (a b c u e f : Fin 2) : su2F 1 a b c u e f =
    if su2N 1 a b e ∧ su2N 1 e c u ∧ su2N 1 b c f ∧ su2N 1 a f u then
      if a = 1 ∧ b = 1 ∧ c = 1 then -1 else 1
    else 0 := by
  split_ifs with h h'
  · obtain ⟨rfl, rfl, rfl⟩ := h'
    obtain ⟨rfl, rfl, rfl⟩ : u = 1 ∧ e = 0 ∧ f = 0 := by revert h; revert u e f; decide
    have h₁ : su2Dim 1 1 = 1 := by
      rw [su2Dim, ← Real.sin_pi_sub, (by norm_num; ring : Real.pi - ((1 : Fin 2) + 1) * Real.pi /
        ((1 : ℕ) + 2) = Real.pi / ((1 : ℕ) + 2)), div_self (by norm_num)]
    rw [su2F_self, h₁]
    norm_num
  · have h₀ (a b : Fin 2) := (su2_coherent 1).2.2.2.2.1 a b
    obtain rfl | rfl | rfl : a = 0 ∨ b = 0 ∨ c = 0 := by clear h; revert a b c; decide
    · obtain rfl := (h₀ _ _).1 h.1
      obtain rfl := (h₀ _ _).1 h.2.2.2
      exact su2F_zero_left h.2.1
    · obtain rfl := (h₀ _ _).1 h.1.swap_right.rotate.rotate
      obtain rfl := (h₀ _ _).1 h.2.2.1
      exact su2F_zero_mid h.2.1
    · obtain rfl := (h₀ _ _).1 h.2.1.swap_right.rotate.rotate
      obtain rfl := (h₀ _ _).1 h.2.2.1.swap_right.rotate.rotate
      exact su2F_zero_right h.1
  · exact if_neg h

/-- The R-symbols of `SU(2)_1`. -/
theorem su2R_one (a b c : Fin 2) :
    su2R 1 a b c = if su2N 1 a b c then if a = 1 ∧ b = 1 then Complex.I else 1 else 0 := by
  split_ifs with h h'
  · obtain ⟨rfl, rfl⟩ := h'
    obtain rfl : c = 0 := by revert h; revert c; decide
    rw [su2R, if_pos h]
    norm_num
    rw [(by ring : -(Real.pi * Complex.I / 3 * (3 / 2)) = -Real.pi / 2 * Complex.I),
      Complex.exp_neg_pi_div_two_mul_I, neg_neg]
  · have h₀ (a b : Fin 2) := (su2_coherent 1).2.2.2.2.1 a b
    obtain rfl | rfl : a = 0 ∨ b = 0 := by clear h; revert a b; decide
    · obtain rfl := (h₀ _ _).1 h
      rw [su2R, if_pos h]
      simp
    · obtain rfl := (h₀ _ _).1 h.swap_right.rotate.rotate
      rw [su2R, if_pos h]
      simp
  · exact if_neg h

/-- The symbols of semions over the Gaussian integers satisfy the hexagon equation. -/
private theorem hexagon : FSymbol.HexagonForward
    (fun a b c u e f : Fin 2 ↦
      if su2N 1 a b e ∧ su2N 1 e c u ∧ su2N 1 b c f ∧ su2N 1 a f u then
        if a = 1 ∧ b = 1 ∧ c = 1 then (-1 : GaussianInt) else 1
      else 0)
    (fun a b c ↦ if su2N 1 a b c then if a = 1 ∧ b = 1 then ⟨0, 1⟩ else 1 else 0) := by
  unfold FSymbol.HexagonForward
  decide +kernel

/-- The two square roots of `-1` are the phases of two braidings. -/
theorem exists_semion {z : ℂ} (hz : z * z = -1) :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : BraidedCategory C), Nonempty (Realization (su2N 1) (su2F 1)
        (fun a b c ↦ if su2N 1 a b c then if a = 1 ∧ b = 1 then z else 1 else 0) C) := by
  have key {z : ℂ} (hz : z * z = -1) : FSymbol.HexagonForward (su2F 1)
      fun a b c ↦ if su2N 1 a b c then if a = 1 ∧ b = 1 then z else 1 else 0 := by
    obtain ⟨φ, hφ⟩ : ∃ φ : GaussianInt →+* ℂ, φ ⟨0, 1⟩ = z :=
      ⟨Zsqrtd.lift ⟨z, by simpa using hz⟩, by simp⟩
    intro a b c u e f
    have h := congrArg φ (hexagon a b c u e f)
    simpa only [map_sum, map_mul, apply_ite φ, map_zero, map_one, map_neg, hφ, su2F_one] using h
  refine nonempty_realization_su2 (R' := fun a b c ↦ if su2N 1 a b c then
    if a = 1 ∧ b = 1 then -z else 1 else 0) (fun a b c ↦ ?_) (fun a b c h ↦ if_neg h) (key hz)
      (key (by rwa [neg_mul_neg]))
  have h₀ : su2N 1 b a c ↔ su2N 1 a b c := by revert a b c; decide
  simp only [h₀, and_comm (a := b = 1)]
  split_ifs
  · rw [mul_neg, hz, neg_neg]
  · rw [one_mul]
  · rw [zero_mul]

end Published2.AnyonModel
