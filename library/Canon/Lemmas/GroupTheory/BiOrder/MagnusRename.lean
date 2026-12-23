/-
The Magnus order and monotone renamings of the letters.
-/
import Canon.Lemmas.GroupTheory.MagnusOrder
import Mathlib.Data.List.Lex

/-!
# Renaming the letters in the Magnus expansion

The coefficients of the Magnus expansion follow an injective renaming of the generators, so the
comparison of expansions is invariant under an order-preserving permutation of the generators.
-/

open GradedCompletion FreeAlgebra

namespace FreeGroup

variable {X Y : Type*}

/-- The coefficient at the empty word of a Magnus expansion is `1`. -/
private theorem wordCoeff_int_nil_magnus (u : FreeGroup X) : wordCoeff ℤ [] (magnus ℤ X u).val = 1 := by
  rw [wordCoeff, List.length_nil, component_zero_magnus, repr_one_nil]

/-- An injective renaming of the generators renames the words of the Magnus expansion. -/
theorem wordCoeff_map_magnus_map {f : X → Y} (hf : Function.Injective f) (u : FreeGroup X)
    (w : List X) :
    wordCoeff ℤ (w.map f) (magnus ℤ Y (FreeGroup.map f u)).val =
      wordCoeff ℤ w (magnus ℤ X u).val := by
  classical
  have step : ∀ (x a : X) (v : FreeGroup X) (r : List X),
      wordCoeff ℤ (a :: r) (magnus ℤ X (of x * v)).val =
        wordCoeff ℤ (a :: r) (magnus ℤ X v).val +
          if a = x then wordCoeff ℤ r (magnus ℤ X v).val else 0 := fun x a v r => by
    rw [_root_.map_mul, Units.val_mul]
    split_ifs with h
    · subst h
      exact wordCoeff_magnus_of_mul_cons a r _
    · rw [wordCoeff_magnus_of_mul_of_ne x (a :: r) (fun _ e => h (List.cons.inj e).1), add_zero]
  have step' : ∀ (x a : X) (v : FreeGroup Y) (r : List X),
      wordCoeff ℤ ((a :: r).map f) (magnus ℤ Y (of (f x) * v)).val =
        wordCoeff ℤ ((a :: r).map f) (magnus ℤ Y v).val +
          if a = x then wordCoeff ℤ (r.map f) (magnus ℤ Y v).val else 0 := fun x a v r => by
    rw [_root_.map_mul, Units.val_mul, List.map_cons]
    split_ifs with h
    · subst h
      exact wordCoeff_magnus_of_mul_cons (f a) _ _
    · rw [wordCoeff_magnus_of_mul_of_ne (f x) _ (fun _ e => h (hf (List.cons.inj e).1)), add_zero]
  induction u using FreeGroup.induction_on generalizing w with
  | C1 =>
    rw [_root_.map_one, _root_.map_one, _root_.map_one]
    rcases w with _ | ⟨a, r⟩
    · rw [List.map_nil, wordCoeff, wordCoeff, List.length_nil, List.length_nil, Units.val_one,
        Units.val_one, component_zero_one, component_zero_one, repr_one_nil, repr_one_nil]
    · simp [wordCoeff]
  | of x =>
    rcases w with _ | ⟨a, r⟩
    · rw [List.map_nil, wordCoeff_int_nil_magnus, wordCoeff_int_nil_magnus]
    · rw [map.of, ← mul_one (of (f x)), step', ← mul_one (of x), step]
      rcases r with _ | ⟨b, r⟩
      · simp only [List.map_nil, wordCoeff_int_nil_magnus]
        simp [wordCoeff]
      · simp [wordCoeff]
  | inv_of x ih =>
    induction w with
    | nil => rw [List.map_nil, wordCoeff_int_nil_magnus, wordCoeff_int_nil_magnus]
    | cons a r hr =>
      have h1 := step x a (of x)⁻¹ r
      have h2 := step' x a (of (f x))⁻¹ r
      rw [mul_inv_cancel] at h1 h2
      rw [_root_.map_inv, map.of] at hr ⊢
      rw [List.map_cons] at h2 ⊢
      have h0 : wordCoeff ℤ (a :: r) (magnus ℤ X 1).val = 0 := by simp [wordCoeff]
      have h0' : wordCoeff ℤ (f a :: r.map f) (magnus ℤ Y 1).val = 0 := by
        simp [wordCoeff]
      rw [h0] at h1
      rw [h0'] at h2
      rw [hr] at h2
      linarith
  | mul g h hg hh =>
    rw [_root_.map_mul, _root_.map_mul, _root_.map_mul, Units.val_mul, Units.val_mul,
      wordCoeff_eq_wordCoeffL, wordCoeff_eq_wordCoeffL]
    rw [wordCoeffL_mul, wordCoeffL_mul]
    refine Finset.sum_congr (congrArg Finset.range
      (congrArg (· + 1) (List.length_map (as := w) f))) fun i _ => ?_
    rw [FreeMonoid.toList_ofList, FreeMonoid.toList_ofList, ← List.map_take, ← List.map_drop,
      ← wordCoeff_eq_wordCoeffL, ← wordCoeff_eq_wordCoeffL, ← wordCoeff_eq_wordCoeffL,
      ← wordCoeff_eq_wordCoeffL, hg, hh]

variable [LinearOrder X]

/-- An order-preserving permutation of the letters preserves the Magnus order. -/
theorem magnus_seriesLT_map_of_strictMono {σ : X ≃ X} (hσ : StrictMono σ) {u v : FreeGroup X}
    (h : SeriesLT (magnus ℤ X u).val (magnus ℤ X v).val) :
    SeriesLT (magnus ℤ X (FreeGroup.map σ u)).val (magnus ℤ X (FreeGroup.map σ v)).val := by
  obtain ⟨w, hw, hlt⟩ := h
  refine ⟨w.map σ, fun r hr => ?_, ?_⟩
  · obtain ⟨r, rfl⟩ : ∃ r', r'.map σ = r := ⟨r.map σ.symm, by simp⟩
    rw [wordCoeff_map_magnus_map σ.injective, wordCoeff_map_magnus_map σ.injective]
    refine hw r ?_
    rcases hr with hr | ⟨hl, hr⟩
    · exact Or.inl (by simpa using hr)
    · refine Or.inr ⟨by simpa using hl, ?_⟩
      rcases lt_trichotomy r w with h | h | h
      · exact h
      · exact absurd hr (by rw [h]; exact lt_irrefl _)
      · exact absurd hr (lt_asymm (List.map_lt (fun _ _ e => hσ e) h))
  · rwa [wordCoeff_map_magnus_map σ.injective, wordCoeff_map_magnus_map σ.injective]

end FreeGroup
