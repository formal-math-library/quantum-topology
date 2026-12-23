import Canon.AlgebraicTopology.Spectrum.StableStem.TodaBracket

/-!
# Composites in a higher Toda bracket

A higher Toda bracket of three or more arrows can only be nonempty when every composite of two
consecutive arrows vanishes; the middle composites included.

## Main results

* `FoundationalLemmas.HigherToda.comp_eq_zero_of_nonempty`
* `FoundationalLemmas.HigherToda.eq_empty_of_comp_ne_zero`
-/

universe v u

open CategoryTheory Category Limits Pretriangulated

namespace FoundationalLemmas.HigherToda

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [Preadditive C] [HasZeroObject C]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

/-- If the bracket of `n + 3` composable arrows is nonempty, each arrow followed by the next one
is zero. -/
theorem comp_eq_zero_of_nonempty {n : ℕ} (F : ComposableArrows C (n + 3))
    (h : (higherTodaBracket F).Nonempty) (i : ℕ) (hi : i + 2 ≤ n + 3) :
    F.map' i (i + 1) ≫ F.map' (i + 1) (i + 2) = 0 := by
  induction n generalizing i with
  | zero =>
    obtain ⟨t, E, i', p, hT, a, c, ha, hc, -⟩ := h
    match i with
    | 0 =>
      apply (shiftFunctor C (1 : ℤ)).map_injective
      rw [Functor.map_comp, Functor.map_zero, ← hc, assoc]
      exact (congrArg (c ≫ ·) (comp_distTriang_mor_zero₃₁ _ hT)).trans comp_zero
    | 1 =>
      rw [← ha]
      exact (assoc _ i' a).symm.trans
        ((congrArg (· ≫ a) (comp_distTriang_mor_zero₁₂ _ hT)).trans zero_comp)
  | succ m ih =>
    obtain ⟨t, E, i', p, hT, a, c, ha, hc, ht⟩ := h
    match i with
    | 0 =>
      apply (shiftFunctor C (1 : ℤ)).map_injective
      rw [Functor.map_comp, Functor.map_zero, ← hc, assoc]
      exact (congrArg (c ≫ ·) (comp_distTriang_mor_zero₃₁ _ hT)).trans comp_zero
    | 1 =>
      rw [← ha]
      exact (assoc _ i' a).symm.trans
        ((congrArg (· ≫ a) (comp_distTriang_mor_zero₁₂ _ hT)).trans zero_comp)
    | 2 =>
      have := ih ((F.δ₀.δ₀.δ₀.precomp a).precomp c) ⟨t, ht⟩ 1 (by omega)
      rw [← ha]
      exact (assoc i' a _).trans ((congrArg (i' ≫ ·) this).trans comp_zero)
    | j + 3 =>
      exact ih ((F.δ₀.δ₀.δ₀.precomp a).precomp c) ⟨t, ht⟩ (j + 2) (by omega)

/-- The bracket of `n + 3` composable arrows is empty as soon as two consecutive arrows compose
to something nonzero. -/
theorem eq_empty_of_comp_ne_zero {n : ℕ} (F : ComposableArrows C (n + 3)) (i : ℕ)
    (hi : i + 2 ≤ n + 3) (h : F.map' i (i + 1) ≫ F.map' (i + 1) (i + 2) ≠ 0) :
    higherTodaBracket F = ∅ :=
  Set.not_nonempty_iff_eq_empty.1 fun hne => h (comp_eq_zero_of_nonempty F hne i hi)

end FoundationalLemmas.HigherToda
