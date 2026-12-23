/-
The iterated integral of a word of chords is bounded by the product of the integrals of its
letters.
-/
import Canon.Lemmas.Kontsevich.Invariance.WordIntegrable

/-!
# The integral of a word and the integrals of its letters

The integrand of a word of pairs of edges of a picture is a product of functions of one height
each: the form of a letter, cut off to the common heights of its two edges.  Forgetting that the
heights decrease, the iterated integral is therefore bounded by a product of integrals over one
height.

## Main results

* `Kontsevich.Invariance.Picture.wordIntegral_eq_zero_of_forall_not_alive`: the integral of a
  word vanishes if the two edges of one of its letters have no common height.
* `Kontsevich.Invariance.Picture.norm_wordIntegral_le`: the norm of the integral of a word is at
  most the product over its letters of the integral of the norm of the form of the letter over
  the common heights of its two edges.
-/

open MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace Invariance

namespace Picture

/-- The integrand of a word is the product over its letters of the form of the letter, extended
by zero outside the common heights of the two edges of the letter. -/
theorem wordIntegrand_eq_prod_indicator (M : Picture) {m : ℕ} (w : Fin m → Fin M.c × Fin M.c)
    (τ : Fin m → ℝ) :
    M.wordIntegrand w τ =
      ∏ j, indicator {t | M.Alive (w j).1 t ∧ M.Alive (w j).2 t} (M.form (w j)) (τ j) := by
  classical
  unfold wordIntegrand
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [indicator_apply]
  rfl

/-- The norm of the integrand of a word is the product over its letters of the norm of the form
of the letter, extended by zero outside the common heights of the two edges of the letter. -/
theorem norm_wordIntegrand (M : Picture) {m : ℕ} (w : Fin m → Fin M.c × Fin M.c)
    (τ : Fin m → ℝ) :
    ‖M.wordIntegrand w τ‖ =
      ∏ j, indicator {t | M.Alive (w j).1 t ∧ M.Alive (w j).2 t} (fun t => ‖M.form (w j) t‖)
        (τ j) := by
  rw [wordIntegrand_eq_prod_indicator, norm_prod]
  exact Finset.prod_congr rfl fun j _ => norm_indicator_eq_indicator_norm _ _

/-- If the two edges of one letter of a word have no common height, the iterated integral of the
word is zero: its integrand vanishes at all heights. -/
theorem wordIntegral_eq_zero_of_forall_not_alive (M : Picture) {m : ℕ}
    (w : Fin m → Fin M.c × Fin M.c) (j : Fin m)
    (h : ∀ t, ¬ (M.Alive (w j).1 t ∧ M.Alive (w j).2 t)) : M.wordIntegral w = 0 := by
  have h0 : ∀ τ, M.wordIntegrand w τ = 0 := fun τ =>
    M.wordIntegrand_eq_zero w τ fun hal => h (τ j) (hal j)
  unfold wordIntegral
  simp only [h0, integral_zero]

/-- If the form of every letter of a word is integrable over the common heights of the two
edges of the letter, then the norm of the iterated integral of the word is at most the product
over the letters of the integral of the norm of the form over these heights. -/
theorem norm_wordIntegral_le (M : Picture) {m : ℕ} (w : Fin m → Fin M.c × Fin M.c)
    (h : ∀ j, IntegrableOn (M.form (w j)) {t | M.Alive (w j).1 t ∧ M.Alive (w j).2 t} volume) :
    ‖M.wordIntegral w‖ ≤
      ∏ j, ∫ t in {t | M.Alive (w j).1 t ∧ M.Alive (w j).2 t}, ‖M.form (w j) t‖ := by
  have hA : ∀ j, MeasurableSet {t | M.Alive (w j).1 t ∧ M.Alive (w j).2 t} := fun j =>
    (M.isOpen_alive _ _).measurableSet
  set g : Fin m → ℝ → ℝ := fun j =>
    indicator {t | M.Alive (w j).1 t ∧ M.Alive (w j).2 t} fun t => ‖M.form (w j) t‖ with hg
  have hgi : ∀ j, Integrable (g j) volume := fun j =>
    (integrable_indicator_iff (hA j)).2 (h j).norm
  have hprod : Integrable (fun τ : Fin m → ℝ => ∏ j, g j (τ j)) volume :=
    Integrable.fintype_prod hgi
  have hnn : ∀ τ : Fin m → ℝ, 0 ≤ ∏ j, g j (τ j) := fun τ =>
    Finset.prod_nonneg fun j _ => indicator_nonneg (fun _ _ => norm_nonneg _) _
  calc ‖M.wordIntegral w‖
      ≤ ∫ τ in {τ : Fin m → ℝ | StrictAnti τ}, ‖M.wordIntegrand w τ‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ τ in {τ : Fin m → ℝ | StrictAnti τ}, ∏ j, g j (τ j) := by
        simp only [norm_wordIntegrand, hg]
    _ ≤ ∫ τ : Fin m → ℝ, ∏ j, g j (τ j) :=
        setIntegral_le_integral hprod (Filter.Eventually.of_forall hnn)
    _ = ∏ j, ∫ t, g j t := integral_fintype_prod_volume_eq_prod g
    _ = ∏ j, ∫ t in {t | M.Alive (w j).1 t ∧ M.Alive (w j).2 t}, ‖M.form (w j) t‖ :=
        Finset.prod_congr rfl fun j _ => integral_indicator (hA j)

end Picture

end Invariance

end Kontsevich

end
