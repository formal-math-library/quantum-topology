import Canon.Lemmas.Kontsevich.Invariance.Picture
import Canon.Lemmas.Kontsevich.Invariance.WordDefs
import Mathlib.Algebra.BigOperators.Fin

/-!
# Taking one chord out of a word of chords

The integrand and the sign of a word of pairs of edges are products over the chords of the word:
each is the factor of one chord times the integrand, or the sign, of the word without this
chord. A sum over the pairs `e₁ < e₂` of edges and over the foot of the pair that stands on a
given edge `e` is a sum over the other edge of the pair.

## Main results

* `Kontsevich.Invariance.Picture.wordIntegrand_succAbove`: the integrand of a word without one
  chord.
* `Kontsevich.Invariance.wordSign_succAbove`: the sign of a word without one chord.
* `Kontsevich.Invariance.sum_pairs_sum_foot_eq_sum_ne`: the sum over the pairs with a foot on
  an edge.
-/

namespace Kontsevich

namespace Invariance

namespace Picture

variable (M : Picture)

open Classical in
/-- The integrand of a word of pairs of edges is the form of one of its chords, on the common
heights of the two edges of the chord, times the integrand of the word without this chord. -/
theorem wordIntegrand_succAbove {d : ℕ} (i : Fin (d + 1)) (w : Fin (d + 1) → Fin M.c × Fin M.c)
    (τ : Fin (d + 1) → ℝ) :
    M.wordIntegrand w τ =
      (if M.Alive (w i).1 (τ i) ∧ M.Alive (w i).2 (τ i) then M.form (w i) (τ i) else 0) *
        M.wordIntegrand (fun j => w (i.succAbove j)) fun j => τ (i.succAbove j) := by
  unfold wordIntegrand
  exact Fin.prod_univ_succAbove _ i

end Picture

/-- The sign of a word of chords is the sign of one of its chords times the sign of the word
without this chord. -/
theorem wordSign_succAbove {c d : ℕ} (up : Fin c → Bool) (i : Fin (d + 1))
    (w : Fin (d + 1) → Fin c × Fin c) :
    wordSign up w = ((bif up (w i).1 then 1 else -1) * (bif up (w i).2 then 1 else -1)) *
      wordSign up fun j => w (i.succAbove j) := by
  unfold wordSign
  exact Fin.prod_univ_succAbove _ i

/-- A sum over the pairs `q.1 < q.2` of edges and over the foot of the pair that stands on the
edge `e` is a sum over the other edge `f` of the pair: the pair is `(e, f)` or `(f, e)`,
according to the order of the two edges. -/
theorem sum_pairs_sum_foot_eq_sum_ne {c : ℕ} {A : Type*} [AddCommMonoid A]
    (X : Fin c × Fin c → Fin c → A) (e : Fin c) :
    (∑ q : Fin c × Fin c, if q.1 < q.2 then
      ∑ β : Bool, if (bif β then q.2 else q.1) = e then X q (bif β then q.1 else q.2) else 0
      else 0) =
      ∑ f, if f ≠ e then X (if e < f then (e, f) else (f, e)) f else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, cond_true, cond_false]
  have h1 : ∀ a b : Fin c, (if a < b then
      (if b = e then X (a, b) a else 0) + (if a = e then X (a, b) b else 0) else 0) =
      (if b = e then (if a < e then X (a, e) a else 0) else 0) +
        (if a = e then (if e < b then X (e, b) b else 0) else 0) := by
    intro a b
    by_cases hb : b = e
    · subst hb
      by_cases ha : a = b
      · subst ha
        simp
      · by_cases hab : a < b <;> simp [ha, hab]
    · by_cases ha : a = e
      · subst ha
        by_cases hab : a < b <;> simp [hb, hab]
      · simp [ha, hb]
  simp only [h1, Finset.sum_add_distrib]
  have h2 : ∀ (y : Fin c) (g : Fin c → A),
      (∑ x, if y = e then g x else 0) = if y = e then ∑ x, g x else 0 := fun y g => by
    split_ifs <;> simp
  simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rcases lt_trichotomy f e with h | h | h
  · simp [h, h.ne, not_lt_of_gt h]
  · subst h
    simp
  · simp [h, h.ne', not_lt_of_gt h]

end Invariance

end Kontsevich
