import Canon.Lemmas.Graph.Classed.Basic
import Canon.Lemmas.Graph.TutteOrbit

/-!
# A list of uniform moves that leads to a good point of a hyperbola

An edge with the pair of weights `(P, F)` of `Graph.tutteSum a b` sits at the point
`(1 + (a - 1) * F / P, 1 + (b - 1) * P / F)` of the hyperbola of `(a, b)` in the Tutte plane.
Composing an edge `k` times with itself in parallel multiplies the second coordinate of its
point `k` times with itself, and composing it in series does the same to the first coordinate:
these are the thickenings and stretches `Graph.TutteMove.Step`. So the orbit lemma gives, for
every point `(a, b)` off the hyperbola `(a - 1) * (b - 1) = 1` that is not special, a list of
uniform moves whose weights sit at a point with a coordinate that is nonzero and no root of
unity: `Graph.exists_moveWeight_good`. On the two lines `a = 1` and `b = 1` one stretch, resp.
one thickening, by `1`, `2` or `3` does it.
-/

namespace Graph

open Finset

section Iterate

variable {R : Type*} [CommRing R]

/-- An edge with the weights `(P, F)` composed with itself `j + 1` times in parallel; `b'`
stands for `1 + (b - 1) * P / F`. -/
theorem iterate_parWeight (b P F b' : R) (hb' : F * b' = F + (b - 1) * P) (j : ℕ) :
    (parWeight b (P, F))^[j] (P, F) = (F ^ j * P * ∑ i ∈ range (j + 1), b' ^ i, F ^ (j + 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Finset.sum_range_succ' _ (j + 1)]
    have hS : ∑ i ∈ range (j + 1), b' ^ (i + 1) = b' * ∑ i ∈ range (j + 1), b' ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => pow_succ' _ _
    rw [hS]
    refine Prod.ext ?_ ?_
    · simp only [parWeight]
      linear_combination (-(F ^ j * P * ∑ i ∈ range (j + 1), b' ^ i)) * hb'
    · simp only [parWeight]
      ring

/-- An edge with the weights `(P, F)` composed with itself `j + 1` times in series; `a'` stands
for `1 + (a - 1) * F / P`. -/
theorem iterate_serWeight (a P F a' : R) (ha' : P * a' = P + (a - 1) * F) (j : ℕ) :
    (serWeight a (P, F))^[j] (P, F) = (P ^ (j + 1), P ^ j * F * ∑ i ∈ range (j + 1), a' ^ i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Finset.sum_range_succ' _ (j + 1)]
    have hS : ∑ i ∈ range (j + 1), a' ^ (i + 1) = a' * ∑ i ∈ range (j + 1), a' ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => pow_succ' _ _
    rw [hS]
    refine Prod.ext ?_ ?_
    · simp only [serWeight]
      ring
    · simp only [serWeight]
      linear_combination (-(P ^ j * F * ∑ i ∈ range (j + 1), a' ^ i)) * ha'

end Iterate

variable {K : Type*} [Field K]

/-- A chain of thickenings and stretches from `(a, b)` to a point `p` is a list of uniform
moves whose weights `(P, F)` are nonzero and sit at `p`. -/
theorem exists_moveWeight_of_reflTransGen_step {a b : K} {p : K × K}
    (h : Relation.ReflTransGen TutteMove.Step (a, b) p) :
    ∃ L : List (Bool × ℕ), (moveWeight a b L).1 ≠ 0 ∧ (moveWeight a b L).2 ≠ 0 ∧
      p = (1 + (a - 1) * (moveWeight a b L).2 / (moveWeight a b L).1,
        1 + (b - 1) * (moveWeight a b L).1 / (moveWeight a b L).2) := by
  induction h with
  | refl => exact ⟨[], by simp [moveWeight], by simp [moveWeight], by simp [moveWeight]⟩
  | tail _ hstep ih =>
    obtain ⟨L, hP, hF, rfl⟩ := ih
    rcases hw : moveWeight a b L with ⟨P, F⟩
    simp only [hw] at hP hF hstep ⊢
    cases hstep with
    | thicken a' b' k hk =>
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by
        rcases k with _ | k
        · simp at hk
        · rfl⟩
      have hb' : F * (1 + (b - 1) * P / F) = F + (b - 1) * P := by
        field_simp
      have hw' : moveWeight a b ((false, j + 1) :: L) =
          (F ^ j * P * ∑ i ∈ range (j + 1), (1 + (b - 1) * P / F) ^ i, F ^ (j + 1)) := by
        simp only [moveWeight, List.foldr_cons] at hw ⊢
        rw [hw]
        exact iterate_parWeight b P F _ hb' j
      refine ⟨(false, j + 1) :: L, ?_, ?_, ?_⟩
      · rw [hw']
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hF) hP) hk
      · rw [hw']
        exact pow_ne_zero _ hF
      · have hg : (1 + (b - 1) * P / F) ^ (j + 1) =
            (∑ i ∈ range (j + 1), (1 + (b - 1) * P / F) ^ i) * ((b - 1) * P / F) + 1 := by
          linear_combination -geom_sum_mul (1 + (b - 1) * P / F) (j + 1)
        rw [hw', hg]
        generalize ∑ i ∈ range (j + 1), (1 + (b - 1) * P / F) ^ i = S at hk
        refine Prod.ext ?_ ?_
        · simp only
          field_simp
          ring
        · simp only
          field_simp
          ring
    | stretch a' b' k hk =>
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by
        rcases k with _ | k
        · simp at hk
        · rfl⟩
      have ha' : P * (1 + (a - 1) * F / P) = P + (a - 1) * F := by
        field_simp
      have hw' : moveWeight a b ((true, j + 1) :: L) =
          (P ^ (j + 1), P ^ j * F * ∑ i ∈ range (j + 1), (1 + (a - 1) * F / P) ^ i) := by
        simp only [moveWeight, List.foldr_cons] at hw ⊢
        rw [hw]
        exact iterate_serWeight a P F _ ha' j
      refine ⟨(true, j + 1) :: L, ?_, ?_, ?_⟩
      · rw [hw']
        exact pow_ne_zero _ hP
      · rw [hw']
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hP) hF) hk
      · have hg : (1 + (a - 1) * F / P) ^ (j + 1) =
            (∑ i ∈ range (j + 1), (1 + (a - 1) * F / P) ^ i) * ((a - 1) * F / P) + 1 := by
          linear_combination -geom_sum_mul (1 + (a - 1) * F / P) (j + 1)
        rw [hw', hg]
        generalize ∑ i ∈ range (j + 1), (1 + (a - 1) * F / P) ^ i = S at hk
        refine Prod.ext ?_ ?_
        · simp only
          field_simp
          ring
        · simp only
          field_simp
          ring

/-- **A list of uniform moves to a good point.** From a point `(a, b)` off the hyperbola
`(a - 1) * (b - 1) = 1` that is not special, a list of uniform moves leads to a point
`(a', b')` of the same hyperbola, `a' = 1 + (a - 1) * F / P`, `b' = 1 + (b - 1) * P / F` for the
weights `(P, F)` of the moves, with `b ≠ 1` and `b'` nonzero and no root of unity, or `a ≠ 1`
and `a'` nonzero and no root of unity. -/
theorem exists_moveWeight_good (ι : K →+* ℂ) (a b : K) (hq : (a - 1) * (b - 1) ≠ 1)
    (hs : (ι a, ι b) ∉ tutteSpecialPoints) :
    ∃ L : List (Bool × ℕ), (moveWeight a b L).1 ≠ 0 ∧ (moveWeight a b L).2 ≠ 0 ∧
      ((b ≠ 1 ∧ 1 + (b - 1) * (moveWeight a b L).1 / (moveWeight a b L).2 ≠ 0 ∧
          ¬ IsOfFinOrder (1 + (b - 1) * (moveWeight a b L).1 / (moveWeight a b L).2)) ∨
        (a ≠ 1 ∧ 1 + (a - 1) * (moveWeight a b L).2 / (moveWeight a b L).1 ≠ 0 ∧
          ¬ IsOfFinOrder (1 + (a - 1) * (moveWeight a b L).2 / (moveWeight a b L).1))) := by
  obtain ⟨p, hp, hg⟩ := TutteMove.exists_reflTransGen_step_good ι a b hq hs
  obtain ⟨L, hP, hF, rfl⟩ := exists_moveWeight_of_reflTransGen_step hp
  exact ⟨L, hP, hF, hg.symm⟩

end Graph
