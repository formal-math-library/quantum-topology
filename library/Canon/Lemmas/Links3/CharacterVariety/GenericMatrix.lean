import Canon.Published3.CharacterVariety.RepresentationIdeal
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A generic matrix of determinant one

Let `a`, `b`, `c` be algebraically independent over the domain `k`, in a field. Then every
polynomial relation over `k` between the entries of the matrix of determinant one with the upper row
`a`, `b` and the lower left entry `c` is a multiple of the relation that the determinant is one.
-/

namespace Published3.CharacterVariety

open MvPolynomial

variable {k : Type*} [CommRing k]

/-- The relation that the determinant of a generic `2 × 2` matrix is one. -/
noncomputable def detRelation (k : Type*) [CommRing k] : MvPolynomial (Unit × Fin 2 × Fin 2) k :=
  X ((), 0, 0) * X ((), 1, 1) - X ((), 0, 1) * X ((), 1, 0) - 1

/-- A polynomial differs from its value at `x_i = 0` by a multiple of `x_i`. -/
theorem X_dvd_sub_aeval {τ : Type*} [DecidableEq τ] (i : τ) (f : MvPolynomial τ k) :
    X i ∣ f - aeval (fun j => if j = i then 0 else (X j : MvPolynomial τ k)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa only [map_add, add_sub_add_comm] using dvd_add hp hq
  | mul_X p j hp =>
    rw [map_mul, aeval_X]
    split_ifs with h
    · subst h
      simp
    · rw [← sub_mul]
      exact dvd_mul_of_dvd_left hp _

/-- The upper left entry of a generic matrix of determinant one is no zero divisor modulo the
determinant relation. -/
theorem detRelation_dvd_of_dvd_X_mul [IsDomain k] {f : MvPolynomial (Unit × Fin 2 × Fin 2) k}
    (h : detRelation k ∣ X ((), 0, 0) * f) : detRelation k ∣ f := by
  obtain ⟨g, hg⟩ := h
  set φ : MvPolynomial (Unit × Fin 2 × Fin 2) k →ₐ[k] MvPolynomial (Unit × Fin 2 × Fin 2) k :=
    aeval fun j => if j = ((), 0, 0) then 0 else X j
  have h0 : φ (X ((), 0, 0)) = 0 := by simp [φ]
  have h1 : φ (detRelation k) * φ g = 0 := by rw [← map_mul, ← hg, map_mul, h0, zero_mul]
  have h2 : φ (detRelation k) ≠ 0 := by
    intro h3
    have h4 := congrArg (MvPolynomial.eval fun _ => (0 : k)) h3
    simp [φ, detRelation] at h4
  obtain ⟨q, hq⟩ := X_dvd_sub_aeval (k := k) ((), 0, 0) g
  rw [(mul_eq_zero.1 h1).resolve_left h2, sub_zero] at hq
  refine ⟨q, ?_⟩
  have h5 : (X ((), 0, 0) : MvPolynomial (Unit × Fin 2 × Fin 2) k) * f =
      X ((), 0, 0) * (detRelation k * q) := by
    rw [hg, hq]
    ring
  exact mul_left_cancel₀ (X_ne_zero _) h5

/-- The entries of a `2 × 2` matrix other than the lower right one. -/
def threeEntries : Fin 3 → Unit × Fin 2 × Fin 2 :=
  ![((), 0, 0), ((), 0, 1), ((), 1, 0)]

/-- Modulo the determinant relation, a power of the upper left entry times a given polynomial is a
polynomial in the three entries other than the lower right one. -/
theorem exists_pow_mul_sub_rename (f : MvPolynomial (Unit × Fin 2 × Fin 2) k) :
    ∃ (N : ℕ) (g : MvPolynomial (Fin 3) k),
      detRelation k ∣ X ((), 0, 0) ^ N * f - rename threeEntries g := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add p q hp hq =>
    obtain ⟨N, g, hg⟩ := hp
    obtain ⟨M, h, hh⟩ := hq
    refine ⟨N + M, X 0 ^ M * g + X 0 ^ N * h, ?_⟩
    have e : X ((), 0, 0) ^ (N + M) * (p + q) - rename threeEntries (X 0 ^ M * g + X 0 ^ N * h) =
        X ((), 0, 0) ^ M * (X ((), 0, 0) ^ N * p - rename threeEntries g) +
          X ((), 0, 0) ^ N * (X ((), 0, 0) ^ M * q - rename threeEntries h) := by
      simp only [map_add, map_mul, map_pow, rename_X, threeEntries, Matrix.cons_val_zero]
      ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right hg _) (dvd_mul_of_dvd_right hh _)
  | mul_X p j hp =>
    obtain ⟨N, g, hg⟩ := hp
    have h3 : ∀ i : Fin 3, j = threeEntries i → ∃ (N : ℕ) (g : MvPolynomial (Fin 3) k),
        detRelation k ∣ X ((), 0, 0) ^ N * (p * X j) - rename threeEntries g := by
      rintro i rfl
      refine ⟨N, g * X i, ?_⟩
      have e : X ((), 0, 0) ^ N * (p * X (threeEntries i)) - rename threeEntries (g * X i) =
          (X ((), 0, 0) ^ N * p - rename threeEntries g) * X (threeEntries i) := by
        simp only [map_mul, rename_X]
        ring
      rw [e]
      exact dvd_mul_of_dvd_left hg _
    obtain ⟨⟨⟩, i, j⟩ := j
    fin_cases i <;> fin_cases j
    · exact h3 0 rfl
    · exact h3 1 rfl
    · exact h3 2 rfl
    · refine ⟨N + 1, g * (1 + X 1 * X 2), ?_⟩
      have e : X ((), 0, 0) ^ (N + 1) * (p * X ((), 1, 1)) -
          rename threeEntries (g * (1 + X 1 * X 2)) =
            (X ((), 0, 0) ^ N * p - rename threeEntries g) * (X ((), 0, 0) * X ((), 1, 1)) +
              detRelation k * rename threeEntries g := by
        simp only [map_add, map_mul, map_one, rename_X, threeEntries, detRelation,
          Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
        ring
      exact e ▸ dvd_add (dvd_mul_of_dvd_left hg _) (dvd_mul_right _ _)

/-- If the entries `a`, `b`, `c` are algebraically independent over `k`, then every polynomial
relation over `k` between the entries of the matrix `(a, b; c, d)` of determinant one is a multiple
of the determinant relation. -/
theorem detRelation_dvd_of_aeval_eq_zero [IsDomain k] {Ω : Type*} [CommRing Ω] [Algebra k Ω]
    {a b c d : Ω} (h : AlgebraicIndependent k ![a, b, c]) (hd : a * d - b * c = 1)
    (f : MvPolynomial (Unit × Fin 2 × Fin 2) k)
    (hf : aeval (fun x : Unit × Fin 2 × Fin 2 => !![a, b; c, d] x.2.1 x.2.2) f = 0) :
    detRelation k ∣ f := by
  obtain ⟨N, g, q, hq⟩ := exists_pow_mul_sub_rename f
  have h1 := congrArg (aeval fun x : Unit × Fin 2 × Fin 2 => !![a, b; c, d] x.2.1 x.2.2) hq
  have h2 : aeval (fun x : Unit × Fin 2 × Fin 2 => !![a, b; c, d] x.2.1 x.2.2) (detRelation k) =
      0 := by
    simp [detRelation]
    linear_combination hd
  have h3 : (fun x : Unit × Fin 2 × Fin 2 => !![a, b; c, d] x.2.1 x.2.2) ∘ threeEntries =
      ![a, b, c] := by
    funext i
    fin_cases i <;> rfl
  rw [map_sub, map_mul, hf, mul_zero, map_mul, h2, zero_mul, aeval_rename, h3, zero_sub,
    neg_eq_zero] at h1
  have h4 : g = 0 := h (by rw [h1, map_zero])
  rw [h4, map_zero, sub_zero] at hq
  have h5 : ∀ N : ℕ, detRelation k ∣ X ((), 0, 0) ^ N * f → detRelation k ∣ f := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => exact fun h => ih (detRelation_dvd_of_dvd_X_mul
      (by rwa [← mul_assoc, ← pow_succ']))
  exact h5 N ⟨q, hq⟩

end Published3.CharacterVariety
