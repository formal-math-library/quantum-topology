import Canon.Lemmas.FockGoncharov.PositiveValue
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Matrices of rational functions with positive values at a point

A rational function in variables indexed by `E` may have a positive value at a point with
rational coordinates (`FockGoncharov.HasPositiveValue`). The entries of the matrices that occur
in the canonical functions of Fock and Goncharov are such functions or zero. This file follows
the two cases through sums, products and products of matrices with two rows and two columns, so
that the trace of a product of such matrices with positive diagonal entries is seen to have a
positive value.

## Main definitions

* `FockGoncharov.ZeroOrValue v f c`: the function `f` and the number `c` are both zero, or `f`
  has the positive value `c` at `v`.
* `FockGoncharov.MatrixValue v M N`: the entries of `M` are zero or have positive values at
  `v`, the entries of `N`, and the diagonal entries of `N` are positive.

The last lemma, `FockGoncharov.prod_image_pair`, is about products over a finite set of pairs
of a name and a value.
-/

namespace FockGoncharov

variable {E : Type*} {v : E → ℚ}

/-- The rational function `f` and the number `c` are both zero, or `f` has the positive value
`c` at the point `v`. -/
def ZeroOrValue (v : E → ℚ) (f : FractionRing (MvPolynomial E ℤ)) (c : ℚ) : Prop :=
  (f = 0 ∧ c = 0) ∨ HasPositiveValue v f c

namespace ZeroOrValue

variable {f g : FractionRing (MvPolynomial E ℤ)} {c c' : ℚ}

/-- In both cases the number is not negative. -/
theorem nonneg (h : ZeroOrValue v f c) : 0 ≤ c := by
  rcases h with ⟨-, rfl⟩ | h
  · exact le_rfl
  · exact h.pos.le

/-- When the number is positive, the function has this positive value. -/
theorem value (h : ZeroOrValue v f c) (hc : 0 < c) : HasPositiveValue v f c := by
  rcases h with ⟨-, rfl⟩ | h
  · exact absurd hc (lt_irrefl 0)
  · exact h

/-- The sum of two functions that are zero or have positive values. -/
theorem add (h : ZeroOrValue v f c) (h' : ZeroOrValue v g c') :
    ZeroOrValue v (f + g) (c + c') := by
  rcases h with ⟨rfl, rfl⟩ | h
  · rwa [zero_add, zero_add]
  · rcases h' with ⟨rfl, rfl⟩ | h'
    · rw [add_zero, add_zero]
      exact Or.inr h
    · exact Or.inr (h.add h')

/-- The product of two functions that are zero or have positive values. -/
theorem mul (h : ZeroOrValue v f c) (h' : ZeroOrValue v g c') :
    ZeroOrValue v (f * g) (c * c') := by
  rcases h with ⟨rfl, rfl⟩ | h
  · exact Or.inl ⟨zero_mul _, zero_mul _⟩
  · rcases h' with ⟨rfl, rfl⟩ | h'
    · exact Or.inl ⟨mul_zero _, mul_zero _⟩
    · exact Or.inr (h.mul h')

end ZeroOrValue

/-- The entries of the matrix `M` of rational functions are zero or have positive values at
the point `v`, these are the entries of the matrix `N` of numbers, and the diagonal entries of
`N` are positive. -/
def MatrixValue (v : E → ℚ) (M : Matrix (Fin 2) (Fin 2) (FractionRing (MvPolynomial E ℤ)))
    (N : Matrix (Fin 2) (Fin 2) ℚ) : Prop :=
  (∀ i j, ZeroOrValue v (M i j) (N i j)) ∧ ∀ i, 0 < N i i

namespace MatrixValue

variable {M M' : Matrix (Fin 2) (Fin 2) (FractionRing (MvPolynomial E ℤ))}
  {N N' : Matrix (Fin 2) (Fin 2) ℚ}

/-- The unit matrix and its values. -/
theorem one : MatrixValue v (1 : Matrix (Fin 2) (Fin 2) (FractionRing (MvPolynomial E ℤ))) 1 := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · by_cases h : i = j
    · subst h
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
      exact Or.inr hasPositiveValue_one
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne h]
      exact Or.inl ⟨rfl, rfl⟩
  · rw [Matrix.one_apply_eq]
    exact one_pos

/-- The product of two matrices with values: its diagonal entries are positive because all the
entries are non-negative. -/
theorem mul (h : MatrixValue v M N) (h' : MatrixValue v M' N') :
    MatrixValue v (M * M') (N * N') := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    exact ((h.1 i 0).mul (h'.1 0 j)).add ((h.1 i 1).mul (h'.1 1 j))
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    have n := fun i j => (h.1 i j).nonneg
    have n' := fun i j => (h'.1 i j).nonneg
    fin_cases i
    · exact add_pos_of_pos_of_nonneg (mul_pos (h.2 0) (h'.2 0)) (mul_nonneg (n 0 1) (n' 1 0))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (n 1 0) (n' 0 1)) (mul_pos (h.2 1) (h'.2 1))

/-- The powers of a matrix with values. -/
theorem pow (h : MatrixValue v M N) (n : ℕ) : MatrixValue v (M ^ n) (N ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

/-- The trace of a matrix with values has a positive value, the trace of the matrix of the
values. -/
theorem hasPositiveValue_trace (h : MatrixValue v M N) : HasPositiveValue v M.trace N.trace := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
  exact ((h.1 0 0).value (h.2 0)).add ((h.1 1 1).value (h.2 1))

/-- A matrix given by its four entries, the diagonal ones with positive values. -/
theorem of {a b c d : FractionRing (MvPolynomial E ℤ)} {a' b' c' d' : ℚ}
    (ha : HasPositiveValue v a a') (hb : ZeroOrValue v b b') (hc : ZeroOrValue v c c')
    (hd : HasPositiveValue v d d') : MatrixValue v !![a, b; c, d] !![a', b'; c', d'] := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j
    · exact Or.inr ha
    · exact hb
    · exact hc
    · exact Or.inr hd
  · fin_cases i
    · exact ha.pos
    · exact hd.pos

end MatrixValue

/-- The product, over the pairs of a name and a value of the elements of a finite set, of the
values, when elements with the same name have the same value: it is the product of the values
over any set of representatives of the names. The decision procedure for the equality of pairs
is an argument, so that the lemma applies to the one that a definition uses. -/
theorem prod_image_pair {α β M : Type*} [DecidableEq β] [CommMonoid M]
    (dec : DecidableEq (β × M)) {s u : Finset α} (c : α → β) (t : α → M)
    (h : ∀ a ∈ s, ∀ b ∈ s, c a = c b → t a = t b) (hu : u ⊆ s) (hinj : Set.InjOn c u)
    (himg : u.image c = s.image c) :
    ∏ p ∈ @Finset.image _ _ dec (fun a => (c a, t a)) s, p.2 = ∏ a ∈ u, t a := by
  have h1 : @Finset.image _ _ dec (fun a => (c a, t a)) s =
      @Finset.image _ _ dec (fun a => (c a, t a)) u := by
    ext p
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hm : c a ∈ u.image c := himg ▸ Finset.mem_image_of_mem c ha
      obtain ⟨b, hb, hbc⟩ := Finset.mem_image.1 hm
      exact ⟨b, hb, by rw [hbc, h b (hu hb) a ha hbc]⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, hu ha, rfl⟩
  rw [h1, Finset.prod_image]
  intro a ha b hb hab
  exact hinj ha hb (congrArg Prod.fst hab)

end FockGoncharov
