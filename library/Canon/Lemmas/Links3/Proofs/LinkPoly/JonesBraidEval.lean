import Canon.Lemmas.LinkPoly.JonesBraidEval

/-!
# The Turaev representation on trees of Laurent polynomials

The evaluation of the Jones polynomial of a closed braid keeps a row vector of the `m`-th tensor
power of the two-dimensional representation of quantum `sl₂` as a binary tree
(`Braid.JonesEval.PT`) and lets the letters of a braid word act on such trees
(`Braid.JonesEval.PT.appTop`, `Braid.JonesEval.PT.app`, `Braid.JonesEval.run`).  This file proves
that this action is the official one: the action on row vectors of the operator
`ColoredJones.braidMatrix` of the word at the colour `2`, times the power of `T` that removes the
negative exponents.

## Main results

* `Published3.Links.JonesEval.rowVector_appTop`, `Published3.Links.JonesEval.rowVector_app`,
  `Published3.Links.JonesEval.rowVector_run`: the three actions on trees.
* `Published3.Links.JonesEval.braidMatrix_two_apply`: every entry of the official operator of a
  word, read off from the action of the word on the tree of a basis vector.
-/

open LaurentPolynomial

namespace Published3.Links.JonesEval

open Braid.JonesEval

/-- The row vector of the `m`-th tensor power that is held by a tree: its coefficient at the basis
vector `a` is the polynomial in `T²` that the tree holds at the place `a`. -/
noncomputable def rowVector (m : ℕ) (t : PT) : (Fin m → Fin 2) → ℤ[T;T⁻¹] :=
  fun a => interp (T 2) (t.getAt (pf a) 0)

/-- **The action of a word.**  Running a braid word on a tree is the official action of the word on
the row vector of the tree, times a factor `T` for every generator and `T³` for every inverse of a
generator. -/
theorem rowVector_run {m : ℕ} (w : List (Fin (m - 1) × Bool)) (t : PT) :
    rowVector m (run (letters w) t) =
      (T (weight (letters w)) : ℤ[T;T⁻¹]) •
        Matrix.vecMul (rowVector m t) (ColoredJones.braidMatrix 2 m w) := by
  funext a
  have h := vecMul_braidMatrix_two w 0 t (rowVector m t) (fun b => by simp [rowVector]) a
  rw [Pi.smul_apply, smul_eq_mul, h, ← mul_assoc, ← T_add, zero_sub, add_neg_cancel, T_zero,
    one_mul]
  rfl

/-- **The action of a letter.**  The action on trees of the generator `σ_i`, or of its inverse, is
the official action of this generator on the row vector of the tree, times `T` or `T³`. -/
theorem rowVector_app {m : ℕ} (i : Fin (m - 1)) (ε : Bool) (t : PT) :
    rowVector m (PT.app ε i t) =
      (T (bif ε then 1 else 3) : ℤ[T;T⁻¹]) •
        Matrix.vecMul (rowVector m t) (ColoredJones.braidMatrix 2 m [(i, ε)]) := by
  simpa [letters, run, weight] using rowVector_run [(i, ε)] t

/-- **The action on the first two tensor factors.**  The action on trees of the `R`-matrix, or of
its inverse, on the first two factors is the official action of the first generator, or of its
inverse, times `T` or `T³`. -/
theorem rowVector_appTop (m : ℕ) (ε : Bool) (t : PT) :
    rowVector (m + 2) (PT.appTop ε t) =
      (T (bif ε then 1 else 3) : ℤ[T;T⁻¹]) •
        Matrix.vecMul (rowVector (m + 2) t)
          (ColoredJones.braidMatrix 2 (m + 2) [((0 : Fin (m + 1)), ε)]) :=
  rowVector_app (m := m + 2) (0 : Fin (m + 1)) ε t

/-- The tree of a basis vector holds this basis vector. -/
theorem rowVector_basisAt {m : ℕ} (a : Fin m → Fin 2) :
    rowVector m (PT.basisAt (pf a) 0 m) = Pi.single a 1 := by
  funext b
  rw [rowVector, PT.getAt_basisAt]
  by_cases hb : b = a
  · subst hb
    rw [if_pos fun _ _ _ => rfl]
    simp
  · rw [if_neg, Pi.single_eq_of_ne hb, interp_nil]
    intro h
    refine hb (funext fun j => fin_two_eq_of_decide _ _ ?_)
    simpa [pf] using h j.val (Nat.zero_le _) (by simp)

/-- **The official operator from the action on trees.**  The entry in row `a` and column `b` of the
operator of a word is the coefficient at `b` of the tree that the word makes of the basis vector
`a`, divided by the power of `T` that the action on trees adds. -/
theorem braidMatrix_two_apply {m : ℕ} (w : List (Fin (m - 1) × Bool)) (a b : Fin m → Fin 2) :
    ColoredJones.braidMatrix 2 m w a b =
      T (-weight (letters w)) *
        rowVector m (run (letters w) (PT.basisAt (pf a) 0 m)) b := by
  rw [rowVector_run, rowVector_basisAt, Matrix.single_one_vecMul, Pi.smul_apply, smul_eq_mul,
    ← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]
  rfl

end Published3.Links.JonesEval
