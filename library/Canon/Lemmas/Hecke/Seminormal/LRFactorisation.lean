/-
The idempotent of two tableaux factors through the matrix units of the Hecke algebra.
-/
import Canon.Lemmas.Hecke.Seminormal.LRTrace
import Canon.Lemmas.Algebra.BlockUnitFamily

/-!
# Factorisation of the Littlewood–Richardson idempotents

The matrix units `E U V` of the Hecke algebra at an admissible parameter form a family of block
matrix units for the shapes of the standard tableaux
(`HeckeAlgebraB.ContentRep.isBlockUnitFamily_matUnit`).

Over a field of characteristic zero, the idempotent `E S S ⊗ E S' S'` of two tableaux `S`, `S'`
is therefore a sum of products `v * u`, where the products `u * v` are diagonal matrix units of
chosen tableaux, one for each shape, and the number of the products for the shape `ν` is the
Littlewood–Richardson number of the shapes of `S`, `S'` and of `ν`
(`HeckeAlgebraB.ContentRep.exists_factorisation_lrIdem`). In every representation of the Hecke
algebra this exhibits the image of the idempotent as a direct sum of copies of the images of
these diagonal matrix units, with the Littlewood–Richardson numbers as multiplicities.
-/

namespace HeckeAlgebraB

namespace ContentRep

open YoungDiagram

/-- The matrix units of the Hecke algebra at an admissible parameter form a family of block
matrix units for the shapes of the standard tableaux. -/
theorem isBlockUnitFamily_matUnit {R : Type*} [CommRing R] {t : Rˣ} (ht : Admissible t) (m : ℕ) :
    IsBlockUnitFamily (Std.shape : Std m → YoungDiagram) (matUnit ht) where
  mul_eq _ _ _ _ h h' := matUnit_mul_matUnit ht h h'
  sum_eq_one := sum_matUnit_self ht m
  eq_zero _ _ h := matUnit_of_shape_ne ht h

/-- **Factorisation of the idempotent of two tableaux.** Over a field of characteristic zero
with an admissible parameter, let `rep` be a system of tableaux with `a + b` cells, one for each
shape. The idempotent `E S S ⊗ E S' S'` of tableaux `S` with `a` cells and `S'` with `b` cells is
a sum of products `v i j * u i j`, where `u i j * v i j` is the diagonal matrix unit of `rep i`,
the other products `u i j * v i' j'` vanish, and the number of the indices `j` for `rep i` is the
Littlewood–Richardson number of the shapes of `S`, `S'` and `rep i`. -/
theorem exists_factorisation_lrIdem {K : Type*} [Field K] [CharZero K] {t : Kˣ}
    (ht : Admissible t) {a b : ℕ} (S : Std a) (S' : Std b) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (rep : ι → Std (a + b))
    (hrep : ∀ T : Std (a + b), ∃! i, (rep i).shape = T.shape) :
    ∃ u v : (i : ι) → Fin (lrNumber S.shape S'.shape (rep i).shape) →
        HeckeAlgebraB K ((t : K) - 1) t (a + b),
      (∀ i j, matUnit ht (rep i) (rep i) * u i j = u i j) ∧
      (∀ i j, v i j * matUnit ht (rep i) (rep i) = v i j) ∧
      (∀ i j i' j', u i j * v i' j' =
        if (⟨i, j⟩ : Σ i, Fin (lrNumber S.shape S'.shape (rep i).shape)) = ⟨i', j'⟩ then
          matUnit ht (rep i) (rep i) else 0) ∧
      ∑ i, ∑ j, v i j * u i j = lrIdem ht S S' := by
  classical
  obtain ⟨r, u, v, hr, -, -, hEu, hvE, huv, hsum⟩ :=
    (isBlockUnitFamily_matUnit ht (a + b)).exists_factorisation_of_idempotent rep hrep
      (seminormalRep ht (a + b)) (eq_sum_matUnit ht) (seminormalRep_apply_of_shape_ne ht)
      (isIdempotentElem_lrIdem ht S S').eq
  obtain rfl : r = fun i => lrNumber S.shape S'.shape (rep i).shape := by
    funext i
    apply Nat.cast_injective (R := K)
    rw [hr i]
    exact blockTrace_lrIdem ht S S' (rep i).shape
  exact ⟨u, v, hEu, hvE, huv, hsum⟩

end ContentRep

end HeckeAlgebraB
