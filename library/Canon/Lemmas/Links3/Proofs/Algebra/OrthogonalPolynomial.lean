/-
Plücker coordinates and the orthogonal polynomials of a finite measure.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.CauchyBinet
import Canon.Lemmas.StatementNotions.KhovanovFlow.Jacobi.Orthonormal
import Canon.Published3.Algebra.OrthogonalPolynomial
import Canon.Published3.LinearAlgebra.PluckerCoordinate

/-!
# Plücker coordinates and orthogonal polynomials

For weights `v` and numbers `lam` on a finite set `S`, the proofs have the products
`StatementNotions.KhovanovFlow.plucker` and Heine's formula `StatementNotions.KhovanovFlow.heine`.
These are the official Plücker coordinates of the flag of `v`, `lam * v`, `lam ^ 2 * v`, … and the
official orthogonal polynomials of the measure with the weights `v ^ 2` at the points `lam`.

## Main results

* `Published3.Links.OrthogonalPolynomial.plucker_eq`
* `Published3.Links.OrthogonalPolynomial.heine_eq`
-/

open Finset Matrix Polynomial StatementNotions.KhovanovFlow

namespace Published3.Links.OrthogonalPolynomial

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The determinant of Vandermonde as a product over the smaller indices. -/
theorem det_vandermonde_eq_prod_Iio (w : Fin n → R) :
    (vandermonde w).det = ∏ b, ∏ a ∈ Iio b, (w b - w a) := by
  rw [det_vandermonde]
  exact prod_comm' fun _ _ => by simp

/-- The determinant of Vandermonde with one more number. -/
theorem det_vandermonde_castSucc (w : Fin (n + 1) → R) :
    (vandermonde w).det = (vandermonde fun a => w (Fin.castSucc a)).det *
      ∏ a, (w (Fin.last n) - w (Fin.castSucc a)) := by
  rw [det_vandermonde_eq_prod_Iio, det_vandermonde_eq_prod_Iio, Fin.prod_univ_castSucc]
  have h : Iio (Fin.last n) = univ.map Fin.castSuccEmb := by
    ext a
    simp [Fin.exists_castSucc_eq]
  simp only [Fin.prod_Iio_castSucc, h, prod_map, Fin.coe_castSuccEmb]

variable {ι : Type*} [LinearOrder ι] (lam v : ι → ℝ)

/-- The coordinate of the proofs on the values of an increasing sequence. -/
theorem plucker_map (s : Fin n ↪o ι) : plucker lam v (univ.map s.toEmbedding) =
    (∏ a, v (s a)) * (vandermonde fun a => lam (s a)).det := by
  rw [plucker, prod_map, prod_map, det_vandermonde_eq_prod_Iio]
  congr 1
  refine prod_congr rfl fun b _ => ?_
  rw [filter_map, prod_map]
  refine prod_congr ?_ fun _ _ => rfl
  ext a
  simp

/-- **Plücker coordinates.** The coordinate of the proofs on a set `U` with `n` elements is the
official one of the space spanned by `v`, `lam * v`, …, `lam ^ (n - 1) * v`, with the elements of
`U` in increasing order as columns. -/
theorem plucker_eq {U : Finset ι} (hU : U.card = n) :
    plucker lam v U = pluckerCoordinate (fun (a : Fin n) c => v c * lam c ^ (a : ℕ))
      (U.orderEmbOfFin hU) := by
  conv_lhs => rw [← map_orderEmbOfFin_univ U hU]
  rw [plucker_map, ← det_mul_column]
  rfl

/-- The summand of an increasing sequence in the orthogonal polynomial. -/
theorem det_mul_det_vandermonde (s : Fin n ↪o ι) :
    (Matrix.of fun (a b : Fin n) => C (v (s b) ^ 2 * lam (s b) ^ (a : ℕ))).det *
        (vandermonde (Fin.snoc (fun a => C (lam (s a))) X : Fin (n + 1) → ℝ[X])).det =
      C (plucker lam v (univ.map s.toEmbedding) ^ 2) *
        Lagrange.nodal (univ.map s.toEmbedding) lam := by
  have h : (vandermonde fun a => C (lam (s a))).det = C (vandermonde fun a => lam (s a)).det := by
    rw [RingHom.map_det]
    congr 1
    ext
    simp [vandermonde]
  have h' : (Matrix.of fun (a b : Fin n) => C (v (s b) ^ 2 * lam (s b) ^ (a : ℕ))).det =
      C ((∏ a, v (s a) ^ 2) * (vandermonde fun a => lam (s a)).det) := by
    rw [← det_transpose, ← det_mul_column, RingHom.map_det]
    congr 1
  rw [det_vandermonde_castSucc, h', plucker_map, Lagrange.nodal, prod_map]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, h, prod_pow, map_mul, map_pow, map_prod]
  simp only [RelEmbedding.coe_toEmbedding]
  ring

/-- The increasing sequences in a set are its subsets. -/
theorem sum_orderEmbedding {M : Type*} [AddCommMonoid M] (S : Finset ι) (f : Finset ι → M) :
    ∑ s : Fin n ↪o S, f (univ.map (s.trans (OrderEmbedding.subtype _)).toEmbedding) =
      ∑ U ∈ S.powersetCard n, f U := by
  refine sum_bij' (fun s _ => univ.map (s.trans (OrderEmbedding.subtype _)).toEmbedding)
    (fun U hU => OrderEmbedding.ofStrictMono
      (fun a => ⟨U.orderEmbOfFin (mem_powersetCard.1 hU).2 a,
        (mem_powersetCard.1 hU).1 (U.orderEmbOfFin_mem _ a)⟩)
      fun a b h => (U.orderEmbOfFin (mem_powersetCard.1 hU).2).strictMono h)
    (fun s _ => ?_) (fun _ _ => mem_univ _) (fun s _ => ?_) (fun U hU => ?_) fun _ _ => rfl
  · rw [mem_powersetCard, card_map, card_fin]
    refine ⟨fun c hc => ?_, rfl⟩
    obtain ⟨a, -, rfl⟩ := mem_map.1 hc
    exact (s a).2
  · ext a
    exact (DFunLike.congr_fun (orderEmbOfFin_unique' (f := s.trans (OrderEmbedding.subtype _)) _
      fun a => mem_map_of_mem _ (mem_univ a)) a).symm
  · exact map_orderEmbOfFin_univ U (mem_powersetCard.1 hU).2

/-- **Heine's formula.** The polynomial of the proofs is the official orthogonal polynomial of the
moments of the measure with the weights `v c ^ 2` at the points `lam c`. -/
theorem heine_eq (S : Finset ι) (n : ℕ) :
    heine lam v S n = orthogonalPolynomial (fun k => ∑ c ∈ S, v c ^ 2 * lam c ^ k) n := by
  let A : Matrix (Fin n) S ℝ[X] := Matrix.of fun r c => C (v c ^ 2 * lam c ^ (r : ℕ))
  let B : Matrix S (Fin (n + 1)) ℝ[X] := Matrix.of fun c j => C (lam c) ^ (j : ℕ)
  have hAB (j : Fin (n + 1)) :
      ((hankelMatrix (fun k => C (∑ c ∈ S, v c ^ 2 * lam c ^ k)) (n + 1) (n + 1)).updateRow
        (Fin.last n) fun j => X ^ (j : ℕ)).submatrix (Fin.last n).succAbove j.succAbove =
      (A * B).submatrix id j.succAbove := by
    ext1 r b
    rw [submatrix_apply, Fin.succAbove_last, updateRow_ne (Fin.castSucc_lt_last r).ne,
      submatrix_apply, Matrix.mul_apply, hankelMatrix, Matrix.of_apply, map_sum, ← sum_coe_sort S]
    refine sum_congr rfl fun c _ => ?_
    simp [A, B, pow_add, mul_assoc]
  have hB (s : Fin n ↪o S) (j : Fin (n + 1)) :
      (vandermonde (Fin.snoc (fun a => C (lam (s.trans (OrderEmbedding.subtype _) a))) X :
        Fin (n + 1) → ℝ[X])).submatrix (Fin.last n).succAbove j.succAbove =
          B.submatrix s j.succAbove := by
    ext1 r b
    rw [submatrix_apply, Fin.succAbove_last, vandermonde_apply, Fin.snoc_castSucc]
    rfl
  rw [orthogonalPolynomial, det_succ_row _ (Fin.last n)]
  simp only [hAB, GarsideBaxter.det_submatrix_mul_eq_sum_orderEmbedding, updateRow_self, mul_sum]
  rw [sum_comm, heine, ← sum_orderEmbedding]
  refine sum_congr rfl fun s _ => ?_
  rw [← det_mul_det_vandermonde, det_succ_row _ (Fin.last n), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [vandermonde_apply, Fin.snoc_last, hB]
  exact mul_left_comm _ _ _

end Published3.Links.OrthogonalPolynomial
