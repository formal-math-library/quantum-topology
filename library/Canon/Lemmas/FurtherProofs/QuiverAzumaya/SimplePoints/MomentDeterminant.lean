/-
The determinants of the multiplicative moment map of a quiver.
-/
import Canon.QuantumGroup.QuantumQuiver.MomentMap
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.LinearCombination

/-!
# The determinants of the moment map

The product over the vertices of the determinants of the multiplicative moment map is one.  A
homomorphism of representations intertwines their moment maps.  So if the moment map of a
representation is scalar, the scalars satisfy a condition for the dimensions of every
subrepresentation.

## Main results

* `FurtherProofs.QuiverAzumaya.prod_det_momentProduct`: the product of the determinants.
* `FurtherProofs.QuiverAzumaya.mul_momentProduct`: homomorphisms intertwine the moment maps.
-/

noncomputable section

universe u v

open Matrix

namespace FurtherProofs.QuiverAzumaya

open QuantumGroup SourceTargetQuiver

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀]

section Factors

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B] {d : Q.I₀ → ℕ}

/-- The factors of an arrow between different vertices. -/
theorem exists_factors (c : k) (G : Q.MatrixFamily d B) {e : Q.I₁} (he : Q.s e ≠ Q.t e) :
    ∃ (X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) B)
      (D : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) B), X = G (.inl e) ∧ D = G (.inr e) ∧
        sourceFactor c G e = 1 + c • (X * D) ∧ targetFactor c G e = 1 + c • (D * X) :=
  ⟨G (.inl e), G (.inr e), rfl, rfl, dif_neg he, dif_neg he⟩

end Factors

section Determinant

variable {B : Type*} [CommRing B] {d : Q.I₀ → ℕ}

omit [DecidableEq Q.I₀] in
theorem det_atVertexMatrix {x v : Q.I₀} (h : x = v) (M : Matrix (Fin (d x)) (Fin (d x)) B) :
    (atVertexMatrix h M).det = M.det := by
  subst h
  rfl

variable {k : Type*} [CommRing k] [Algebra k B] (c : k) (G : Q.MatrixFamily d B)
  (Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B)
  (Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B)
  (hs : ∀ e, sourceFactor c G e * Gs e = 1) (ht : ∀ e, targetFactor c G e * Gt e = 1)

/-- The two factors of an arrow between different vertices have the same determinant. -/
theorem det_sourceFactor_eq {e : Q.I₁} (he : Q.s e ≠ Q.t e) :
    (sourceFactor c G e).det = (targetFactor c G e).det := by
  obtain ⟨X, D, -, -, h₁, h₂⟩ := exists_factors c G he
  rw [h₁, h₂, ← Matrix.smul_mul, Matrix.det_one_add_mul_comm, Matrix.mul_smul]

include hs ht in
/-- The product over the vertices of the determinants of the moment matrices of one arrow. -/
theorem prod_det_arrowMoment [Fintype Q.I₀] (e : Q.I₁) :
    ∏ v, (arrowMoment c G Gs Gt v e).det = 1 := by
  have h₁ : (sourceFactor c G e).det * (Gs e).det = 1 := by
    rw [← Matrix.det_mul, hs, Matrix.det_one]
  have h₂ : (targetFactor c G e).det * (Gt e).det = 1 := by
    rw [← Matrix.det_mul, ht, Matrix.det_one]
  by_cases he : Q.s e = Q.t e
  · rw [Finset.prod_eq_single (Q.s e) (fun v _ hv => ?_) (fun h => absurd (Finset.mem_univ _) h)]
    · rw [arrowMoment, dif_pos rfl, dif_pos he.symm]
      simp only [Matrix.det_mul, det_atVertexMatrix]
      linear_combination (targetFactor c G e).det * (Gt e).det * h₁ + h₂
    · rw [arrowMoment, dif_neg (Ne.symm hv), dif_neg fun h => hv (h.symm.trans he.symm),
        Matrix.det_one]
  · rw [Fintype.prod_eq_mul (Q.s e) (Q.t e) he fun v hv => ?_]
    · rw [arrowMoment, dif_pos rfl, dif_neg (Ne.symm he), arrowMoment, dif_neg he, dif_pos rfl,
        det_atVertexMatrix, det_atVertexMatrix, ← det_sourceFactor_eq c G he, mul_comm, h₁]
    · rw [arrowMoment, dif_neg (Ne.symm hv.1), dif_neg (Ne.symm hv.2), Matrix.det_one]

variable [LinearOrder Q.I₁] [Fintype Q.I₁]

/-- The determinant of the ordered product. -/
theorem det_momentProduct (v : Q.I₀) :
    (momentProduct c G Gs Gt v).det = ∏ e, (arrowMoment c G Gs Gt v e).det := by
  rw [momentProduct, ← Matrix.coe_detMonoidHom, map_list_prod, List.map_map,
    ((List.reverse_perm _).trans (Finset.sort_perm_toList _ _) |>.map _).prod_eq,
    Finset.prod_map_toList]
  rfl

include hs ht in
/-- **The determinants of the moment map have product one.** -/
theorem prod_det_momentProduct [Fintype Q.I₀] :
    ∏ v, (momentProduct c G Gs Gt v).det = 1 := by
  simp only [det_momentProduct]
  rw [Finset.prod_comm]
  exact Finset.prod_eq_one fun e _ => prod_det_arrowMoment c G Gs Gt hs ht e

end Determinant

section Intertwine

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B] {d d' : Q.I₀ → ℕ} (c : k)
  {G : Q.MatrixFamily d B} {G' : Q.MatrixFamily d' B}
  {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
  {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B}
  {Gs' : ∀ e, Matrix (Fin (d' (Q.s e))) (Fin (d' (Q.s e))) B}
  {Gt' : ∀ e, Matrix (Fin (d' (Q.t e))) (Fin (d' (Q.t e))) B}
  {T : ∀ v, Matrix (Fin (d' v)) (Fin (d v)) B}

omit [DecidableEq Q.I₀] in
/-- Matrices between equal vertices that `T` intertwines, read as square ones. -/
theorem mul_submatrix_cast {x y : Q.I₀} (h : x = y) {A : Matrix (Fin (d x)) (Fin (d y)) B}
    {A' : Matrix (Fin (d' x)) (Fin (d' y)) B} (hA : T x * A = A' * T y) :
    T x * A.submatrix id (Fin.cast (congrArg d h)) =
      A'.submatrix id (Fin.cast (congrArg d' h)) * T x := by
  subst h
  exact hA

omit [DecidableEq Q.I₀] in
/-- Square matrices that `T` intertwines, read at an equal vertex. -/
theorem mul_atVertexMatrix {x v : Q.I₀} (h : x = v) {M : Matrix (Fin (d x)) (Fin (d x)) B}
    {M' : Matrix (Fin (d' x)) (Fin (d' x)) B} (hM : T x * M = M' * T x) :
    T v * atVertexMatrix h M = atVertexMatrix h M' * T v := by
  subst h
  exact hM

/-- If `T` intertwines two matrices, it intertwines their inverses. -/
theorem mul_eq_mul_of_inverse {m n : ℕ} {T : Matrix (Fin m) (Fin n) B}
    {M N : Matrix (Fin n) (Fin n) B} {M' N' : Matrix (Fin m) (Fin m) B} (h : T * M = M' * T)
    (hN : M * N = 1) (hN' : N' * M' = 1) : T * N = N' * T := by
  calc T * N = N' * M' * T * N := by rw [hN', Matrix.one_mul]
    _ = N' * (T * M) * N := by rw [h, Matrix.mul_assoc N' M' T]
    _ = N' * T := by rw [Matrix.mul_assoc N', Matrix.mul_assoc T, hN, Matrix.mul_one]

/-- If `T` intertwines two pairs of matrices, it intertwines their products. -/
theorem mul_mul_eq_mul {m n : ℕ} {T : Matrix (Fin m) (Fin n) B} {M N : Matrix (Fin n) (Fin n) B}
    {M' N' : Matrix (Fin m) (Fin m) B} (h : T * M = M' * T) (h' : T * N = N' * T) :
    T * (M * N) = M' * N' * T := by
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, h', Matrix.mul_assoc]

section Arrow

variable {e : Q.I₁}
  (hl : T (Q.doubledSource (.inl e)) * G (.inl e) = G' (.inl e) * T (Q.doubledTarget (.inl e)))
  (hr : T (Q.doubledSource (.inr e)) * G (.inr e) = G' (.inr e) * T (Q.doubledTarget (.inr e)))

include hl hr

/-- If `T` intertwines the matrices of an arrow, it intertwines the factors at its source. -/
theorem mul_sourceFactor :
    T (Q.s e) * sourceFactor c G e = sourceFactor c G' e * T (Q.s e) := by
  by_cases he : Q.s e = Q.t e
  · simp only [sourceFactor, dif_pos he]
    exact mul_submatrix_cast he hl
  · obtain ⟨X, D, hX, hD, h, -⟩ := exists_factors c G he
    obtain ⟨X', D', hX', hD', h', -⟩ := exists_factors c G' he
    have h₁ : T (Q.s e) * X = X' * T (Q.t e) := by subst hX hX'; exact hl
    have h₂ : T (Q.t e) * D = D' * T (Q.s e) := by subst hD hD'; exact hr
    rw [h, h', Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, ← Matrix.mul_assoc, h₁, Matrix.mul_assoc, h₂, Matrix.mul_assoc]

/-- If `T` intertwines the matrices of an arrow, it intertwines the factors at its target. -/
theorem mul_targetFactor :
    T (Q.t e) * targetFactor c G e = targetFactor c G' e * T (Q.t e) := by
  by_cases he : Q.s e = Q.t e
  · simp only [targetFactor, dif_pos he]
    exact mul_submatrix_cast he.symm hr
  · obtain ⟨X, D, hX, hD, -, h⟩ := exists_factors c G he
    obtain ⟨X', D', hX', hD', -, h'⟩ := exists_factors c G' he
    have h₁ : T (Q.s e) * X = X' * T (Q.t e) := by subst hX hX'; exact hl
    have h₂ : T (Q.t e) * D = D' * T (Q.s e) := by subst hD hD'; exact hr
    rw [h, h', Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, ← Matrix.mul_assoc, h₂, Matrix.mul_assoc, h₁, Matrix.mul_assoc]

/-- If `T` intertwines the matrices of an arrow, it intertwines its moment matrices. -/
theorem mul_arrowMoment (hs : sourceFactor c G e * Gs e = 1) (ht : targetFactor c G e * Gt e = 1)
    (hs' : Gs' e * sourceFactor c G' e = 1) (ht' : Gt' e * targetFactor c G' e = 1) (v : Q.I₀) :
    T v * arrowMoment c G Gs Gt v e = arrowMoment c G' Gs' Gt' v e * T v := by
  have h₁ := mul_sourceFactor c hl hr
  have h₂ := mul_targetFactor c hl hr
  have h₃ := mul_eq_mul_of_inverse h₁ hs hs'
  have h₄ := mul_eq_mul_of_inverse h₂ ht ht'
  unfold arrowMoment
  split_ifs with h h'
  · exact mul_mul_eq_mul (mul_mul_eq_mul (mul_mul_eq_mul (mul_atVertexMatrix h' h₂)
      (mul_atVertexMatrix h h₃)) (mul_atVertexMatrix h' h₄)) (mul_atVertexMatrix h h₁)
  · exact mul_atVertexMatrix h h₃
  · exact mul_atVertexMatrix _ h₂
  · rw [Matrix.mul_one, Matrix.one_mul]

end Arrow

/-- **A homomorphism of representations intertwines the moment maps.** -/
theorem mul_momentProduct [LinearOrder Q.I₁] [Fintype Q.I₁]
    (hT : ∀ x, T (Q.doubledSource x) * G x = G' x * T (Q.doubledTarget x))
    (hs : ∀ e, sourceFactor c G e * Gs e = 1) (ht : ∀ e, targetFactor c G e * Gt e = 1)
    (hs' : ∀ e, Gs' e * sourceFactor c G' e = 1) (ht' : ∀ e, Gt' e * targetFactor c G' e = 1)
    (v : Q.I₀) :
    T v * momentProduct c G Gs Gt v = momentProduct c G' Gs' Gt' v * T v := by
  unfold momentProduct
  induction (Finset.univ : Finset Q.I₁).sort.reverse with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact mul_mul_eq_mul (mul_arrowMoment c (hT (.inl e)) (hT (.inr e)) (hs e) (ht e) (hs' e)
      (ht' e) v) ih

end Intertwine

end FurtherProofs.QuiverAzumaya

end
