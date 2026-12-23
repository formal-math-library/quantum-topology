/-
The triangular factors of the quantum moment matrices.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.BlockDiagonal
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Exchange
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.IntertwineOperators
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.MomentNormalise

/-!
# The triangular factors of the quantum moment matrices

Let `D_q(Mat(Q, d))°` act on a space so that the corner blocks of the moment matrices are
invertible.  Their lower triangular factors, corrected by a power of the diagonal, move across the
matrices of the arrows with the R-matrices.
-/

noncomputable section

universe u v

namespace FurtherTheory.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver
open scoped Kronecker

variable {k : Type*} [Field k] {q : kˣ} {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {B : Type*} [Ring B] [Algebra k B]
  (π : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[k] B)

/-- The values of `Λ^+_v` are lower triangular. -/
theorem lower_detLambdaHom (v : Q.I₀) (a : DetLocalizedQuantumQuiverAlgebra q Q d) :
    ((detLambdaHom q Q d v true a).map π).BlockTriangular OrderDual.toDual := fun i j hij => by
  rw [Matrix.map_apply, blockTriangular_detLambdaHom v true true (.inl rfl) a, map_zero]
  simpa [side] using hij

/-- The values of `Λ^-_v` are upper triangular. -/
theorem upper_detLambdaHom (v : Q.I₀) (a : DetLocalizedQuantumQuiverAlgebra q Q d) :
    ((detLambdaHom q Q d v false a).map π).BlockTriangular id := fun i j hij => by
  rw [Matrix.map_apply, blockTriangular_detLambdaHom v false false (.inl rfl) a, map_zero]
  simpa [side] using hij

variable [Fintype Q.I₁]

/-- The images of the moment matrices. -/
abbrev momentValue (v : Q.I₀) : Matrix (Fin (d v)) (Fin (d v)) B :=
  (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v).map π

/-- The moment matrices are transformed by blocks. -/
theorem isGauged_momentMap (v w : Q.I₀) (σ : Bool) : IsGauged (detLambdaHom q Q d v σ)
    (vertexFamily d v (glBlock q (d v) σ) w) (vertexFamily d v (glBlock q⁻¹ (d v) σ) w)
    (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d w) := by
  simpa using isGauged_detLambdaHom_momentShift (q := q) (Q := Q) (d := d) v σ w 0

section Factor

variable {π} {v : Q.I₀} {U U' L L' : Matrix (Fin (d v)) (Fin (d v)) B}
  (h : IsUpperLower (momentValue π v) U U' L L')
include h

/-- The factors make the values of `Λ^±_v` diagonal. -/
theorem conj_detLambdaHom (a : DetLocalizedQuantumQuiverAlgebra q Q d) :
    L * (detLambdaHom q Q d v true a).map π * L' =
        Matrix.diagonal (fun i => π (detLambdaHom q Q d v true a i i)) ∧
      U' * (detLambdaHom q Q d v false a).map π * U =
        Matrix.diagonal fun i => π (detLambdaHom q Q d v true a i i) := by
  refine h.conj_eq_diagonal (lower_detLambdaHom π v a) (upper_detLambdaHom π v a) ?_
  exact Matrix.map_mul.symm.trans ((congrArg (fun M => M.map π)
    (momentMap_mul_detLambdaHom (q := q) (Q := Q) v a)).trans Matrix.map_mul)

/-- The diagonal entries of the upper factor intertwine those of `Λ^±_v`. -/
theorem diagonal_mul_detLambdaHom (a : DetLocalizedQuantumQuiverAlgebra q Q d) (i : Fin (d v)) :
    U i i * π (detLambdaHom q Q d v true a i i) =
      π (detLambdaHom q Q d v false a i i) * U i i := by
  have e := congrArg (U * ·) (conj_detLambdaHom h a).2
  simp only [← Matrix.mul_assoc, h.mul_upper', Matrix.one_mul] at e
  have e' := congrFun (congrFun e i) i
  rw [mul_apply_self_of_upper (upper_detLambdaHom π v a) h.upper, Matrix.mul_diagonal] at e'
  exact e'.symm

omit h in
/-- An element that crosses another one by a scalar does so for its powers. -/
theorem pow_mul_of_smul {x y : B} {c : k} (hxy : x * y = c • (y * x)) (n : ℕ) :
    x ^ n * y = c ^ n • (y * x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, hxy, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_succ', ← pow_succ]

variable {r c : Q.I₀} {P : Matrix (Fin (d r)) (Fin (d c)) (DetLocalizedQuantumQuiverAlgebra q Q d)}
  (hP : ∀ σ, IsGauged (detLambdaHom q Q d v σ) (vertexFamily d v (glBlock q (d v) σ) r)
    (vertexFamily d v (glBlock q⁻¹ (d v) σ) c) P)
include hP

/-- The diagonal entries of the upper factor cross the matrix of an arrow by the inverse square of
its weight. -/
theorem diagonal_mul_apply (i : Fin (d v)) (a : Fin (d r)) (b : Fin (d c)) :
    U i i * π (P a b) =
      (((legWeight q i r a * (legWeight q i c b)⁻¹)⁻¹ ^ 2 : kˣ) : k) • (π (P a b) * U i i) := by
  have e := diagonal_mul_detLambdaHom h (P a b) i
  rw [IsGauged.apply_self (hP true), IsGauged.apply_self (hP false)] at e
  simp only [if_true, Bool.false_eq_true, if_false, map_smul, mul_smul_comm, smul_mul_assoc] at e
  set w := legWeight q i r a * (legWeight q i c b)⁻¹ with hw
  have hw' : legWeight q i c b * (legWeight q i r a)⁻¹ = w⁻¹ := by
    rw [hw, _root_.mul_inv_rev, inv_inv]
  rw [hw'] at e
  calc U i i * π (P a b) = ((w⁻¹ : kˣ) : k) • ((w : k) • (U i i * π (P a b))) := by
        rw [smul_smul, Units.inv_mul, one_smul]
    _ = _ := by rw [e, smul_smul, ← Units.val_mul, ← sq]

omit hP in
/-- The diagonal entries of the upper factor commute. -/
theorem commute_diagonal (i j : Fin (d v)) : Commute (U i i) (U j j) := by
  set X : Matrix (Fin (d v)) (Fin (d v)) B := Matrix.diagonal fun b =>
    ((legWeight q i v b ^ 2 : kˣ) : k) • U i i with hX
  have e : momentValue π v * X = X * momentValue π v := by
    ext a b
    rw [hX, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_mul_assoc]
    change π _ * _ = _ • (_ * π _)
    rw [diagonal_mul_apply h (isGauged_momentMap v v), smul_smul, mul_smul_comm, ← Units.val_mul]
    congr 2
    rw [inv_pow, mul_pow, inv_pow, _root_.mul_inv_rev, inv_inv, mul_left_comm, mul_inv_cancel,
      mul_one]
  have e' := congrArg (U * ·) (h.conj_eq_diagonal (Matrix.blockTriangular_diagonal _)
    (Matrix.blockTriangular_diagonal _) e).2
  simp only [← Matrix.mul_assoc, h.mul_upper', Matrix.one_mul] at e'
  have f := congrFun (congrFun e' j) j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply_eq, smul_mul_assoc,
    mul_smul_comm] at f
  exact smul_right_injective B (Units.ne_zero _) f

/-- With the power `(ℓ - 1) / 2` the diagonal entries cross by the weight itself. -/
theorem diagonal_pow_mul_apply {m : ℕ} (hq : q ^ (2 * m + 1) = 1) (i : Fin (d v))
    (a : Fin (d r)) (b : Fin (d c)) :
    U i i ^ m * π (P a b) =
      ((legWeight q i r a * (legWeight q i c b)⁻¹ : kˣ) : k) • (π (P a b) * U i i ^ m) := by
  rw [pow_mul_of_smul (diagonal_mul_apply h hP i a b)]
  congr 1
  have hw : (legWeight q i r a * (legWeight q i c b)⁻¹) ^ (2 * m + 1) = 1 := by
    rw [mul_pow, inv_pow]
    unfold legWeight
    split_ifs <;> simp [hq]
  set w := legWeight q i r a * (legWeight q i c b)⁻¹
  rw [← Units.val_pow_eq_pow_val, ← pow_mul]
  congr 1
  rw [inv_pow, inv_eq_iff_mul_eq_one, ← pow_succ, hw]

omit hP in
variable (U L') in
/-- The lower triangular factor of a moment matrix, corrected by a power of the diagonal. -/
def gaussMat (m : ℕ) : Matrix (Fin (d v)) (Fin (d v)) B :=
  L' * Matrix.diagonal fun i => U i i ^ m

/-- The corrected factor intertwines the entries of a matrix with the values of `Λ^+_v`. -/
theorem gaussMat_mul_apply {m : ℕ} (hq : q ^ (2 * m + 1) = 1) (a : Fin (d r)) (b : Fin (d c)) :
    gaussMat U L' m * Matrix.diagonal (fun _ => π (P a b)) =
      (detLambdaHom q Q d v true (P a b)).map π * gaussMat U L' m := by
  have e := congrArg (L' * ·) (conj_detLambdaHom h (P a b)).1
  simp only [← Matrix.mul_assoc, h.lower'_mul, Matrix.one_mul] at e
  rw [gaussMat, ← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 2
  funext i
  rw [diagonal_pow_mul_apply h hP hq, IsGauged.apply_self (hP true), if_pos rfl, map_smul,
    smul_mul_assoc]

end Factor

section Family

/-- Homomorphisms keep the conjugates by the R-matrices of two vertices. -/
theorem map_conj_legTwo {V : Type*} [DecidableEq V] {d : V → ℕ} {A B : Type*} [Ring A]
    [Algebra k A] [Ring B] [Algebra k B] (f : A →ₐ[k] B) (v : V) {r c : V}
    (P : Matrix (Fin (d r)) (Fin (d c)) A) :
    (vertexRMatrix q d v r * legTwo (d v) P * vertexRMatrix q⁻¹ d v c).map f =
      vertexRMatrix q d v r * legTwo (d v) (P.map f) * vertexRMatrix q⁻¹ d v c := by
  simp only [Matrix.map_mul, map_kronecker, map_one_matrix, map_vertexRMatrix]

variable {π} {U U' L L' : ∀ v, Matrix (Fin (d v)) (Fin (d v)) B}
  (h : ∀ v, IsUpperLower (momentValue π v) (U v) (U' v) (L v) (L' v)) {m : ℕ}
  (hq : q ^ (2 * m + 1) = 1)
include h hq

/-- **The corrected factors move across the matrices of the arrows.** -/
theorem intertwines_gaussMat {r c : Q.I₀}
    {P : Matrix (Fin (d r)) (Fin (d c)) (DetLocalizedQuantumQuiverAlgebra q Q d)}
    (hP : ∀ v σ, IsGauged (detLambdaHom q Q d v σ) (vertexFamily d v (glBlock q (d v) σ) r)
      (vertexFamily d v (glBlock q⁻¹ (d v) σ) c) P) :
    Intertwines q (fun v => gaussMat (U v) (L' v) m) (P.map π) := fun v => by
  rw [← map_conj_legTwo π v P]
  refine Matrix.ext fun ⟨a, i⟩ ⟨b, j⟩ => ?_
  rw [legOne_mul_legTwo_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.map_apply, kronecker_one_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  have e := congrFun (congrFun (gaussMat_mul_apply (h v) (hP v) hq i j) a) b
  rw [Matrix.mul_diagonal, Matrix.mul_apply] at e
  refine e.trans (Finset.sum_congr rfl fun m _ => ?_)
  rw [Matrix.map_apply, (hP v true).apply_true]

/-- The entries of the corrected factors of two vertices commute. -/
theorem commute_gaussMat {v w : Q.I₀} (hvw : v ≠ w) (i j : Fin (d v)) (a b : Fin (d w)) :
    Commute (gaussMat (U v) (L' v) m i j) (gaussMat (U w) (L' w) m a b) := by
  have hz : ∀ x y, Commute (gaussMat (U v) (L' v) m i j) (momentValue π w x y) := fun x y => by
    have e := intertwines_gaussMat h hq (fun v σ => isGauged_momentMap v w σ) v
    rw [vertexRMatrix_ne _ _ hvw, vertexRMatrix_ne _ _ hvw, Matrix.one_mul, Matrix.mul_one] at e
    have := congrFun (congrFun e (i, x)) (j, y)
    rwa [legTwo_mul_legOne_apply, legOne_mul_legTwo_apply] at this
  have e : gaussMat (U w) (L' w) m a b = L' w a b * U w b b ^ m := Matrix.mul_diagonal _ _ _ _
  rw [e]
  exact ((h w).commute hz a b).2.2.mul_right (((h w).commute hz b b).1.pow_right m)

omit hq in
/-- The powers of the diagonal and their inverses. -/
theorem diagonal_pow_mul_inv (v : Q.I₀) (n : ℕ) :
    (Matrix.diagonal (fun i => U v i i ^ n) * Matrix.diagonal fun i => U' v i i ^ n) = 1 ∧
      (Matrix.diagonal (fun i => U' v i i ^ n) * Matrix.diagonal fun i => U v i i ^ n) = 1 := by
  have e : ∀ i, U v i i * U' v i i = 1 := fun i => by
    rw [← mul_apply_self_of_upper (h v).upper (h v).upper', (h v).mul_upper', Matrix.one_apply_eq]
  have e' : ∀ i, U' v i i * U v i i = 1 := fun i => by
    rw [← mul_apply_self_of_upper (h v).upper' (h v).upper, (h v).upper'_mul, Matrix.one_apply_eq]
  have hc : ∀ i, Commute (U v i i) (U' v i i) := fun i => (e i).trans (e' i).symm
  simp only [Matrix.diagonal_mul_diagonal, ← (hc _).mul_pow, ← (hc _).symm.mul_pow, e, e', one_pow,
    Matrix.diagonal_one, and_self]

omit hq in
/-- The inverse of the corrected factor. -/
theorem gaussMat_mul_inv (v : Q.I₀) :
    gaussMat (U v) (L' v) m * (Matrix.diagonal (fun i => U' v i i ^ m) * L v) = 1 ∧
      Matrix.diagonal (fun i => U' v i i ^ m) * L v * gaussMat (U v) (L' v) m = 1 := by
  obtain ⟨e, e'⟩ := diagonal_pow_mul_inv h v m
  constructor
  · rw [gaussMat, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), e, Matrix.one_mul,
      (h v).lower'_mul]
  · rw [gaussMat, Matrix.mul_assoc, ← Matrix.mul_assoc (L v), (h v).mul_lower', Matrix.one_mul, e']

/-- **The corrected factors are exchanged by the R-matrix.** -/
theorem isExchangeFamily_gaussMat : IsExchangeFamily d q (fun v => gaussMat (U v) (L' v) m)
    fun v => Matrix.diagonal (fun i => U' v i i ^ m) * L v := by
  refine ⟨fun v => (gaussMat_mul_inv h v).1, fun v => (gaussMat_mul_inv h v).2, fun v w => ?_⟩
  by_cases hvw : v = w
  · subst hvw
    obtain ⟨e, e'⟩ := diagonal_pow_mul_inv h v m
    have hφ : U v * Matrix.diagonal (fun i => U v i i ^ m) *
        (Matrix.diagonal (fun i => U' v i i ^ m) * L v) = momentValue π v := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), e, Matrix.one_mul,
        ← (h v).eq_mul]
    have hint := intertwines_gaussMat h hq (fun w σ => isGauged_momentMap w v σ) v
    simp only [vertexRMatrix_self] at hint ⊢
    refine rMat_exchange_of_triangular (V := U v * Matrix.diagonal fun i => U v i i ^ m)
      (V' := Matrix.diagonal (fun i => U' v i i ^ m) * U' v)
      ((h v).lower'.mul (Matrix.blockTriangular_diagonal _))
      ((Matrix.blockTriangular_diagonal _).mul (h v).lower)
      ((h v).upper.mul (Matrix.blockTriangular_diagonal _))
      ((Matrix.blockTriangular_diagonal _).mul (h v).upper')
      (gaussMat_mul_inv h v).1 (gaussMat_mul_inv h v).2 ?_ (hφ ▸ hint) fun i j => ?_
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U' v), (h v).upper'_mul, Matrix.one_mul, e']
    · have hc := commute_diagonal (h v) i j
      rw [gaussMat, Matrix.mul_diagonal, Matrix.mul_diagonal, (h v).apply_self', one_mul]
      exact (hc.mul_left (hc.pow_left m)).pow_right m
  · rw [vertexRMatrix_ne _ _ hvw, Matrix.one_mul, Matrix.mul_one]
    exact leg_comm _ _ (commute_gaussMat h hq hvw)

end Family

end FurtherTheory.QuiverAzumaya

end
