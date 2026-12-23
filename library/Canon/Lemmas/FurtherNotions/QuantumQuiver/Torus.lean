/-
The torus of GL_d acts on the algebra of quantum differential operators on a quiver.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Gauge
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Hom

/-!
# The torus of `GL_d` and `D_q(Mat(Q, d))`

The R-matrix of the vector representation has weight zero, so the relations of `D_q(Mat(Q, d))` are
homogeneous and the torus of diagonal matrices in `GL_d` acts by automorphisms of the algebra.

* `FurtherNotions.isExchangeFamily_torusMatrix`: diagonal matrices of scalars form an exchanged family.
* `FurtherNotions.torusHom`: the action of a point of the torus.
-/

noncomputable section

open Matrix

namespace FurtherNotions

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver

universe u v

section Family

variable {k : Type*} [CommRing k] {q : kˣ} {V : Type*} [DecidableEq V] {d : V → ℕ} {B : Type*}
  [Ring B] [Algebra k B]

/-- A family of diagonal matrices of scalars. -/
def torusMatrix (t : ∀ w, Fin (d w) → kˣ) (w : V) : Matrix (Fin (d w)) (Fin (d w)) B :=
  Matrix.diagonal fun i => algebraMap k B (t w i)

omit [DecidableEq V] in
/-- The diagonal matrices of the inverse scalars are the inverse matrices. -/
theorem torusMatrix_mul_inv (t : ∀ w, Fin (d w) → kˣ) (w : V) :
    (torusMatrix t w * torusMatrix t⁻¹ w : Matrix (Fin (d w)) (Fin (d w)) B) = 1 := by
  rw [torusMatrix, torusMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [← map_mul]
  simp

omit [DecidableEq V] in
/-- An entry of a matrix between two diagonal matrices. -/
theorem _root_.Supplements.torusMatrix_mul_mul_apply (t t' : ∀ w, Fin (d w) → kˣ) {r c : V}
    (F : Matrix (Fin (d r)) (Fin (d c)) B) (i : Fin (d r)) (j : Fin (d c)) :
    (torusMatrix t r * F * torusMatrix t' c : Matrix (Fin (d r)) (Fin (d c)) B) i j =
      ((t r i * t' c j : kˣ) : k) • F i j := by
  rw [torusMatrix, torusMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, ← Algebra.smul_def,
    ← Algebra.commutes, ← Algebra.smul_def, smul_smul, mul_comm, Units.val_mul]

/-- The R-matrix has weight zero, so diagonal matrices form an exchanged family. -/
theorem isExchangeFamily_torusMatrix (t : ∀ w, Fin (d w) → kˣ) :
    IsExchangeFamily d q (fun w => (torusMatrix t w : Matrix (Fin (d w)) (Fin (d w)) B))
      (torusMatrix t⁻¹) := by
  refine ⟨torusMatrix_mul_inv t, fun w => by simpa using torusMatrix_mul_inv t⁻¹ w, fun v w => ?_⟩
  have h₁ : legOne (torusMatrix t v : Matrix _ _ B) (d w) = Matrix.diagonal fun x =>
      algebraMap k B (t v x.1) :=
    Matrix.ext fun ⟨a, b⟩ ⟨a', b'⟩ => by
      by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [legOne, torusMatrix, ha, hb]
  have h₂ : legTwo (d v) (torusMatrix t w : Matrix _ _ B) = Matrix.diagonal fun x =>
      algebraMap k B (t w x.2) :=
    Matrix.ext fun ⟨a, b⟩ ⟨a', b'⟩ => by
      by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [legTwo, torusMatrix, ha, hb]
  rw [h₁, h₂, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases eq_or_ne v w with rfl | hvw
  · rw [vertexRMatrix_self]
    have h : ∀ c : k, algebraMap k B c * (algebraMap k B (t v y.2) * algebraMap k B (t v y.1)) =
        algebraMap k B (c * (t v y.2 * t v y.1)) := fun c => by simp
    have h' : ∀ c : k, algebraMap k B (t v x.1) * algebraMap k B (t v x.2) * algebraMap k B c =
        algebraMap k B (t v x.1 * t v x.2 * c) := fun c => by simp
    refine (h (glRMatrix q (d v) x y)).trans (Eq.trans ?_ (h' (glRMatrix q (d v) x y)).symm)
    congr 1
    simp only [glRMatrix, Matrix.of_apply]
    by_cases h₁ : y = x
    · subst h₁
      simp only [lt_self_iff_false, false_and, if_false, if_true]
      ring
    · by_cases h₂ : y.1 < x.1 ∧ x.2 = y.1 ∧ y.2 = x.1
      · rw [if_neg h₁, if_pos h₂, h₂.2.1, h₂.2.2]
        ring
      · rw [if_neg h₁, if_neg h₂]
        ring
  · rw [vertexRMatrix_ne q d hvw]
    by_cases h : x = y
    · subst h
      simp only [Matrix.one_apply_eq, one_mul, mul_one]
      exact (Algebra.commutes _ _)
    · simp [Matrix.one_apply_ne h]

end Family

variable {k : Type*} [CommRing k] {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} (q : kˣ) (t : ∀ w, Fin (d w) → kˣ)

/-- The action of the diagonal matrices `t` on `D_q(Mat(Q, d))` by change of basis. -/
def torusHom : QuantumQuiverAlgebra q Q d →ₐ[k] QuantumQuiverAlgebra q Q d :=
  quiverLift _ ((isQuiverFamily_gen (q := q) (Q := Q) (d := d)).gauge
    (isExchangeFamily_torusMatrix t) fun x w i j a b => by
      rcases eq_or_ne a b with rfl | hab
      · simpa [torusMatrix] using (Algebra.commute_algebraMap_right (t w a : k) _)
      · simp [torusMatrix, Matrix.diagonal_apply_ne _ hab])

/-- A generator is a weight vector: a point of the torus multiplies it by the entry of its row over
that of its column. -/
theorem torusHom_gen (x : Q.I₁ ⊕ Q.I₁) (i : Fin (d (Q.doubledSource x)))
    (j : Fin (d (Q.doubledTarget x))) :
    torusHom q t (QuantumQuiverAlgebra.gen q Q d x i j) =
      (((t _ i * (t _ j)⁻¹ : kˣ) : k)) • QuantumQuiverAlgebra.gen q Q d x i j := by
  refine (quiverLift_gen _ _ x i j).trans ((Matrix.mul_diagonal _ _ i j).trans
    ((congrArg (· * _) (Matrix.diagonal_mul _ _ i j)).trans ?_))
  rw [← Algebra.smul_def, ← Algebra.commutes, ← Algebra.smul_def, smul_smul, mul_comm]
  simp

end FurtherNotions

end
