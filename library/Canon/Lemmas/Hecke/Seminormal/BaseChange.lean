/-
Base change of the seminormal representation of the Hecke algebra.
-/
import Canon.Lemmas.Hecke.Seminormal.Matrix
import Canon.Lemmas.Hecke.GenericSemisimple

/-!
# The seminormal representation commutes with base change

A homomorphism `f : R → R'` of commutative rings sends an admissible unit `t` of `R` to an
admissible unit of `R'`, and induces a ring homomorphism between the Hecke algebras with relation
`(T - t) (T + 1) = 0` over `R` and over `R'` (`HeckeAlgebraB.ContentRep.mapUnit`). The seminormal
matrices of the image of an element are the images under `f` of its seminormal matrices
(`HeckeAlgebraB.ContentRep.seminormalRep_mapUnit`).
-/

namespace HeckeAlgebraB

/-- The identification of Hecke algebras with equal parameters sends generators to
generators. -/
theorem congrParam_apply_T {K : Type*} [CommRing K] (n : ℕ) {a a' b b' : K} (ha : a = a') (hb : b = b')
    (i : Fin (n - 1)) : congrParam n ha hb (T a b i) = T a' b' i := by
  subst ha hb
  rfl

namespace ContentRep

open YoungDiagram TensorRep

variable {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')

/-- A ring homomorphism sends the powers of a unit to the powers of its image. -/
theorem map_zp (t : Rˣ) (d : ℤ) : f (zp t d) = zp (Units.map (f : R →* R') t) d := by
  rw [zp, zp, ← map_zpow]
  rfl

/-- A ring homomorphism sends quantum integers to quantum integers. -/
theorem map_qnum (t : Rˣ) (d : ℤ) : f (qnum t d) = qnum (Units.map (f : R →* R') t) d := by
  unfold qnum
  split_ifs
  · rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_pow f _ i
  · rw [map_neg, map_mul, map_zp, map_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ => map_pow f _ i

variable {f} in
/-- The image of an admissible unit under a ring homomorphism is admissible. -/
theorem Admissible.map {t : Rˣ} (ht : Admissible t) (f : R →+* R') :
    Admissible (Units.map (f : R →* R') t) := fun k => by
  rw [← map_qnum]
  exact (ht k).map f

/-- A ring homomorphism sends the inverse of a quantum integer of an admissible unit to the
inverse of the quantum integer of its image. -/
theorem map_qinv {t : Rˣ} (ht : Admissible t) {d : ℤ} (hd : d ≠ 0) :
    f (qinv t d) = qinv (Units.map (f : R →* R') t) d := by
  have h1 := congrArg f (ht.qinv_mul hd)
  rw [map_mul, map_one, map_qnum] at h1
  have h2 := (ht.map f).qinv_mul hd
  have hu := (ht.map f).isUnit_qnum hd
  exact hu.mul_left_injective (h1.trans h2.symm)

/-- A ring homomorphism sends the diagonal seminormal coefficient to the diagonal seminormal
coefficient. -/
theorem map_diagC {t : Rˣ} (ht : Admissible t) {d : ℤ} (hd : d ≠ 0) :
    f (diagC t d) = diagC (Units.map (f : R →* R') t) d := by
  rw [diagC, diagC, map_mul, map_zp, map_qinv f ht hd]

/-- A ring homomorphism sends the off-diagonal seminormal coefficient to the off-diagonal
seminormal coefficient. -/
theorem map_offC {t : Rˣ} (ht : Admissible t) {d : ℤ} (hd : d ≠ 0) :
    f (offC t d) = offC (Units.map (f : R →* R') t) d := by
  unfold offC
  split_ifs
  · rw [map_sub, map_one, map_qinv f ht hd]
  · exact map_zero f

/-- The ring homomorphism between the Hecke algebras with relation `(T - t) (T + 1) = 0` over
two commutative rings that is induced by a homomorphism of these rings; it sends generators to
generators. -/
noncomputable def mapUnit (t : Rˣ) (m : ℕ) : HeckeAlgebraB R ((t : R) - 1) t m →+*
    HeckeAlgebraB R' ((Units.map (f : R →* R') t : R') - 1) (Units.map (f : R →* R') t : R') m :=
  ((congrParam m (show f ((t : R) - 1) = (Units.map (f : R →* R') t : R') - 1 by simp)
    (show f (t : R) = (Units.map (f : R →* R') t : R') from rfl)).toAlgHom.toRingHom).comp
    (mapRingHom f ((t : R) - 1) (t : R) m)

/-- The induced map sends a generator to the generator with the same index. -/
theorem mapUnit_T (t : Rˣ) {m : ℕ} (i : Fin (m - 1)) :
    mapUnit f t m (T ((t : R) - 1) (t : R) i) = T _ _ i := by
  change congrParam m _ _ (mapRingHom f ((t : R) - 1) (t : R) m (T ((t : R) - 1) (t : R) i)) = _
  rw [mapRingHom_T, congrParam_apply_T]

/-- The induced map sends a scalar to its image. -/
theorem mapUnit_algebraMap (t : Rˣ) (m : ℕ) (r : R) :
    mapUnit f t m (algebraMap R _ r) = algebraMap R' _ (f r) := by
  change congrParam m _ _ (mapRingHom f ((t : R) - 1) (t : R) m (algebraMap R _ r)) = _
  rw [Algebra.algebraMap_eq_smul_one, mapRingHom_smul, map_one, map_smul, map_one,
    ← Algebra.algebraMap_eq_smul_one]

/-- **The seminormal representation commutes with base change.** The seminormal matrix of the
image of an element of the Hecke algebra under a homomorphism of the base rings is the image of
its seminormal matrix. -/
theorem seminormalRep_mapUnit {t : Rˣ} (ht : Admissible t) {m : ℕ}
    (x : HeckeAlgebraB R ((t : R) - 1) t m) :
    seminormalRep (ht.map f) m (mapUnit f t m x) = (seminormalRep ht m x).map f := by
  classical
  induction x using HeckeAlgebraB.induction_on with
  | scalar r =>
    rw [mapUnit_algebraMap, AlgHom.commutes, AlgHom.commutes]
    ext U V
    simp [Matrix.algebraMap_matrix_apply, apply_ite f]
  | gen i =>
    rw [mapUnit_T]
    ext U V
    have hd : V.content (posR i) - V.content (posL i) ≠ 0 :=
      sub_ne_zero.2 (V.content_succ_ne (posL i) (posL_val_succ_lt i))
    rw [Matrix.map_apply, seminormalRep_T_apply, seminormalRep_T_apply, map_add, apply_ite f,
      apply_ite f, map_zero, map_diagC f ht hd, map_offC f ht hd]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Matrix.map_add f (map_add f)]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy, map_mul, Matrix.map_mul]

end ContentRep

end HeckeAlgebraB
