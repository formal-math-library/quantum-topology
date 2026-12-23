/-
The part of an endomorphism of a bundle in the adjoint bundle.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.BlockDerivations
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointRows
import Canon.Lemmas.FurtherProofs.ThetaMetric.AlgebraicTraceForm

/-!
# The part of an endomorphism in the adjoint bundle

Let the trace form of a representation of an affine group be nondegenerate on the Lie algebra. Then
an endomorphism of the bundle that the representation associates with a torsor is the sum of a
section of the adjoint bundle and an endomorphism that is orthogonal to the Lie algebra.

## Main definitions and results

* `HopfAlgebra.IsTraceDual`: dual bases of the Lie algebra.
* `HopfAlgebra.AffineTorsor.adjointMatrix`: the matrix by which a section of the adjoint bundle
  acts.
* `HopfAlgebra.IsTraceDual.mem_rows`: the part of an equivariant endomorphism is a section of the
  adjoint bundle.
* `HopfAlgebra.IsTraceDual.trace_sub_mul`: the rest is orthogonal to the Lie algebra.
-/

noncomputable section

open Matrix TensorProduct

universe u

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} {c : Fin n → Fin n → H}

/-- The inverse of a matrix of coefficients. -/
theorem antipode_comatrix_mul (hc : FDComod.IsComatrix (k := k) c) :
    Matrix.of (fun i j ↦ antipode k (c i j)) * Matrix.of c = 1 :=
  Matrix.ext fun i j ↦ (hc.sum_antipode_mul i j).trans (Matrix.one_apply ..).symm

variable [Algebra.FiniteType k H] {d : ℕ} {e e' : Module.Basis (Fin d) k (adjointComodule k H)}

/-- The group acts on the matrices of point derivations by conjugation. -/
theorem comatrix_mul_matrix_mul (hc : FDComod.IsComatrix (k := k) c) (m : Fin d) :
    Matrix.of c * (PointDerivation.matrix c (e m)).map (algebraMap k H) *
      Matrix.of (fun i j ↦ antipode k (c i j)) =
        ∑ l, FDComod.coeff (adjointComodule k H) e l m •
          (PointDerivation.matrix c (e l)).map (algebraMap k H) := by
  ext i j
  have h := sum_toForm_smul_coeff e hc m i j
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.of_apply, Finset.sum_mul, smul_eq_mul]
  refine (Finset.sum_comm.trans ?_).trans (h.symm.trans ?_)
  · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Algebra.smul_def]
    exact (mul_right_comm _ _ _).trans (mul_comm _ _)
  · exact Finset.sum_congr rfl fun l _ ↦ (Algebra.smul_def _ _).trans (mul_comm _ _)

/-- The bases of the Lie algebra are dual for the trace form of a representation. -/
def IsTraceDual (c : Fin n → Fin n → H)
    (e e' : Module.Basis (Fin d) k (adjointComodule k H)) : Prop :=
  ∀ i j, (PointDerivation.matrix c (e i) * PointDerivation.matrix c (e' j)).trace =
    if i = j then 1 else 0

variable (e) in
/-- If the trace form is nondegenerate, every basis has a dual one. -/
theorem exists_isTraceDual (hc : FDComod.IsComatrix (k := k) c)
    (ht : (FDComod.ofMatrix c hc).traceForm.Nondegenerate) : ∃ e', IsTraceDual c e e' := by
  refine ⟨LinearMap.BilinForm.dualBasis (V := adjointComodule k H) _ ht e, fun i j ↦ ?_⟩
  refine (Matrix.trace_mul_comm _ _).trans
    ((BundleQuotient.traceForm_ofMatrix hc _ _).symm.trans ?_)
  exact LinearMap.BilinForm.apply_dualBasis_left (V := adjointComodule k H) ht e j i

namespace IsTraceDual

/-- The pairing over larger rings. -/
theorem trace_map_mul_map (he : IsTraceDual c e e') (Q : Type*) [CommRing Q] [Algebra k Q]
    (i j : Fin d) : ((PointDerivation.matrix c (e i)).map (algebraMap k Q) *
      (PointDerivation.matrix c (e' j)).map (algebraMap k Q)).trace = if i = j then 1 else 0 := by
  rw [← Matrix.map_mul, ← AddMonoidHom.map_trace, he, apply_ite (algebraMap k Q), map_one, map_zero]

/-- In the dual basis the adjoint representation is contragredient. -/
theorem coeff_eq (he : IsTraceDual c e e') (hc : FDComod.IsComatrix (k := k) c) (i l : Fin d) :
    FDComod.coeff (adjointComodule k H) e' i l = adjointCoeff e i l := by
  let M : Matrix (Fin d) (Fin d) H := Matrix.of (FDComod.coeff (adjointComodule k H) e)
  let M' : Matrix (Fin d) (Fin d) H := Matrix.of (FDComod.coeff (adjointComodule k H) e')
  let S : Matrix (Fin d) (Fin d) H := Matrix.of fun i j ↦ antipode k (M i j)
  have hS : M * S = 1 := Matrix.ext fun i j ↦
    ((FDComod.isComatrix_coeff (adjointComodule k H) e).sum_mul_antipode i j).trans
      (Matrix.one_apply ..).symm
  have hcS := antipode_comatrix_mul hc
  have hM : Mᵀ * M' = 1 := by
    ext i j
    have hconj (X Y : Matrix (Fin n) (Fin n) H) : (Matrix.of c * X *
        Matrix.of (fun i j ↦ antipode k (c i j)) * (Matrix.of c * Y *
          Matrix.of (fun i j ↦ antipode k (c i j)))).trace = (X * Y).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcS, Matrix.one_mul, Matrix.mul_assoc X, hcS,
        Matrix.mul_one]
    have h := congrArg₂ (fun X Y ↦ (X * Y).trace) (comatrix_mul_matrix_mul (e := e) hc i)
      (comatrix_mul_matrix_mul (e := e') hc j)
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, he.trace_map_mul_map H, hconj] at h
    simp [Matrix.mul_apply, Matrix.one_apply, h, M, M', mul_comm]
  have h : Sᵀ = M' := left_inv_eq_right_inv (by rw [← Matrix.transpose_mul, hS, transpose_one]) hM
  exact (congrFun (congrFun h i) l).symm

variable {B : Type u} [CommRing B] [Algebra k B] {P : AffineTorsor k H B}
  {A : Matrix (Fin n) (Fin n) P}

/-- **The part of an equivariant endomorphism** in the Lie algebra is a section of the adjoint
bundle. -/
theorem mem_rows (he : IsTraceDual c e e') (hc : FDComod.IsComatrix (k := k) c)
    (hA : (Matrix.of c).map (Algebra.TensorProduct.includeRight : H →ₐ[k] P ⊗[k] H) *
      A.map P.isAlgebraCoaction.algHom =
        A.map (Algebra.TensorProduct.includeLeft : P →ₐ[k] P ⊗[k] H) *
          (Matrix.of c).map (Algebra.TensorProduct.includeRight : H →ₐ[k] P ⊗[k] H)) :
    (fun l ↦ (A * (PointDerivation.matrix c (e' l)).map (algebraMap k P)).trace) ∈
      P.rows (adjointCoeff e) := by
  refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun l ↦ ?_
  set f₁ : P →ₐ[k] P ⊗[k] H := Algebra.TensorProduct.includeLeft
  set f₂ : H →ₐ[k] P ⊗[k] H := Algebra.TensorProduct.includeRight
  have hE (Q : Type u) [CommRing Q] [Algebra k Q] (f : Q →ₐ[k] P ⊗[k] H)
      (E : Matrix (Fin n) (Fin n) k) : (E.map (algebraMap k Q)).map f =
        E.map (algebraMap k (P ⊗[k] H)) :=
    Matrix.ext fun i j ↦ f.commutes _
  have hcS : (Matrix.of fun i j ↦ antipode k (c i j)).map f₂ * (Matrix.of c).map f₂ = 1 := by
    rw [← Matrix.map_mul, antipode_comatrix_mul hc, Matrix.map_one _ (map_zero f₂) (map_one f₂)]
  have h1 := congrArg (fun X ↦ (A.map f₁ * X.map f₂).trace) (comatrix_mul_matrix_mul (e := e') hc l)
  have h2 := congrArg ((Matrix.of fun i j ↦ antipode k (c i j)).map f₂ * ·) hA
  rw [← Matrix.mul_assoc, hcS, Matrix.one_mul] at h2
  simp only [Matrix.map_mul, hE] at h1
  refine (AddMonoidHom.map_trace P.isAlgebraCoaction.algHom _).trans ?_
  rw [Matrix.map_mul, hE, h2, Matrix.mul_assoc, Matrix.trace_mul_comm]
  refine Eq.trans (by simp only [Matrix.mul_assoc]) (h1.trans ?_)
  have h3 : (∑ r, FDComod.coeff (adjointComodule k H) e' r l •
      (PointDerivation.matrix c (e' r)).map (algebraMap k H)).map f₂ =
        ∑ r, f₂ (adjointCoeff e r l) •
          (PointDerivation.matrix c (e' r)).map (algebraMap k (P ⊗[k] H)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, map_sum, smul_eq_mul,
      map_mul, he.coeff_eq hc, AlgHom.commutes]
  rw [h3, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h4 : f₁ (A * (PointDerivation.matrix c (e' r)).map (algebraMap k P)).trace =
      (A.map f₁ * (PointDerivation.matrix c (e' r)).map (algebraMap k (P ⊗[k] H))).trace := by
    rw [AddMonoidHom.map_trace, Matrix.map_mul, hE]
  rw [Matrix.mul_smul, Matrix.trace_smul, ← h4]
  simp [f₁, f₂]

end IsTraceDual

namespace AffineTorsor

variable {B : Type u} [CommRing B] [Algebra k B] (P : AffineTorsor k H B)
  (e : Module.Basis (Fin d) k (adjointComodule k H))

/-- The matrix by which a section of the adjoint bundle acts. -/
def adjointMatrix (c : Fin n → Fin n → H) (σ : Fin d → P) : Matrix (Fin n) (Fin n) P :=
  ∑ l, σ l • (PointDerivation.matrix c (e l)).map (algebraMap k P)

/-- The adjoint bundle acts by matrices. -/
theorem adjointAction_eq_vecMul (hc : FDComod.IsComatrix (k := k) c) (σ : P.rows (adjointCoeff e))
    (v : P.rows c) : (P.adjointAction e hc σ v : Fin n → P) =
      (v : Fin n → P) ᵥ* P.adjointMatrix e c σ := by
  ext j
  rw [adjointAction_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : P.adjointMatrix e c σ i j =
      ∑ l, (σ : Fin d → P) l * algebraMap k P (PointDerivation.toForm k H (e l) (c i j)) :=
    Matrix.sum_apply ..
  refine Eq.trans (Finset.sum_congr rfl fun l _ ↦ ?_)
    ((congrArg ((v : Fin n → P) i * ·) h).trans (Finset.mul_sum ..)).symm
  rw [Algebra.smul_def]
  ring

end AffineTorsor

variable {B : Type u} [CommRing B] [Algebra k B] {P : AffineTorsor k H B}
  {A : Matrix (Fin n) (Fin n) P}

/-- The coordinates of a matrix in the Lie algebra are its products with the dual basis. -/
theorem IsTraceDual.trace_adjointMatrix_mul (he : IsTraceDual c e e') (σ : Fin d → P) (m : Fin d) :
    (P.adjointMatrix e c σ * (PointDerivation.matrix c (e' m)).map (algebraMap k P)).trace =
      σ m := by
  simp [AffineTorsor.adjointMatrix, Finset.sum_mul, Matrix.trace_sum, he.trace_map_mul_map P]

/-- **What remains of an endomorphism** without its part in the Lie algebra is orthogonal to the Lie
algebra. -/
theorem IsTraceDual.trace_sub_mul (he : IsTraceDual c e e') {σ : Fin d → P}
    (hσ : ∀ l, (A * (PointDerivation.matrix c (e' l)).map (algebraMap k P)).trace = σ l)
    (ξ : PointDerivation k H) : ((A - P.adjointMatrix e c σ) *
      (PointDerivation.matrix c ξ).map (algebraMap k P)).trace = 0 := by
  let f : PointDerivation k H →ₗ[k] P :=
    { toFun ξ := ((A - P.adjointMatrix e c σ) *
        (PointDerivation.matrix c ξ).map (algebraMap k P)).trace
      map_add' ξ η := by
        rw [map_add, Matrix.map_add _ (map_add _), Matrix.mul_add, Matrix.trace_add]
      map_smul' r ξ := by
        have h (X : Matrix (Fin n) (Fin n) k) :
            (r • X).map (algebraMap k P) = r • X.map (algebraMap k P) := by
          ext i j
          exact (map_mul _ _ _).trans (Algebra.smul_def _ _).symm
        rw [map_smul, h, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
  have hf : (f : adjointComodule k H →ₗ[k] P) = 0 := e'.ext fun m ↦ by
    change ((A - P.adjointMatrix e c σ) *
      (PointDerivation.matrix c (e' m)).map (algebraMap k P)).trace = 0
    rw [Matrix.sub_mul, Matrix.trace_sub, hσ, he.trace_adjointMatrix_mul, sub_self]
  exact LinearMap.congr_fun hf ξ

end HopfAlgebra
