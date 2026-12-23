/-
The observables of a finite volume and the tensor products of Mathlib.
-/
import Canon.Lemmas.Quantum.Lattice.OnSiteAction
import Canon.Quantum.ProductOperator
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.PiTensorProduct

/-!
# The observables of a finite volume as a tensor product

The algebra `Quantum.Lattice.VolumeOp d Λ` and the product operators are written in the basis of
the configurations. They are the tensor products of Mathlib:

* `toMatrix_map_toLin'_eq_productOp`: the product operator is `PiTensorProduct.map` of the
  operators of the sites, in the tensor product of the standard bases;
* `volumeOpEquiv`: the algebra of the volume is the tensor product of the matrix algebras of its
  sites, a pure tensor corresponding to the product operator;
* `productOp_eq_tensorOp`: for qubits the product operator is `Quantum.tensorOp`.
-/

open Matrix PiTensorProduct Quantum Quantum.Lattice
open scoped TensorProduct

namespace FurtherNotions.Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {Λ : Finset V}

/-- The matrix of Mathlib's tensor product of the operators `u x`, in the tensor product of the
standard bases, is the matrix of the product operator in the basis of the configurations. -/
theorem toMatrix_map_toLin'_eq_productOp (u : ∀ x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    LinearMap.toMatrix (Basis.piTensorProduct fun x : Λ => Pi.basisFun ℂ (Fin (d x)))
        (Basis.piTensorProduct fun x : Λ => Pi.basisFun ℂ (Fin (d x)))
        (PiTensorProduct.map fun x => Matrix.toLin' (u x)) =
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (productOp u) := by
  ext a b
  rw [LinearMap.toMatrix_apply, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
    Basis.piTensorProduct_repr_tprod_apply]
  simp [productOp]

/-- On a volume of qubits the product operator is that of a register of qubits. -/
theorem productOp_eq_tensorOp (u : Λ → Matrix (Fin 2) (Fin 2) ℂ) :
    productOp (d := fun _ => 2) u = tensorOp u :=
  rfl

/-- The entry of the matrix of a product operator as a multilinear map of its factors. -/
noncomputable def productEntry (a b : ∀ x : Λ, Fin (d x)) :
    MultilinearMap ℂ (fun x : Λ => Matrix (Fin (d x)) (Fin (d x)) ℂ) ℂ :=
  (MultilinearMap.mkPiAlgebra ℂ Λ ℂ).compLinearMap fun x => entryLinearMap ℂ ℂ (a x) (b x)

/-- The value of `productEntry` is the entry of the matrix. -/
theorem productEntry_apply (a b : ∀ x : Λ, Fin (d x))
    (u : ∀ x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    productEntry a b u = opMatrix (productOp u) a b := by
  simp [productEntry, opMatrix_productOp]

variable (d Λ) in
/-- The product operator as a multilinear map of its factors. -/
noncomputable def productOpMultilinear :
    MultilinearMap ℂ (fun x : Λ => Matrix (Fin (d x)) (Fin (d x)) ℂ) (VolumeOp d Λ) :=
  MultilinearMap.mk' productOp
    (fun u i x y => opMatrix_injective (Matrix.ext fun a b => by
      rw [show opMatrix (productOp (Function.update u i x) + productOp (Function.update u i y)) =
        opMatrix (productOp (Function.update u i x)) +
          opMatrix (productOp (Function.update u i y)) from map_add _ _ _, Matrix.add_apply]
      simpa only [productEntry_apply] using (productEntry a b).map_update_add u i x y))
    (fun u i c x => opMatrix_injective (Matrix.ext fun a b => by
      rw [show opMatrix (c • productOp (Function.update u i x)) =
        c • opMatrix (productOp (Function.update u i x)) from map_smul _ _ _, Matrix.smul_apply]
      simpa only [productEntry_apply] using (productEntry a b).map_update_smul u i c x))

variable (d Λ) in
/-- The homomorphism from the tensor product of the matrix algebras of the sites to the algebra of
the volume that sends a pure tensor to the product operator. -/
noncomputable def volumeOpHom :
    (⨂[ℂ] x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ) →ₐ[ℂ] VolumeOp d Λ :=
  PiTensorProduct.liftAlgHom (productOpMultilinear d Λ) productOp_one
    fun u v => (productOp_mul u v).symm

/-- The homomorphism sends a pure tensor to the product operator. -/
@[simp]
theorem volumeOpHom_tprod (u : ∀ x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    volumeOpHom d Λ (tprod ℂ u) = productOp u :=
  PiTensorProduct.lift.tprod u

/-- The homomorphism is surjective: the matrix units of the volume are product operators. -/
theorem surjective_volumeOpHom : Function.Surjective (volumeOpHom d Λ) := fun A => by
  refine ⟨∑ a, ∑ b, opMatrix A a b • tprod ℂ fun x : Λ => Matrix.single (a x) (b x) 1, ?_⟩
  refine opMatrix_injective (Matrix.ext fun a b => ?_)
  simp only [map_sum, map_smul, volumeOpHom_tprod]
  rw [show opMatrix (∑ a, ∑ b, opMatrix A a b •
      productOp fun x : Λ => Matrix.single (a x) (b x) 1) = ∑ a, ∑ b, opMatrix A a b •
        opMatrix (productOp fun x : Λ => Matrix.single (a x) (b x) 1) by
      simp [opMatrix, map_sum]]
  have h (a' b' : ∀ x : Λ, Fin (d x)) :
      (opMatrix A a' b' • opMatrix (productOp fun x : Λ => Matrix.single (a' x) (b' x) 1)) a b =
        if a' = a ∧ b' = b then opMatrix A a' b' else 0 := by
    rw [Matrix.smul_apply, opMatrix_productOp]
    simp only [Matrix.single_apply, Fintype.prod_boole, smul_eq_mul, mul_ite, mul_one, mul_zero,
      forall_and, funext_iff]
  simp only [Matrix.sum_apply, h, ite_and]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha
    simp [ha]
  · simp

variable (d Λ) in
/-- **The observables of a volume.** The algebra of a finite volume is the tensor product of the
matrix algebras of its sites. -/
noncomputable def volumeOpEquiv :
    (⨂[ℂ] x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ) ≃ₐ[ℂ] VolumeOp d Λ :=
  AlgEquiv.ofBijective (volumeOpHom d Λ) ⟨by
    let b := Basis.piTensorProduct fun x : Λ => Matrix.stdBasis ℂ (Fin (d x)) (Fin (d x))
    have := Module.Finite.of_basis b
    have hf : Module.finrank ℂ (⨂[ℂ] x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ) =
        Module.finrank ℂ (VolumeOp d Λ) := by
      rw [Module.finrank_eq_card_basis b, LinearEquiv.finrank_eq
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ∀ x : Λ, Fin (d x))).symm.toAlgEquiv.toLinearEquiv,
        Module.finrank_matrix]
      simp [Finset.prod_mul_distrib]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (volumeOpHom d Λ).toLinearMap) hf).2 surjective_volumeOpHom, surjective_volumeOpHom⟩

/-- A pure tensor corresponds to the product operator. -/
@[simp]
theorem volumeOpEquiv_tprod (u : ∀ x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    volumeOpEquiv d Λ (tprod ℂ u) = productOp u :=
  volumeOpHom_tprod u

end FurtherNotions.Quantum.Lattice
