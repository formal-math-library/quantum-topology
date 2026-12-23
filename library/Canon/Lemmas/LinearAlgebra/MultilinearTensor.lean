import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Multilinear maps tensored with an algebra

A multilinear map `f` on free modules `V i` extends to the modules `V i ⊗ R` for a commutative
algebra `R`: tuples of pure tensors go to the value of `f` tensored with the product.  Such
extensions are determined on the pure tensors.

## Main results

* `MultilinearMap.ext_tmul`: multilinear maps on `V i ⊗ R` are equal if equal on pure tensors.
* `MultilinearMap.exists_tensor`: the extension.
-/

universe u v w

open scoped TensorProduct

namespace MultilinearMap

variable {k : Type u} [CommRing k] {ι : Type*} [Fintype ι] {V : ι → Type v}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Free k (V i)]
  {W : Type*} [AddCommGroup W] [Module k W]
  {R : Type w} [CommRing R] [Algebra k R] [Module.Free k R]

/-- Multilinear maps on tensor products that agree on tuples of pure tensors are equal. -/
theorem ext_tmul {f g : MultilinearMap k (fun i => V i ⊗[k] R) W}
    (h : ∀ (v : ∀ i, V i) (r : ι → R),
      (f fun i => v i ⊗ₜ[k] r i) = g fun i => v i ⊗ₜ[k] r i) : f = g := by
  refine Module.Basis.ext_multilinear
    (fun i => (Module.Free.chooseBasis k (V i)).tensorProduct (Module.Free.chooseBasis k R))
    fun j => ?_
  simp only [Module.Basis.tensorProduct_apply']
  exact h _ _

/-- A multilinear map extends to the tensor products with a commutative algebra. -/
theorem exists_tensor (f : MultilinearMap k V W) :
    ∃ F : MultilinearMap k (fun i => V i ⊗[k] R) (W ⊗[k] R),
      ∀ (v : ∀ i, V i) (r : ι → R),
        (F fun i => v i ⊗ₜ[k] r i) = f v ⊗ₜ[k] ∏ i, r i := by
  let b := fun i => Module.Free.chooseBasis k (V i)
  let c := Module.Free.chooseBasis k R
  let B := Basis.piTensorProduct fun i => (b i).tensorProduct c
  let F : MultilinearMap k (fun i => V i ⊗[k] R) (W ⊗[k] R) :=
    (B.constr k fun j => (f fun i => b i (j i).1) ⊗ₜ[k] ∏ i, c (j i).2).compMultilinearMap
      (PiTensorProduct.tprod k)
  have hF : ∀ j : ∀ i, Module.Free.ChooseBasisIndex k (V i) × Module.Free.ChooseBasisIndex k R,
      (F fun i => b i (j i).1 ⊗ₜ[k] c (j i).2) =
        (f fun i => b i (j i).1) ⊗ₜ[k] ∏ i, c (j i).2 := fun j => by
    have hB : B j = PiTensorProduct.tprod k fun i => b i (j i).1 ⊗ₜ[k] c (j i).2 := by
      simp only [B, Basis.piTensorProduct_apply, Module.Basis.tensorProduct_apply']
    change B.constr k _ (PiTensorProduct.tprod k fun i => b i (j i).1 ⊗ₜ[k] c (j i).2) = _
    rw [← hB, B.constr_basis]
  refine ⟨F, fun v r => ?_⟩
  have key : ∀ (q : ι → Module.Free.ChooseBasisIndex k R) (v : ∀ i, V i),
      (F fun i => v i ⊗ₜ[k] c (q i)) = f v ⊗ₜ[k] ∏ i, c (q i) := fun q =>
    congrFun (congrArg DFunLike.coe (Module.Basis.ext_multilinear
      (f := F.compLinearMap fun i => (TensorProduct.mk k (V i) R).flip (c (q i)))
      (g := ((TensorProduct.mk k W R).flip (∏ i, c (q i))).compMultilinearMap f) b
      fun p => hF fun i => (p i, q i)))
  exact congrFun (congrArg DFunLike.coe (Module.Basis.ext_multilinear
    (f := F.compLinearMap fun i => TensorProduct.mk k (V i) R (v i))
    (g := (TensorProduct.mk k W R (f v)).compMultilinearMap (MultilinearMap.mkPiAlgebra k ι R))
    (fun _ => c) fun q => key q v)) r

end MultilinearMap
