import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Linear forms on a tensor product

If a family of linear forms separates the points of a vector space, and another one those of a second
vector space, then the products of a form of the first family with one of the second separate the points
of the tensor product.
-/

open scoped TensorProduct

namespace Published2.TensorForms

variable {k V W Y Y' : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The products of the linear forms of two separating families separate the tensor product. -/
theorem eq_zero_of_forall_map {f : Y → V →ₗ[k] k} {g : Y' → W →ₗ[k] k}
    (hf : ∀ v, (∀ y, f y v = 0) → v = 0) (hg : ∀ w, (∀ y', g y' w = 0) → w = 0) {t : V ⊗[k] W}
    (h : ∀ y y', TensorProduct.lid k k (TensorProduct.map (f y) (g y') t) = 0) : t = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k V
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := W) b
  refine e.map_eq_zero_iff.1 (Finsupp.ext fun i => hg _ fun y' => ?_)
  let p : V ⊗[k] W →ₗ[k] V := (TensorProduct.rid k V).toLinearMap ∘ₗ TensorProduct.map .id (g y')
  have hp : p t = 0 := hf _ fun y => by
    rw [← h y y']
    refine LinearMap.congr_fun (f := f y ∘ₗ p) (g := (TensorProduct.lid k k).toLinearMap ∘ₗ
      TensorProduct.map (f y) (g y')) (TensorProduct.ext' fun v w => ?_) t
    simp [p, mul_comm]
  have hb : g y' (e t i) = b.repr (p t) i := by
    refine LinearMap.congr_fun (f := g y' ∘ₗ Finsupp.lapply i ∘ₗ e.toLinearMap)
      (g := b.coord i ∘ₗ p) (TensorProduct.ext' fun v w => ?_) t
    simp [p, e, mul_comm]
  rw [hb, hp, map_zero, Finsupp.zero_apply]

end Published2.TensorForms
