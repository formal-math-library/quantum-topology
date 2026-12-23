import Canon.Comodule.Category
import Canon.Lemmas.AffineGroup.Cohomological.ModuleOperations
import Canon.Lemmas.InvariantTheory.Comodule.Algebra
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The product of coactions on a tensor product over a comodule algebra

Let the coaction on an algebra `A` be multiplicative and let `V` be a comodule. The coaction on
`A ⊗ V` is semilinear for the action of `A` on the first factor. The vectors of `V` sit in `A ⊗ V`
as a subcomodule, and the action `A ⊗ M → M` of `A` on an equivariant module is equivariant.
-/

open TensorProduct

universe u

namespace RightComodule

variable {k H A V : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [AddCommGroup V] [Module k V]

/-- A comodule structure on a vector space, as an object of the category of comodules. -/
abbrev asComod (P : RightComodule k H V) : Comod.{u, u, u} k H where
  carrier := V
  coact := P.coact
  coassoc := P.coassoc
  counit := LinearMap.ext fun v => (TensorProduct.rid k V).injective <|
    (LinearMap.congr_fun P.coact_counit v).trans (by simp)

/-- Multiplication by a product of algebra elements is the action of the first one. -/
theorem mulTensor_mul (s t : A ⊗[k] H) (r : V ⊗[k] H) : Comod.mulTensor k A V H ((s * t) ⊗ₜ r) =
    tensorAct H (A ⊗[k] V) s (Comod.mulTensor k A V H (t ⊗ₜ r)) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_mul, add_tmul, map_add, LinearMap.add_apply, hx, hy]
  | tmul a h =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [mul_add, add_tmul, map_add, hx, hy]
    | tmul b g =>
      induction r using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul v c => simp [smul_tmul', mul_assoc]

/-- Multiplication by one. -/
theorem mulTensor_one (r : V ⊗[k] H) :
    Comod.mulTensor k A V H (1 ⊗ₜ r) = (TensorProduct.mk k A V 1).rTensor H r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy]
  | tmul v c => simp [Algebra.TensorProduct.one_def]

/-- The action `A ⊗ V → V` of an algebra on a module turns the product into the action. -/
theorem rTensor_mulTensor [Module A V] [IsScalarTower k A V] (s : A ⊗[k] H) (r : V ⊗[k] H) :
    (((LinearMap.id : V →ₗ[k] V).liftBaseChange A).restrictScalars k).rTensor H
      (Comod.mulTensor k A V H (s ⊗ₜ r)) = tensorAct H V s r := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_tmul, map_add, LinearMap.add_apply, hx, hy]
  | tmul a h =>
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul v c => simp

/-- Equivariant maps with the same map of modules are equal. -/
theorem EquivariantModule.Hom.ext {P : RightComodule k H A} {M N : EquivariantModule P}
    {f g : Hom M N} (h : f.toLinearMap = g.toLinearMap) : f = g := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  obtain rfl : f = g := h
  rfl

end RightComodule
