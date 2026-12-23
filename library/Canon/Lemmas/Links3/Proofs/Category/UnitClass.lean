import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.Other.Proofs.Lemmas.Category.Modular.Orthogonality
import Canon.TensorCat.Simples

/-!
# The class of the tensor unit of a fusion category

The proofs about modular categories name the class of the tensor unit among the classes of simple
objects.  A fusion category in the sense of these proofs is an official one, the classes of simple
objects are the official ones, and the two classes of the unit agree.

## Main results

* `Published3.Links.unitClass_agreement`
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace Published3.Links

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- **The class of the tensor unit** of a fusion category is the official one. -/
theorem unitClass_agreement [Canon.IsFusionCategory k C] :
    have := TensorCat.IsFusion.of_otherFusionCategory k C
    TensorCat.otherSimpleClassEquiv (Canon.unitClass k C) = TensorCat.SimpleClass.unit k C :=
  rfl

end Published3.Links
