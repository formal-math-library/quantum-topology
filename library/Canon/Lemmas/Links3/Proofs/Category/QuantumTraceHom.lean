import Canon.Other.Proofs.Lemmas.Category.QuantumTrace.Splitting
import Canon.Published3.TensorCat.LeftQuantumTrace

/-!
# Quantum traces as linear maps

The left quantum trace is one linear map in the proofs and in `Published3.leftQuantumTrace`. The
right quantum trace is the left one of the dual morphism.
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.QuantumTraceHom

universe v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]

/-- The left quantum trace is the official one. -/
theorem leftQuantumTraceHom_eq (X : C) :
    Canon.leftQuantumTraceHom k X = leftQuantumTrace k X :=
  rfl

/-- The right quantum trace of a morphism is the official left quantum trace of its dual. -/
theorem rightQuantumTraceHom_apply {X : C} (b : (Xᘁ)ᘁ ⟶ X) :
    Canon.rightQuantumTraceHom k X b = leftQuantumTrace k Xᘁ (bᘁ) :=
  (Canon.leftQuantumTrace_rightAdjointMate b).symm

end Published3.Links.QuantumTraceHom
