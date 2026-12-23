/-
Fusion categories of bimodules and categorical Morita equivalence.
-/
import Canon.Lemmas.Ostrik.Morita
import Canon.Lemmas.TensorCat.MoritaEquivalence

/-!
# Fusion categories of bimodules and categorical Morita equivalence

The proofs about solvable fusion categories call `D` an algebra dual of `C` if `D` is the fusion
category of bimodules over a connected special Frobenius algebra of `C`. By Ostrik's theorem this is
the official categorical Morita equivalence of fusion categories.
-/

universe w v u u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

namespace Published2.Links.AlgebraDual

variable (k : Type w) [Field k] [IsAlgClosed k] (D : Type u₂) [Category.{v} D] [Preadditive D]
  [Linear k D] [MonoidalCategory D] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

/-- A linear monoidal category `D` is an algebra dual of a fusion category `C` over an algebraically
closed field if and only if `D` is a fusion category that is Morita equivalent to `C`. -/
theorem isAlgebraDual_iff :
    IsAlgebraDual k D C ↔ IsFusion k D ∧ IsMoritaEquivalent k C D := by
  constructor
  · rintro ⟨_, _, _, _, _, B, hfrob, -, hfus, hDB⟩
    have hD : IsFusion k D := hDB.symm.isFusion
    exact ⟨hD, isMoritaEquivalent_bimodCat inferInstance B hfrob.isSeparableAlgebra hDB⟩
  · rintro ⟨_, h⟩
    exact isAlgebraDual_of_isMoritaEquivalent k (.refl k C) h

end Published2.Links.AlgebraDual
