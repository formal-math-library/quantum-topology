import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.TensorFunctor
import Canon.HigherCat.SpecialGamma.Witnesses.AddedBasePoint

/-!
# Labels

The proofs on field theories of dimension two call the objects `⟨1⟩` and `⟨2⟩` of Segal's category
`Γ` one and two labels, and the two Segal maps `⟨2⟩ ⟶ ⟨1⟩` the first and the second of two labels.
They are the official objects and maps, in `HigherCat.SegalGamma` and, under the isomorphism of the
two categories of finite pointed sets, in `CategoryTheory.FinPointed`.
-/

open CategoryTheory HigherCat
open HigherCat.SpecialGammaSanity (toFinPointed)
open CobordismLow.DimensionTwo.DualPart

namespace Published2.Links.Labels

/-- Two labels are the official pointed set with two elements besides the base point. -/
theorem twoLabel_eq :
    twoLabel = ((2 : ℕ) : HigherCat.SegalGamma) ∧ toFinPointed.obj twoLabel = FinPointed.of 2 :=
  ⟨rfl, rfl⟩

/-- One label is the official pointed set with one element besides the base point. -/
theorem oneLabel_eq :
    oneLabel = ((1 : ℕ) : HigherCat.SegalGamma) ∧ toFinPointed.obj oneLabel = FinPointed.of 1 :=
  ⟨rfl, rfl⟩

/-- The first of two labels is the official Segal map that keeps the first element. -/
theorem fstLabel_eq :
    fstLabel = SegalGamma.segalMorphism 2 0 ∧ toFinPointed.map fstLabel = FinPointed.proj 2 0 := by
  refine ⟨rfl, InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => ?_))⟩
  revert x
  decide

/-- The second of two labels is the official Segal map that keeps the second element. -/
theorem sndLabel_eq :
    sndLabel = SegalGamma.segalMorphism 2 1 ∧ toFinPointed.map sndLabel = FinPointed.proj 2 1 := by
  refine ⟨rfl, InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => ?_))⟩
  revert x
  decide

end Published2.Links.Labels
