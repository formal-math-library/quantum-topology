/-
The identity functor of graded vector spaces with a twisted module structure.
-/
import Canon.Lemmas.TensorCat.VecG.CharacterLineator
import Canon.TensorCat.ModuleEnd

/-!
# The identity functor with a twisted module structure

* `Published2.UnitaryDual.twistedIdentity ω χ`: the identity functor of the graded vector spaces, as
  a module endofunctor whose module structure is twisted by the character `χ`.
-/

noncomputable section

namespace Published2.UnitaryDual

open CategoryTheory TensorCat groupCohomology

variable {G : Type} [Group G] (ω : mulCocycles₃ G ℂˣ) (χ : G →* ℂˣ)

/-- The identity functor of the graded vector spaces, with the module structure twisted by a
character. -/
def twistedIdentity : ModuleEnd ℂ (VecG ℂ ω) (VecG ℂ ω) where
  toFunctor := 𝟭 _
  additive := inferInstance
  linear := inferInstance
  preservesFiniteColimits := inferInstance
  leftLinear := VecG.twistedLineator ω χ

end Published2.UnitaryDual
