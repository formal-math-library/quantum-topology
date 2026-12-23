import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Endofunctors
import Canon.Lemmas.Links2.Proofs.TensorCat.Bimodule
import Canon.Published2.BimoduleTranslation

/-!
# Right translations of a bimodule category between tensor categories

The 1-morphisms from `C` to `D` in the Morita category of tensor categories are bimodule
categories in the sense of `Canon.BimoduleCategory`: the coherence of
`TensorCat.BimoduleCategory` together with right exactness of the actions.  In both senses the
right action of an object `d` of `D` is a functor of left `C`-module categories, and the two
module structures on it are equal.

## Main results

* `Published2.Links.TensorCat.translationLinear_eq`: the module structures of `m ↦ m ⊙ᵣ d`.
-/

universe w v u

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

namespace Published2.Links.TensorCat

/-- The coherence of a bimodule category over a commutative ring, without the exactness of its
actions. -/
abbrev coherence (k : Type w) [CommRing k] (C D M : Type u) [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [Linear k C] [Category.{v} D] [MonoidalCategory D] [Preadditive D]
    [Linear k D] [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [MonoidalRightAction D M] [B : Canon.BimoduleCategory k C D M] :
    _root_.TensorCat.BimoduleCategory C D M where
  middleAssocIso := B.middle
  middleAssocIso_hom_naturality := fun {c c' m m' d d'} f g h => by
    simp only [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def,
      MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
    rw [B.middle_naturality_right, reassoc_of% (B.middle_naturality c' g d),
      reassoc_of% (B.middle_naturality_left f m d)]
  pentagon_left := fun c c' m d => (B.pentagon_left c c' m d).symm
  pentagon_right := B.pentagon_right
  triangle_left := B.triangle_left
  triangle_right := B.triangle_right

/-- Over a field this is the structure that `bimoduleCategoryEquiv` assigns to a bimodule
category. -/
theorem bimoduleCategoryEquiv_val (k : Type w) [Field k] (C D M : Type u) [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] [Category.{v} D] [MonoidalCategory D]
    [Preadditive D] [Linear k D] [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] (B : Canon.BimoduleCategory k C D M) :
    (bimoduleCategoryEquiv k C D M B).1 = coherence k C D M :=
  rfl

variable {k : Type w} [CommRing k] {C D : Canon.TensorCat.{w, v, u} k}

/-- For a bimodule category `M` between tensor categories `C` and `D` and an object `d` of `D`,
the structure of a functor of left `C`-module categories on `m ↦ m ⊙ᵣ d` is the one given by the
middle associativity constraints of `M`. -/
theorem translationLinear_eq (M : Canon.TensorCatBimodule C D) (d : D.carrier) :
    letI := coherence k C.carrier D.carrier M.carrier
    BraidedDualizability.Objects.translationLinear M d =
      BimoduleTranslation.moduleStructure C.carrier M.carrier d :=
  rfl

end Published2.Links.TensorCat
