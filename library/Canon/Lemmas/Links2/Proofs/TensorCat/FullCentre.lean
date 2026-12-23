import Canon.Lemmas.TensorCat.FullCentre.UniversalProperty

/-!
# Full centres and universal actions

`TensorCat.FullCentre.IsCounit L e` says that an algebra `L` of the Drinfeld centre of `C` acts on
a module category `M` by a morphism of module endofunctors `e : L ⊙ₗ - ⟶ 𝟭` that is multiplicative,
unital and universal. `TensorCat.IsFullCentre C M L` says that `L` is a full centre of `M`, that
is, that there is such a counit.

## Main results

* `Published2.Links.FullCentre.isFullCentre_iff`: an algebra of the centre is a full centre exactly
  when it has a counit.
-/

universe w v u v₃ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open TensorCat TensorCat.FullCentre

namespace Published2.Links.FullCentre

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]
  [∀ X : C, PreservesFiniteColimits (actionLeft M X)]

/-- An algebra of the Drinfeld centre of a linear monoidal category is a full centre of a linear
module category exactly when some morphism from its action to the identity module endofunctor is a
counit: multiplicative, unital and universal. -/
theorem isFullCentre_iff (L : DrinfeldCenter C) [MonObj L] :
    IsFullCentre C M L ↔
      ∃ e : centerObj k M (ModFunctor.toCenter L) ⟶ 𝟙_ (ModuleEnd k C M), IsCounit L e :=
  isFullCentre_iff_exists_isCounit k L

end Published2.Links.FullCentre
