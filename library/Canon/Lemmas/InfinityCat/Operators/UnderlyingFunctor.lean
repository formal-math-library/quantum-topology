import Canon.Lemmas.InfinityCat.Operators.PointwiseFunctors
import Canon.Lemmas.InfinityCat.Operators.Retract
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# The monoidal functor of homotopy categories of a symmetric monoidal functor

A symmetric monoidal functor gives a map of categories of operators on homotopy categories, hence
a monoidal functor of the categories of objects over `{*, 1}`; under the equivalences with the
homotopy categories of the underlying infinity-categories it is the functor induced by the
underlying map.

See more: Lurie, *Higher algebra*, Section 2.1.3.

## Main results

* `InfinityCat.Operators.homotopyMap`: the map of categories of operators.
* `InfinityCat.Operators.underlyingColoursIso`: its comparison with the underlying functor.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

namespace Operators

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {F : C.total ⟶ D.total}
  (hF : IsSymMonFunctor C.proj D.proj F)

/-- The map of categories of operators of a symmetric monoidal functor. -/
noncomputable def homotopyMap : OperatorMap (homotopyIndex C.proj) (homotopyIndex D.proj) :=
  ofMap F hF.1 fun x f hf => by
    obtain ⟨e, h₁, h₂, h₃⟩ := C.isSymmetricMonoidal.isCoCartesianFibration.2 x f hf
    exact ⟨e, h₁, h₂, h₃, hF.2 e h₃⟩

/-- The monoidal functor of homotopy categories of a symmetric monoidal functor. -/
noncomputable abbrev homotopyColours :
    Colours (isOperatorCategory_homotopyIndex C) ⥤ Colours (isOperatorCategory_homotopyIndex D) :=
  colourFunctor _ _ (homotopyMap hF)

/-- Under the comparisons with the homotopy categories of the underlying infinity-categories, the
monoidal functor is the one induced by the underlying map. -/
noncomputable def underlyingColoursIso :
    (hoFunctor.map (underlyingMap F hF.1)).toFunctor ⋙ underlyingToColours D ≅
      underlyingToColours C ⋙ homotopyColours hF :=
  let G := (hoFunctor.map (underlyingMap F hF.1)).toFunctor ⋙ underlyingToColours D
  let G' := underlyingToColours C ⋙ homotopyColours hF
  have hobj : ∀ a, (G.obj a).1 = (G'.obj a).1 := fun a => by
    obtain ⟨v, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
    rfl
  NatIso.ofComponents (fun a => eqToIso (Subtype.ext (hobj a))) fun {a b} φ => by
    obtain ⟨v, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
    obtain ⟨w, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq φ
    exact (congrArg (_ ≫ ·) (eqToHom_refl _ rfl)).trans ((Category.comp_id _).trans
      ((Subtype.ext rfl).trans ((Category.id_comp _).symm.trans
        (congrArg (· ≫ _) (eqToHom_refl _ rfl).symm))))

end Operators

end InfinityCat
