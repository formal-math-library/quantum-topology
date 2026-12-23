import Canon.Lemmas.InfinityCat.Operators.ProjectionMap
import Canon.Lemmas.InfinityCat.Operators.TensorHomotopies

/-!
# Colours as objects of the underlying homotopy category

A colour of a symmetric monoidal infinity-category is a vertex over `{*, 1}`, so the colours are
the objects of the homotopy category of the underlying infinity-category, and the comparison
has an inverse on the nose.

## Main definitions and results

* `InfinityCat.Operators.coloursToUnderlying`: the inverse.
* `InfinityCat.Operators.coloursToUnderlying_comp_functor`: symmetric monoidal functors commute
  with it.
-/

universe u

open CategoryTheory SSet Simplicial

noncomputable section

namespace InfinityCat.Operators

open SymmetricMonoidalInfinityCategory

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- The object of the underlying homotopy category of a colour. -/
def underlyingObj (X : Colours (isOperatorCategory_homotopyIndex C)) : UnderlyingHo C :=
  Truncated.HomotopyCategory.mk ⟨X.1.as.as,
    (vertex_mem_fibre_iff C.proj (NFin.pt 1) _).2 (nerveEquiv.injective X.2)⟩

/-- It is inverse to the comparison. -/
theorem underlyingToColours_underlyingObj (X : Colours (isOperatorCategory_homotopyIndex C)) :
    (underlyingToColours C).obj (underlyingObj C X) = X :=
  rfl

/-- The morphism of the underlying homotopy category of a morphism of colours. -/
def underlyingHom {X Y : Colours (isOperatorCategory_homotopyIndex C)} (m : X ⟶ Y) :
    underlyingObj C X ⟶ underlyingObj C Y :=
  (underlyingToColours C).preimage (X := underlyingObj C X) (Y := underlyingObj C Y) m

/-- The image of a morphism under the comparison is that morphism. -/
theorem underlyingToColours_map_underlyingHom
    {X Y : Colours (isOperatorCategory_homotopyIndex C)} (m : X ⟶ Y) :
    (underlyingToColours C).map (underlyingHom C m) = m :=
  (underlyingToColours C).map_preimage (X := underlyingObj C X) (Y := underlyingObj C Y) m

/-- The colours as the underlying homotopy category. -/
def coloursToUnderlying :
    Colours (isOperatorCategory_homotopyIndex C) ⥤ UnderlyingHo C where
  obj := underlyingObj C
  map := underlyingHom C
  map_id X := (underlyingToColours C).map_injective
    ((underlyingToColours_map_underlyingHom C _).trans
      ((underlyingToColours C).map_id (underlyingObj C X)).symm)
  map_comp {X Y Z} m m' := (underlyingToColours C).map_injective
    ((underlyingToColours_map_underlyingHom C (m ≫ m')).trans
      (((underlyingToColours C).map_comp (underlyingHom C m) (underlyingHom C m')).trans
        (congrArg₂ (fun (a : X ⟶ Y) (b : Y ⟶ Z) => a ≫ b)
          (underlyingToColours_map_underlyingHom C m)
          (underlyingToColours_map_underlyingHom C m'))).symm)

variable {C} {D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f)

/-- **Symmetric monoidal functors commute with the inverse comparison.** -/
theorem coloursToUnderlying_comp_functor :
    colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
        (ofSymMon hf) ⋙ coloursToUnderlying D =
      coloursToUnderlying C ⋙ HoCat.functor (underlyingFunctor hf) :=
  CategoryTheory.Functor.hext (fun ⟨a, _⟩ => by
      obtain ⟨v, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
      rfl) fun X Y m => by
    obtain ⟨⟨v⟩, hv⟩ := X
    refine heq_of_eq ?_
    refine (underlyingToColours D).map_injective ?_
    refine (underlyingToColours_map_underlyingHom D _).trans ?_
    have h := (underlyingToColoursIso hf).hom.naturality ((coloursToUnderlying C).map m)
    refine Eq.trans ?_ (((Category.comp_id _).symm.trans h).trans (Category.id_comp _))
    exact (congrArg _ (underlyingToColours_map_underlyingHom C m)).symm

end InfinityCat.Operators
