import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal
import Canon.Lemmas.FoundationalLemmas.Cofinal.OppositeCommas
import Canon.Lemmas.HigherCat.HomotopyColimitInvariance

/-!
# Homotopy colimits along homotopy final functors

Let `Φ : I ⥤ J` be a functor of small categories such that for every object `j` of `J` the
category of maps from `j` to values of `Φ` has a weakly contractible nerve. For every diagram
`F` of simplicial sets on `J` the homotopy colimit of the restriction of `F` along `Φ` is weakly
equivalent to that of `F`: in each degree the functor between the categories of elements has the
same property, so Quillen's Theorem A applies. Consequently a map of diagrams that is a weak
equivalence at the objects of such a full subcategory induces a weak equivalence of homotopy
colimits.

## Main results

* `HigherCat.homotopyColimit.isWeakEquivalence_pre_of_contractible`
* `HigherCat.isWeakEquivalence_homotopyColimit_map_of_final`
-/

universe u

open CategoryTheory

namespace HigherCat

variable {I J : Type u} [SmallCategory I] [SmallCategory J] (Φ : I ⥤ J)

namespace homotopyColimit

/-- The functor from the category of maps from an object `j` to values of `Φ` to the category of
maps from an element over `j` to values of the functor induced by `Φ` on elements. -/
def structuredArrowElements (P : J ⥤ Type u) (e : P.Elements) :
    StructuredArrow e.1 Φ ⥤ StructuredArrow e (Functor.Elements.precomp Φ P) where
  obj a := StructuredArrow.mk (S := e) (T := Functor.Elements.precomp Φ P)
    (Y := (Φ ⋙ P).elementsMk a.right (P.map a.hom e.2)) ⟨a.hom, rfl⟩
  map {a b} f := StructuredArrow.homMk ⟨f.right, by
      change P.map (Φ.map f.right) (P.map a.hom e.2) = P.map b.hom e.2
      rw [← Functor.map_comp_apply, StructuredArrow.w]⟩ (CategoryOfElements.ext _ _ _
        (StructuredArrow.w f))

instance (P : J ⥤ Type u) (e : P.Elements) : (structuredArrowElements Φ P e).IsEquivalence where
  faithful := ⟨fun h => StructuredArrow.hom_ext _ _
    (congrArg (fun h => (h.right).1) h)⟩
  full := ⟨fun {a b} f => ⟨StructuredArrow.homMk (f.right.1 : a.right ⟶ b.right)
    (congrArg Subtype.val (StructuredArrow.w f)), rfl⟩⟩
  essSurj := ⟨fun b => ⟨StructuredArrow.mk (Y := b.right.1) b.hom.1, ⟨StructuredArrow.isoMk
    (CategoryOfElements.isoMk (F := Φ ⋙ P) _ _ (Iso.refl b.right.1 :)
      ((ConcreteCategory.congr_hom ((Φ ⋙ P).map_id _) _).trans b.hom.2))
    (CategoryOfElements.ext _ _ _ ((congrArg (b.hom.1 ≫ ·) (Φ.map_id _)).trans
      (Category.comp_id _)))⟩⟩⟩

/-- The map from the homotopy colimit of the restriction of a diagram along a functor to that of
the diagram. -/
def pre (F : J ⥤ SSet.{u}) :
    (homotopyColimit I).obj (Φ ⋙ F) ⟶ (homotopyColimit J).obj F where
  app k := ↾fun c => (c : ComposableArrows _ _) ⋙ Functor.Elements.precomp Φ (F.flip.obj k)
  naturality k k' θ := by
    ext c
    rfl

/-- The restriction along a functor is natural in the diagram. -/
theorem pre_comp_map {F F' : J ⥤ SSet.{u}} (φ : F ⟶ F') :
    pre Φ F ≫ (homotopyColimit J).map φ =
      (homotopyColimit I).map (Functor.whiskerLeft Φ φ) ≫ pre Φ F' := by
  ext k c
  rfl

/-- **Quillen's Theorem A for homotopy colimits.** If all categories of maps from objects of `J`
to values of `Φ` have weakly contractible nerves, then the homotopy colimit of the restriction of
a diagram along `Φ` is weakly equivalent to that of the diagram. -/
theorem isWeakEquivalence_pre_of_contractible (F : J ⥤ SSet.{u})
    (h : ∀ j, IsWeakEquivalence
      (SSet.stdSimplex.isTerminalObj₀.from (nerve (StructuredArrow j Φ)))) :
    IsWeakEquivalence (pre Φ F) := by
  let α : (Φ ⋙ F).flip ⋙ Functor.elementsFunctor ⋙ nerveFunctor ⟶
      F.flip ⋙ Functor.elementsFunctor ⋙ nerveFunctor :=
    { app := fun k => nerveMap (Functor.Elements.precomp Φ (F.flip.obj k))
      naturality := fun _ _ _ => rfl }
  exact CobordismProgram.Bisimplicial.isWeakEquivalence_diag_map α fun k =>
    FoundationalLemmas.Cofinal.isWeakEquivalence_of_isCofinal
      (FoundationalLemmas.Cofinal.isLeftCofinal_nerveMap_of_isWeakEquivalence
        (Functor.Elements.precomp Φ (F.flip.obj k)) fun e =>
          FoundationalLemmas.Cofinal.isWeakEquivalence_nerve_of_equivalence
            (structuredArrowElements Φ (F.flip.obj k) e).asEquivalence.symm (h e.1))

end homotopyColimit

/-- A map of diagrams of simplicial sets that is a weak equivalence at the values of a functor
`Φ` induces a weak equivalence of homotopy colimits if all categories of maps from objects to
values of `Φ` have weakly contractible nerves. -/
theorem isWeakEquivalence_homotopyColimit_map_of_final {F F' : J ⥤ SSet.{u}} (φ : F ⟶ F')
    (h : ∀ j, IsWeakEquivalence
      (SSet.stdSimplex.isTerminalObj₀.from (nerve (StructuredArrow j Φ))))
    (hφ : ∀ i, IsWeakEquivalence (φ.app (Φ.obj i))) :
    IsWeakEquivalence ((homotopyColimit J).map φ) := by
  refine (homotopyColimit.isWeakEquivalence_pre_of_contractible Φ F h).of_comp_left ?_
  rw [homotopyColimit.pre_comp_map]
  exact (isWeakEquivalence_homotopyColimit_map (Functor.whiskerLeft Φ φ) hφ).comp
    (homotopyColimit.isWeakEquivalence_pre_of_contractible Φ F' h)

end HigherCat
