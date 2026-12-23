import Canon.HigherCat.ModelObject
import Canon.Lemmas.CobordismGeneral.Localisation.DiagramFunctor
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.Quasicategory.CurryEvaluation

/-!
# Functors between images in an ∞-category and their classes up to homotopy

A natural transformation between `Γ`-objects of complete n-fold Segal spaces gives an edge between
their images in the ∞-category of diagrams in `C`. Composites of edges there are composites in its
homotopy category, to which the strict diagrams map by
`CobordismGeneral.Localisation.diagramFunctor`.

## Main definitions and results

* `HigherCat.InftyNCat.imageEdge`: the edge of a natural transformation.
* `HigherCat.InftyNCat.exists_compStruct_imageEdge`,
  `HigherCat.InftyNCat.nonempty_compStruct_id_of_imageEdge`: factorisations through it, and their
  uniqueness.
* `HigherCat.InftyNCat.nonempty_iso_of_compStruct`: edges inverse to one another.
-/

universe u

open CategoryTheory MonoidalClosed Simplicial Opposite SSet.Truncated
open CobordismGeneral.Localisation
open InfinityCat.TwoCells (exists_homMk_eq nonempty_compStruct_iff)

namespace HigherCat.InftyNCat

variable {n : ℕ} {C : SSet.{u + 1}} (L : nerve (InftyNCat.{u} n) ⟶ C)
  {A E B : SegalGamma ⥤ InftyNCat.{u} n} (g : E ⟶ B)

/-- The morphism between the images in `C` of two `Γ`-objects that is given by a natural
transformation. -/
noncomputable def imageEdge : SSet.Edge (X := SSet.Fun SegalGamma.liftedNerve C)
    (SSet.diagramVertex (imageDiagram L E)) (SSet.diagramVertex (imageDiagram L B)) :=
  ((nerve.edgeMk g).map (diagramMap SegalGamma L)).ofEq (diagramObj_eq SegalGamma L E)
    (diagramObj_eq SegalGamma L B)

/-- The component at `⟨k⟩` is the image of the component of the natural transformation. -/
theorem imageEdge_map_evalAt (k : SegalGamma) :
    ((imageEdge L g).map (SSet.evalAt C (SegalGamma.vertex k))).edge =
      ((nerve.edgeMk (g.app k)).map L).edge := by
  change (SSet.evalAt C (SegalGamma.vertex k)).app _ (((ihom SegalGamma.liftedNerve).map L).app _
    (SSet.yonedaEquiv (curry (chainFamily (q := ⦋1⦌) (ComposableArrows.mk₁ g))))) = _
  rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, ← curry_natural_right,
    SSet.curry_comp_evalAt, ← Category.assoc, SSet.yonedaEquiv_comp]
  refine congrArg (L.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (g.app k ≫ ·) (B.map_id k)).trans (Category.comp_id _)

variable [SSet.Quasicategory C] {L g}

/-- Morphisms between images factor through the image of a natural transformation `g` when
composition with `g` is surjective on maps up to homotopy. -/
theorem exists_compStruct_imageEdge
    (h : Function.Surjective fun f : (diagramFunctor SegalGamma L).obj A ⟶
      (diagramFunctor SegalGamma L).obj E => f ≫ (diagramFunctor SegalGamma L).map g)
    (F : SSet.Edge (X := SSet.Fun SegalGamma.liftedNerve C)
      (SSet.diagramVertex (imageDiagram L A)) (SSet.diagramVertex (imageDiagram L B))) :
    ∃ f, Nonempty (SSet.Edge.CompStruct f (imageEdge L g) F) := by
  let o := diagramObj_eq SegalGamma L
  obtain ⟨m, hm⟩ := h (HomotopyCategory.homMk (F.ofEq (o A).symm (o B).symm).toTruncated)
  obtain ⟨f, rfl⟩ := exists_homMk_eq m
  obtain ⟨s⟩ := (nonempty_compStruct_iff f _ _).2 hm
  exact ⟨f.ofEq (o A) (o E), ⟨s.ofEq rfl rfl rfl⟩⟩

/-- Such a factorisation is unique up to homotopy when composition with `g` is injective on maps up
to homotopy. -/
theorem nonempty_compStruct_id_of_imageEdge
    (h : Function.Injective fun f : (diagramFunctor SegalGamma L).obj A ⟶
      (diagramFunctor SegalGamma L).obj E => f ≫ (diagramFunctor SegalGamma L).map g)
    {F : SSet.Edge (X := SSet.Fun SegalGamma.liftedNerve C)
      (SSet.diagramVertex (imageDiagram L A)) (SSet.diagramVertex (imageDiagram L B))} {f f'}
    (s : SSet.Edge.CompStruct f (imageEdge L g) F)
    (s' : SSet.Edge.CompStruct f' (imageEdge L g) F) :
    Nonempty (SSet.Edge.CompStruct f (SSet.Edge.id _) f') := by
  let o := diagramObj_eq SegalGamma L
  have e := (nonempty_compStruct_iff (f.ofEq (o A).symm (o E).symm)
    ((nerve.edgeMk g).map (diagramMap SegalGamma L)) (F.ofEq (o A).symm (o B).symm)).1
      ⟨s.ofEq rfl rfl rfl⟩
  have e' := (nonempty_compStruct_iff (f'.ofEq (o A).symm (o E).symm)
    ((nerve.edgeMk g).map (diagramMap SegalGamma L)) (F.ofEq (o A).symm (o B).symm)).1
      ⟨s'.ofEq rfl rfl rfl⟩
  obtain ⟨t⟩ := (nonempty_compStruct_iff (f.ofEq (o A).symm (o E).symm) (SSet.Edge.id _)
    (f'.ofEq (o A).symm (o E).symm)).2 ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans
      ((Category.comp_id _).trans (h (e.trans e'.symm))))
  exact ⟨t.ofEq rfl (congrArg (fun x => (SSet.Edge.id x).edge) (o E)) rfl⟩

/-- Morphisms between images that are inverse to one another up to homotopy. -/
theorem nonempty_iso_of_compStruct
    {f : SSet.Edge (X := SSet.Fun SegalGamma.liftedNerve C)
      (SSet.diagramVertex (imageDiagram L E)) (SSet.diagramVertex (imageDiagram L B))}
    {f' : SSet.Edge (X := SSet.Fun SegalGamma.liftedNerve C)
      (SSet.diagramVertex (imageDiagram L B)) (SSet.diagramVertex (imageDiagram L E))}
    (s : SSet.Edge.CompStruct f f' (SSet.Edge.id _))
    (s' : SSet.Edge.CompStruct f' f (SSet.Edge.id _)) :
    Nonempty ((diagramFunctor SegalGamma L).obj E ≅ (diagramFunctor SegalGamma L).obj B) := by
  let o := diagramObj_eq SegalGamma L
  have hid : ∀ X, (SSet.Edge.id (SSet.diagramVertex (imageDiagram L X))).edge =
      (SSet.Edge.id (diagramObj SegalGamma L X)).edge := fun X =>
    congrArg (fun x => (SSet.Edge.id x).edge) (o X).symm
  exact ⟨⟨HomotopyCategory.homMk (f.ofEq (o E).symm (o B).symm).toTruncated,
    HomotopyCategory.homMk (f'.ofEq (o B).symm (o E).symm).toTruncated,
    ((nonempty_compStruct_iff _ _ (SSet.Edge.id _)).1 ⟨s.ofEq rfl rfl (hid E)⟩).trans
      (HomotopyCategory.homMk_id _),
    ((nonempty_compStruct_iff _ _ (SSet.Edge.id _)).1 ⟨s'.ofEq rfl rfl (hid B)⟩).trans
      (HomotopyCategory.homMk_id _)⟩⟩

end HigherCat.InftyNCat
