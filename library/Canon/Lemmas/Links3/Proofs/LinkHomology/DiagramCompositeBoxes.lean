import Canon.Lemmas.Links3.Proofs.LinkHomology.BoxSpaces
import Canon.Lemmas.Links3.Proofs.LinkHomology.Diagrams
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.DiagramRefinementExistence
import Canon.Published3.Burnside.CompBoxes

/-!
# Composites of little boxes along a diagram in the Burnside category

For two composable morphisms, a diagram in the Burnside category gives two correspondences. Some
proofs compose the little boxes that are labelled by them along the span data of the diagram
(`Canon.LinkHomology.BurnsideFunctor.compBoxes`); officially they are composed along a lax functor
(`Published3.BurnsideFunctor.compBoxes`). The two composites agree.

## Main results

* `Published3.Links.DiagramCompositeBoxes.compBoxes_eq`: the composites along a lax functor and
  along its span data are equal.
* `Published3.Links.DiagramCompositeBoxes.box_compBoxes`: the same for any span data that are
  isomorphic to those of the lax functor.
-/

open CategoryTheory Burnside
open Canon.LinkHomology (BoxSpace)
open Published3.Links.Diagrams Published3.Links.LittleBoxes

universe v u

namespace Published3.Links.DiagramCompositeBoxes

variable {C : Type u} [Category.{v} C]
  {L : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{0}} {k : ℕ} {x y z : C}
  {f : x ⟶ y} {g : y ⟶ z}

/-- The box of a composite label is the box of its second part inside that of its first part. -/
theorem boxOfConfig_compBoxes (c₂ : BoxMap.Config k (L.map g.toLoc).source)
    (c₁ : BoxMap.Config k (L.map f.toLoc).source) (p : (L.map f.toLoc ≫ L.map g.toLoc).carrier) :
    boxOfConfig (BurnsideFunctor.compBoxes L f g c₂ c₁) ((L.mapComp f.toLoc g.toLoc).toEquiv p) =
      (boxOfConfig c₁ p.1.2).comp (boxOfConfig c₂ p.1.1) :=
  Canon.LinkHomology.Box.ext (relabel_lower _ (boxComp c₂ c₁) p)
    (relabel_upper _ (boxComp c₂ c₁) p)

/-- **Composites of little boxes.** Let the span data `F` be isomorphic to those of the lax functor
`L`. When corresponding labels of two morphisms have equal boxes, so have corresponding labels of
their composite. -/
theorem box_compBoxes {F : Canon.LinkHomology.BurnsideFunctor C} (φ : Iso (toDiagram L) F)
    {e₁ : BoxSpace k (F.src : F.hom f → F.obj x)} {e₂ : BoxSpace k (F.src : F.hom g → F.obj y)}
    {c₁ : BoxMap.Config k (L.map f.toLoc).source} {c₂ : BoxMap.Config k (L.map g.toLoc).source}
    (h₁ : ∀ a, e₁.box (φ.hom f a) = boxOfConfig c₁ a)
    (h₂ : ∀ b, e₂.box (φ.hom g b) = boxOfConfig c₂ b) (p : (L.map (f ≫ g).toLoc).carrier) :
    (F.compBoxes rfl e₁ e₂).box (φ.hom (f ≫ g) p) =
      boxOfConfig (BurnsideFunctor.compBoxes L f g c₂ c₁) p := by
  obtain ⟨q, rfl⟩ := (L.mapComp f.toLoc g.toLoc).toEquiv.surjective p
  have h : (L.mapComp f.toLoc g.toLoc).toEquiv q =
      (toDiagram L).comp (rfl : f ≫ g = f ≫ g) ⟨(q.1.1, q.1.2), q.2.symm⟩ :=
    (congrArg (fun η => η.toEquiv q) (Category.comp_id (L.mapComp f.toLoc g.toLoc))).symm
  exact (congrArg (F.compBoxes rfl e₁ e₂).box
    ((congrArg (φ.hom (f ≫ g)) h).trans (φ.hom_comp rfl q.1.2 q.1.1 q.2.symm))).trans
      ((F.compBoxes_box_comp rfl e₁ e₂ _).trans
        ((congrArg₂ Canon.LinkHomology.Box.comp (h₁ _) (h₂ _)).trans
          (boxOfConfig_compBoxes c₂ c₁ q).symm))

/-- **Composites of little boxes.** The composite of two collections of boxes along the span data of
a lax functor is their composite along the functor. -/
theorem compBoxes_eq (c₂ : BoxMap.Config k (L.map g.toLoc).source)
    (c₁ : BoxMap.Config k (L.map f.toLoc).source) :
    (toDiagram L).compBoxes rfl (toBoxSpace c₁) (toBoxSpace c₂) =
      toBoxSpace (BurnsideFunctor.compBoxes L f g c₂ c₁) := by
  refine Canon.LinkHomology.BoxSpace.ext (funext fun p => ?_)
  exact box_compBoxes (L := L) (F := toDiagram L)
    ⟨fun _ => .refl _, fun _ => .refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ _ => rfl⟩ (fun _ => rfl) (fun _ => rfl) p

end Published3.Links.DiagramCompositeBoxes
