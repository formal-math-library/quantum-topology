import Canon.InfinityCat.GammaClassifyingDiagram
import Canon.Lemmas.CobordismProgram.HalfDualizable.ClassificationComplete
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.Links3.HigherCategory.NerveGrid

/-!
# The classifying diagram of the nerve of a category

The classifying diagram of the nerve of a category `C` has the nerves of the groupoids of the chains
of arrows of `C` as its spaces.  It is a complete Segal space.

## Main results

* `Published3.isCompleteNFoldSegal_classifyingSegalSpace_nerve`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory MonoidalClosed Opposite InfinityCat HigherCat

namespace Published3

section Core

variable {A X : SSet.{u}}

/-- A family of simplices lies in the core when its values at all vertices do. -/
theorem mem_core_ihom [Quasicategory X] {l : SimplexCategoryᵒᵖ} {s : ((ihom A).obj X).obj l} :
    s ∈ (core ((ihom A).obj X)).obj l ↔
      ∀ a : A _⦋0⦌, (evalAt X a).app l s ∈ (core X).obj l := by
  constructor
  · intro hs a e
    refine isInvertibleEdge_of_edge_eq ?_ ((hs e).map (evalAt X a))
    exact NatTrans.naturality_apply (evalAt X a) e.op s
  · intro hs e
    refine (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_of_components _ fun k => ?_)
    have h1 := (isInvertibleEdge_iff_edge _).1 (hs k e)
    rw [Edge.mk'_edge] at h1 ⊢
    exact (NatTrans.naturality_apply (evalAt X k) e.op s).symm ▸ h1

end Core

variable (C : Type u) [SmallCategory C]

/-- A chain of arrows lies in the core of the nerve when its arrows are isomorphisms. -/
theorem mem_core_nerve {l : SimplexCategoryᵒᵖ} {s : (nerve C).obj l} :
    s ∈ (core (nerve C)).obj l ↔ s ∈ (Subcomplex.range (nerveMap
      (wideSubcategoryInclusion (MorphismProperty.isomorphisms C)))).obj l := by
  have h (e : ⦋1⦌ ⟶ l.unop) : IsInvertibleEdge (Edge.mk' ((nerve C).map e.op s)) ↔
      IsIso (ComposableArrows.hom ((nerve C).map e.op s)) := by
    refine (isInvertibleEdge_iff_isIso_homEquiv _).trans ?_
    simp only [nerve.homEquiv, Equiv.coe_fn_mk, isIso_comp_left_iff, isIso_comp_right_iff]
    rfl
  refine Iff.trans ?_ (NerveGrid.exists_comp_inclusion_eq_iff
    (P := MorphismProperty.isomorphisms C) (F := s)).symm
  refine ⟨fun hs i j f => ?_, fun hs e => (h e).2 (hs _)⟩
  exact (h (SimplexCategory.mkOfLe i j f.le)).1 (hs _)

/-- The classifying diagram of the nerve of a category is the one of the category. -/
theorem nonempty_nerveClassificationDiagram_iso :
    Nonempty ((MorphismProperty.isomorphisms C).nerveClassificationDiagram ≅
      InfinityCat.classifyingDiagram (nerve C)) := by
  have h : ∀ m : SimplexCategoryᵒᵖ, Subcomplex.range
      (curry (NerveGrid.evalChain (MorphismProperty.isomorphisms C) m)) =
        core ((ihom (SSet.stdSimplex.obj m.unop)).obj (nerve C)) := fun m => by
    ext l s
    exact (NerveGrid.mem_range_curry_evalChain _ (m := m.unop.len) (l := l.unop.len)).trans
      ((forall_congr' fun a => (mem_core_nerve C).symm).trans mem_core_ihom.symm)
  exact ⟨NatIso.ofComponents (fun m => asIso (Subcomplex.toRange
    (curry (NerveGrid.evalChain (MorphismProperty.isomorphisms C) m))) ≪≫
      Subcomplex.eqToIso (h m))
    fun {m m'} θ => (cancel_mono (Subcomplex.ι _)).1 (NerveGrid.map_comp_curry_evalChain _ θ)⟩

/-- The groupoid of the functors from `J` to `C` and their natural isomorphisms. -/
noncomputable def coreIso (J : Type) [SmallCategory J] : Cat.of (Core (J ⥤ C)) ≅
    Cat.of (WideSubcategory ((MorphismProperty.isomorphisms C).functorCategory J)) where
  hom := Functor.toCatHom
    { obj F := ⟨F.of⟩
      map f := ⟨f.iso.hom, fun j => (inferInstance : IsIso (f.iso.hom.app j))⟩ }
  inv := Functor.toCatHom
    { obj F := ⟨F.obj⟩
      map f := ⟨@asIso _ _ _ _ f.hom ((NatTrans.isIso_iff_isIso_app _).2 f.property)⟩ }
  hom_inv_id := Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun F G f => Core.hom_ext
    ((Category.id_comp _).trans (Category.comp_id _)).symm)
  inv_hom_id := rfl

/-- The classification diagram of a category is the classifying diagram of its nerve. -/
theorem nonempty_isoNerve_iso : Nonempty (isoNerve C ≅ InfinityCat.classifyingDiagram (nerve C)) :=
  let e : isoNerve C ≅ (MorphismProperty.isomorphisms C).nerveClassificationDiagram :=
    NatIso.ofComponents (fun m => nerveFunctor.mapIso (coreIso C (Fin (m.unop.len + 1))))
      fun _ => rfl
  ⟨e ≪≫ (nonempty_nerveClassificationDiagram_iso C).some⟩

/-- The classifying diagram of the nerve of a category is a complete Segal space. -/
theorem isCompleteNFoldSegal_classifyingSegalSpace_nerve :
    IsCompleteNFoldSegal (classifyingSegalSpace.obj (nerve C)) :=
  ((NUpleSimplicialSpace.isCompleteNFoldSegal_ofSimplicial_iff (isoNerve C)).2
    (CobordismProgram.HalfDualizableTarget.isCompleteSegalSpace_classification C)).of_iso
      ((NUpleSimplicialSpace.ofSimplicial).mapIso (nonempty_isoNerve_iso C).some)

end Published3
