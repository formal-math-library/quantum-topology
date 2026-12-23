import Canon.Lemmas.CategoryTheory.EqToHomIdentification
import Canon.Lemmas.InfinityCat.Operators.RestrictionComparisons

/-!
# Evaluations, postcomposition and classes of edges

Evaluation of a diagram at a vertex is the colour of its value, evaluation along an edge is an
identification at a constant diagram, and the colour functor of a symmetric monoidal functor
sends the class of an edge to that of its image.

See more: Lurie, *Higher algebra*, Remark 2.1.3.4.

## Main results

* `InfinityCat.Operators.evalFunctor_obj_of_eq`: values.
* `InfinityCat.Operators.evalTransport_app_const`: transport at a constant.
* `InfinityCat.Operators.colourFunctor_map_homMk`: classes of edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace Operators

open SymmetricMonoidalInfinityCategory

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {K : SSet.{u}}

/-- Evaluation carries the object of a map to the colour of an equal value. -/
theorem evalFunctor_obj_of_eq {p : K ⟶ (underlying C.proj : SSet.{u})} (z : K _⦋0⦌)
    {y : (underlying C.proj : SSet.{u}) _⦋0⦌} (h : p.app _ z = y) :
    (evalFunctor C z).obj (diagramColour p) = colourAt C y :=
  (colour_eval p z).trans (congrArg (colourAt C) h)

/-- Evaluation along an edge at a map is the class of the image of the edge. -/
theorem evalTransport_app_of_eq {z z' : K _⦋0⦌} (e : Edge z z')
    (p : K ⟶ (underlying C.proj : SSet.{u})) {X : DiagramColours C K} (hX : X = diagramColour p) :
    ∃ h h', (evalTransport C e).app X = eqToHom h ≫
      (underlyingToColours C).map (Truncated.HomotopyCategory.homMk (e.map p).toTruncated) ≫
        eqToHom h' := by
  subst hX
  exact ⟨_, _, evalTransport_app_diagramColour e p (colour_eval p z) (colour_eval p z').symm⟩

/-- Evaluation along an edge at a constant is an identification. -/
theorem evalTransport_app_const {z z' : K _⦋0⦌} (e : Edge z z')
    (y : (underlying C.proj : SSet.{u}) _⦋0⦌) {X : DiagramColours C K}
    (hX : X = diagramColour (SSet.const y)) : ∃ h, (evalTransport C e).app X = eqToHom h := by
  obtain ⟨h, h', he⟩ := evalTransport_app_of_eq e (SSet.const y) hX
  let U : SSet.{u} := (underlying C.proj : SSet.{u})
  have hedge : (Edge.id y).edge = (e.map (SSet.const y : K ⟶ U)).edge :=
    congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => U.map φ.op y) (Subsingleton.elim _ _)
  have hy : ∀ w : K _⦋0⦌, Truncated.HomotopyCategory.mk (V := (truncation 2).obj U) y =
      Truncated.HomotopyCategory.mk ((SSet.const y : K ⟶ U).app _ w) := fun w =>
    congrArg _ (const_app_vertex y w).symm
  have key : Truncated.HomotopyCategory.homMk (e.map (SSet.const y : K ⟶ U)).toTruncated =
      eqToHom ((hy z).symm.trans (hy z')) := by
    rw [← TwoCells.eqToHom_homMk_eqToHom (E := U) (Edge.id y).toTruncated
      (e.map (SSet.const y : K ⟶ U)).toTruncated hedge (hy z).symm (hy z'),
      show Truncated.HomotopyCategory.homMk (Edge.id y).toTruncated = 𝟙 _ from
        Truncated.HomotopyCategory.homMk_id _, Category.id_comp, eqToHom_trans]
  exact ⟨_, he.trans ((congrArg (fun f => eqToHom h ≫ (underlyingToColours C).map f ≫ eqToHom h')
    key).trans ((congrArg (eqToHom h ≫ ·) ((congrArg (· ≫ eqToHom h') (eqToHom_map _ _)).trans
      (eqToHom_trans _ _))).trans (eqToHom_trans _ _)))⟩

/-- The colour functor carries the class of an edge to that of its image. -/
theorem colourFunctor_map_homMk {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f)
    {x y : (underlying C.proj : SSet.{u}) _⦋0⦌} (e : Edge x y) :
    ∃ h h', (colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
        (ofSymMon hf)).map ((underlyingToColours C).map
          (Truncated.HomotopyCategory.homMk e.toTruncated)) =
      eqToHom h ≫ (underlyingToColours D).map
        (Truncated.HomotopyCategory.homMk (e.map (underlyingFunctor hf).hom).toTruncated) ≫
          eqToHom h' := by
  refine ⟨rfl, rfl, ?_⟩
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h := (underlyingToColoursIso hf).hom.naturality
    (Truncated.HomotopyCategory.homMk e.toTruncated)
  exact (Category.comp_id _).symm.trans (h.trans ((Category.id_comp _).trans
    (congrArg (underlyingToColours D).map
      (Truncated.mapHomotopyCategory_homMk _ e.toTruncated))))

/-- Every morphism of colours of objects is the class of an edge. -/
theorem exists_edge_colourAt {x y : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (g : colourAt C x ⟶ colourAt C y) :
    ∃ e : Edge x y, (underlyingToColours C).map
      (Truncated.HomotopyCategory.homMk e.toTruncated) = g := by
  have : Quasicategory (underlying C.proj : SSet.{u}) := (underlyingQCat C).property
  obtain ⟨k, hk⟩ := (underlyingToColours C).map_surjective g
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := (underlying C.proj : SSet.{u})) k
  exact ⟨e, by rw [he, hk]⟩

end Operators

end InfinityCat
