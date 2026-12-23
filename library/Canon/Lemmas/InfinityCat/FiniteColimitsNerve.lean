import Canon.Lemmas.InfinityCat.FiniteColimit
import Canon.Lemmas.InfinityCat.NerveColimit
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Finite colimits in the nerve of a category

The nerve of a category has the colimits indexed by all finite simplicial sets exactly when the
category has finite colimits: a diagram indexed by a finite simplicial set has the colimit of
the finite diagram of its vertices and edges, and conversely the nerves of the empty category
and of the span are finite simplicial sets.

* `InfinityCat.forall_finite_hasColimitsOfShape_nerve_iff`: that equivalence.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {D : Type (max u v)} [Category.{v} D]

/-- In a category with finite colimits every diagram in the nerve indexed by a finite simplicial
set has a colimit cocone: the colimit of the diagram of its vertices and edges. -/
theorem hasColimitsOfShape_nerve_of_hasFiniteColimits [Limits.HasFiniteColimits D]
    (K : SSet.{max u v}) [K.Finite] : HasColimitsOfShape K (nerve D) := by
  classical
  have : Fintype (edgeShape K).L := Fintype.ofFinite (K _⦋1⦌)
  have : Fintype (edgeShape K).R := Fintype.ofFinite (K _⦋0⦌)
  refine hasColimitsOfShape_nerve_of_exists_legs fun p => ?_
  let c : Multicofork (edgeIndex p) := colimit.cocone (edgeIndex p).multispan
  have hc : IsColimit c := colimit.isColimit _
  have compat : ∀ (E : Multicofork (edgeIndex p)) {k k' : K _⦋0⦌} (e : Edge k k'),
      nerve.homEquiv (e.map p) ≫ E.π k' = E.π k := by
    rintro E _ _ ⟨e, rfl, rfl⟩
    exact (E.condition e).symm.trans (Category.id_comp _)
  refine ⟨c.pt, c.π, fun e => compat c e, fun b β hβ => ?_⟩
  let E : Multicofork (edgeIndex p) := Multicofork.ofπ (edgeIndex p) b β fun e =>
    (Category.id_comp _).trans (hβ (Edge.mk e rfl rfl)).symm
  exact ⟨hc.desc E, fun k => hc.fac E (.right k), fun f hf =>
    Multicofork.IsColimit.hom_ext hc fun k => (hf k).trans (hc.fac E (.right k)).symm⟩

/-- The nerve of a category has the colimits indexed by all finite simplicial sets exactly when
the category has finite colimits. -/
theorem forall_finite_hasColimitsOfShape_nerve_iff :
    (∀ (K : SSet.{max u v}) [K.Finite], HasColimitsOfShape K (nerve D)) ↔
      Limits.HasFiniteColimits D := by
  refine ⟨fun H => ?_, fun _ K _ => hasColimitsOfShape_nerve_of_hasFiniteColimits K⟩
  have h₀ : Limits.HasColimitsOfShape (shapeCopy.{v, max u v} (Discrete.{0} PEmpty)) D :=
    have := finite_nerve_shapeCopy_empty.{v, max u v}
    hasColimitsOfShape_nerve_nerve_iff.1 (H _)
  have h₁ : Limits.HasColimitsOfShape (shapeCopy.{v, max u v} WalkingSpan) D :=
    have := finite_nerve_shapeCopy_walkingSpan.{v, max u v}
    hasColimitsOfShape_nerve_nerve_iff.1 (H _)
  have : HasInitial D :=
    Limits.hasColimitsOfShape_of_equivalence (shapeCopyEquiv.{v, max u v} (Discrete.{0} PEmpty))
  have : HasPushouts D :=
    Limits.hasColimitsOfShape_of_equivalence (shapeCopyEquiv.{v, max u v} WalkingSpan)
  exact hasFiniteColimits_of_hasInitial_and_pushouts

end InfinityCat
