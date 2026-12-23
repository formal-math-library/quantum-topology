/-
Continuous maps from framed manifolds and maps of singular complexes.
-/
import Canon.Lemmas.FactorizationHomology.Properties.PieceUnion
import Canon.Lemmas.FurtherNotions.OverLink.Proofs.SingularMaps

/-!
# The space of continuous maps from a framed manifold

The points of a union of cubes or of a framed manifold are a retract of those of a framed manifold.
So the space of continuous maps from them to a space is the mapping space of the singular complexes.

## Main results

* `FurtherNotions.OverLink.isWeakEquivalence_familyMap_piece`
-/

open CategoryTheory FactorizationHomology

noncomputable section

namespace FurtherNotions.OverLink

/-- The points of a piece have a map to the realisation of their singular complex whose composite
with the counit is homotopic to the identity. -/
theorem exists_section_counit_of_piece {n : ℕ} (P : Piece n) : ∃ q : C(P.pts, Hull P.pts),
    ((sSetTopAdj.counit.app (TopCat.of P.pts)).hom.comp q).Homotopic (ContinuousMap.id P.pts) := by
  obtain ⟨M, e, he⟩ := exists_isUnion_inr P
  obtain ⟨q, hq⟩ := exists_section_counit_of_framedManifold M
  have h : ((he.glue (fun _ => Emb1.id P) fun _ _ h => (h rfl).elim).comp e).map = .id _ :=
    congrArg Emb1.map (he.glue_comp _ _ ())
  obtain ⟨q', hq'⟩ := exists_section_of_retract (X := TopCat.of P.pts) (TopCat.ofHom e.map)
    (TopCat.ofHom (he.glue (fun _ => Emb1.id P) fun _ _ h => (h rfl).elim).map)
    (ConcreteCategory.hom_ext _ _ (DFunLike.congr_fun h)) hq
  exact ⟨q'.hom, hq'⟩

/-- **Continuous maps from a framed manifold.**  The singular complex of the space of continuous
maps from a framed manifold to a space is the mapping space of the singular complexes, up to weak
homotopy equivalence. -/
theorem isWeakEquivalence_familyMap_piece {n : ℕ} (P : Piece n) (T : Type) [TopologicalSpace T] :
    HigherCat.IsWeakEquivalence (familyMap (evaluationMap P.pts T)) :=
  isWeakEquivalence_familyMap_evaluationMap (exists_section_counit_of_piece P).choose_spec

end FurtherNotions.OverLink
