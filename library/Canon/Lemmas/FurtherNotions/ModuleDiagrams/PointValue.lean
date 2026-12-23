import Canon.Lemmas.InfinityCat.MappingSimplexDescent
import Canon.Lemmas.FurtherNotions.ModuleDiagrams.Restriction

/-!
# Restriction to one point is the fibre at the point

Let a diagram of points have an initial vertex whose image is equivalent to a dg point `y`; this
holds for the diagram of one point.  Then its limit of module categories is the infinity-category of
modules over the algebra of `y`, and restriction to the diagram is evaluation at `y`.

## Main results

* `FurtherNotions.exists_isEquivalence_diagramModules_point`
* `FurtherNotions.exists_isEquivalence_diagramModules_const`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat DerivedGeometry

namespace FurtherNotions

variable {k : Type u} [CommRing k] [Algebra ℚ k] (Y : Prestack k) {K : SSet.{u + 1}}
  (a : K ⟶ Y.points)

/-- Evaluation after restriction to a diagram is evaluation at the presented point. -/
theorem diagramRestrictionTensor_eval
    (x : (diagramPoints (a ≫ Y.proj) : SSet.{u + 1}) _⦋0⦌) :
    Prestack.diagramRestrictionTensor Y a ≫ coCartesianSectionsEval (moduleFamilyProj k) _ x =
      coCartesianSectionsEval (moduleFamilyProj k) (Prestack.dgPoints.algebra Y ▷ NFin.{u + 1})
        ((Prestack.diagramPointsMap Y a).app _ x) := by
  refine Eq.trans ?_ (coCartesianSectionsRestrict_eval _ _ (Prestack.diagramPointsMap Y a) x)
  rfl

/-- **Restriction to a diagram with an initial vertex is evaluation at its point.** -/
theorem exists_isEquivalence_diagramModules_point [Quasicategory Y.points] {κ : K _⦋0⦌}
    (hκ : IsStronglyInitial κ) (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (e : Edge (a.app _ κ) y.1.1) (he : IsInvertibleEdge e) :
    ∃ E : Prestack.diagramModules Y a ⟶
        underlying (modProj ((Prestack.dgPoints.algebra Y).app _ y)),
      InfinityCat.IsEquivalence E ∧
        Prestack.diagramRestriction Y a ≫ E = Prestack.underlyingEvaluation Y y := by
  obtain ⟨x, hx, rfl⟩ := exists_presentedVertex Y a κ y e he
  obtain ⟨E, hE, h⟩ := exists_isEquivalence_diagramModules Y a hκ hx
  refine ⟨E, hE, ?_⟩
  rw [← cancel_mono (underlying (modProj _)).ι, ← cancel_mono (DerivedGeometry.Mod _).ι]
  refine (congrArg (Prestack.diagramRestriction Y a ≫ ·) h).trans ?_
  exact congrArg ((Prestack.QCoh Y).ι ≫ ·) (diagramRestrictionTensor_eval Y _ x)

/-- **Restriction to one point** is the fibre at the point. -/
theorem exists_isEquivalence_diagramModules_const
    (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ E : Prestack.diagramModules Y (SSet.const (X := (Δ[0] : SSet.{u + 1})) y.1.1) ⟶
        underlying (modProj ((Prestack.dgPoints.algebra Y).app _ y)),
      InfinityCat.IsEquivalence E ∧
        Prestack.diagramRestriction Y _ ≫ E = Prestack.underlyingEvaluation Y y := by
  have := quasicategory_points Y
  have h : (SSet.const (X := (Δ[0] : SSet.{u + 1})) y.1.1).app _
      (stdSimplex.obj₀Equiv.symm 0) = y.1.1 := const_app_zero _ _
  refine exists_isEquivalence_diagramModules_point Y _ (κ := stdSimplex.obj₀Equiv.symm 0)
    (fun n σ _ => ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩) y
    ((Edge.id y.1.1).ofEq h.symm rfl) ?_
  exact isInvertibleEdge_of_edge_eq (f := Edge.id y.1.1) rfl (isInvertibleEdge_id _)

end FurtherNotions
