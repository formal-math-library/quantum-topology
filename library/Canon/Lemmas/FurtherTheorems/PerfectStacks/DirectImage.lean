import Canon.Lemmas.CategoryTheory.RepresentableSquare
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PullbackColimits
import Canon.Lemmas.InfinityCat.RightAdjointValueRetract
import Canon.Lemmas.FurtherTheorems.PerfectStacks.RestrictionAdjoint

/-!
# Direct images along affine maps

Let sheaves on two stacks be modules over simplicial algebras, by evaluation at two simplicial
points, and let an edge from the second point to the image of the first lie over a map of these
algebras.  Then the direct image of a sheaf is its module with restricted scalars.

## Main results

* `FurtherTheorems.PerfectStacks.exists_restriction_directImage`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SimplicialModuleTuple
  DerivedGeometry.FurtherTheory

noncomputable section

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k] {X Y : Prestack k} {A B : SimplicialObject (CommAlgCat.{u} k)}

/-- Values of a pulled back sheaf are values at the image point. -/
theorem fibreMap_qcPullback_comp_evalFibre (d : X ⟶ Y)
    {x : (simplicialPointsOf X : SSet.{u + 1}) _⦋0⦌}
    (hx : (simplicialPointsOf.algebra X).app _ x = nerveEquiv.symm B)
    (hd : (simplicialPointsOf.algebra Y).app _ ((simplicialPointsMap d).app _ x) =
      nerveEquiv.symm B) :
    fibreMap (qcPullback d) (qcPullback_proj d) (NFin.pt.{u + 1} 1) ≫ evalFibre x hx =
      evalFibre ((simplicialPointsMap d).app _ x) hd := by
  refine (cancel_mono (fibre _ _).ι).1 ?_
  rw [Category.assoc, evalFibre, evalFibre, Subcomplex.lift_ι, Subcomplex.lift_ι]
  exact (Subcomplex.lift_ι_assoc _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (qcPullback_comp_eval d x)))

/-- **Direct images along affine maps restrict scalars.** -/
theorem exists_restriction_directImage (d : X ⟶ Y)
    {x : (simplicialPointsOf X : SSet.{u + 1}) _⦋0⦌}
    (hx : (simplicialPointsOf.algebra X).app _ x = nerveEquiv.symm B)
    (hx' : IsEquivalence (evalFibre x hx)) {y : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌}
    (hy : (simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm A)
    (hy' : IsEquivalence (evalFibre y hy)) (ε : SSet.Edge y ((simplicialPointsMap d).app _ x))
    {φ : A ⟶ B} (hε : (simplicialPointsOf.algebra Y).app _ ε.edge = (nerve.edgeMk φ).edge) :
    ∃ R : (fibre (simplicialModuleFamilyProj k) (fibreVertex B) : SSet.{u + 1}) ⟶
        fibre (simplicialModuleFamilyProj k) (fibreVertex A),
      AreNaturallyEquivalent (fibreUnit B ≫ R) (nerveMap (restrictTuple φ) ≫ fibreUnit A) ∧
        ∀ {M N}, IsRightAdjointValueAt
            (fibreMap (qcPullback d) (qcPullback_proj d) (NFin.pt.{u + 1} 1)) M N →
          Nonempty (hoObj ((evalFibre y hy).app _ N) ≅
            hoObj (R.app _ ((evalFibre x hx).app _ M))) := by
  obtain ⟨F, R, hF, hR, ⟨adj⟩⟩ := exists_adjunction_fibreEdge φ
  have hd : (simplicialPointsOf.algebra Y).app _ ((simplicialPointsMap d).app _ x) =
      nerveEquiv.symm B := by
    rw [← NatTrans.comp_app_apply, simplicialPointsMap_algebra, hx]
  obtain ⟨_, -, -⟩ := id hx'
  obtain ⟨_, _, -⟩ := id hy'
  have := quasicategory_fibreVertex B
  have τ := (areNaturallyEquivalent_evalFibre ε hy hd hε hF).nonempty_iso_hoFunctor
  rw [← fibreMap_qcPullback_comp_evalFibre d hx hd, hoFunctor.map_comp, hoFunctor.map_comp] at τ
  obtain ⟨τ⟩ := τ
  have hE := isEquivalence_hoFunctor_map hx'
  have hE' := isEquivalence_hoFunctor_map hy'
  refine ⟨R, hR, fun {M N} h => ?_⟩
  obtain ⟨e⟩ := h.nonempty_representableBy
  obtain ⟨e'⟩ := e.nonempty_of_square τ
  exact ⟨e'.uniqueUpToIso (adj.representableBy _)⟩

end FurtherTheorems.PerfectStacks

end
