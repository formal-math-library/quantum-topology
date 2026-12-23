import Canon.HigherFusion.Condensation.FreeCells
import Canon.Lemmas.HigherFusion.Condensation.FreeReplacement.Existence
import Canon.Lemmas.HigherFusion.Condensation.ShapeNerve

/-!
# The free 1-condensation maps to the walking retract

The nerve of the walking retract is a complete Segal space, so every free model of the presentation
of the walking 1-condensation has a map to it under the presentation.  Such a model exists.

## Main results

* `HigherFusion.exists_lift_toWalkingRetract`: a free model maps to the walking retract.
* `HigherFusion.exists_isFreeOn_lift_toWalkingRetract`: some free model exists, with such a map.
* `HigherFusion.π₀_mk_objMap_X_ne_Y`: in a free model `X` and `Y` are in different components.
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion

/-- Every free model of the presentation of the walking 1-condensation has a map to the nerve of
the walking retract that restricts to the map of the presentation. -/
theorem exists_lift_toWalkingRetract {R : NUpleSimplicialSpace.{u} 1}
    {i : condensationPresentation.{u} 1 ⟶ R} (hi : IsFreeOn i) :
    ∃ G : R ⟶ discreteSpace.obj (nerve WalkingRetract.{u}), i ≫ G = toWalkingRetract.{u} := by
  obtain ⟨g, hg⟩ := (hi.2 _ WalkingRetract.isCompleteNFoldSegal_nerve).bijective_mapπ₀.2
    (SSet.π₀.mk (coherentNat.ofNatTrans toWalkingRetract.{u}))
  obtain ⟨g, rfl⟩ := SSet.π₀.mk_surjective g
  obtain ⟨G, rfl⟩ := exists_natTrans_eq_of_discrete
    (V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve WalkingRetract.{u}) g
  erw [SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans] at hg
  exact ⟨G, natTrans_eq_of_π₀_mk_eq
    (V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve WalkingRetract.{u}) hg⟩

/-- The presentation of the walking 1-condensation has a free model with a map to the walking
retract. -/
theorem exists_isFreeOn_lift_toWalkingRetract :
    ∃ (R : NUpleSimplicialSpace.{u} 1) (i : condensationPresentation.{u} 1 ⟶ R)
      (G : R ⟶ discreteSpace.obj (nerve WalkingRetract.{u})),
      IsFreeOn i ∧ i ≫ G = toWalkingRetract.{u} :=
  have hi := isFreeOn_freeReplacementUnit (condensationPresentation.{u} 1)
  ⟨_, _, (exists_lift_toWalkingRetract hi).choose, hi,
    (exists_lift_toWalkingRetract hi).choose_spec⟩

/-- In a free model of the walking 1-condensation the objects `X` and `Y` lie in different path
components. -/
theorem π₀_mk_objMap_X_ne_Y {R : NUpleSimplicialSpace.{u} 1}
    {i : condensationPresentation.{u} 1 ⟶ R} (hi : IsFreeOn i) :
    SSet.π₀.mk (objMap i (condensationPresentationX 1)) ≠
      SSet.π₀.mk (objMap i (condensationPresentationY 1)) := by
  intro h
  obtain ⟨G, hG⟩ := exists_lift_toWalkingRetract hi
  have h' := congrArg (discreteHomEquiv (G.app (op (zeroIndex 1)))) h
  erw [discreteHomEquiv_mk, discreteHomEquiv_mk] at h'
  have hX : objMap G (objMap i (condensationPresentationX 1)) = nerveEquiv.symm WalkingRetract.big :=
    (congrArg (fun f => objMap f (condensationPresentationX 1)) hG).trans objMap_toWalkingRetract_X
  have hY : objMap G (objMap i (condensationPresentationY 1)) = nerveEquiv.symm WalkingRetract.small :=
    (congrArg (fun f => objMap f (condensationPresentationY 1)) hG).trans objMap_toWalkingRetract_Y
  have h'' := congrArg (fun s : ComposableArrows WalkingRetract.{u} 0 => s.obj 0)
    (hX.symm.trans (Eq.trans h' hY))
  exact WalkingRetract.noConfusion h''

end HigherFusion
