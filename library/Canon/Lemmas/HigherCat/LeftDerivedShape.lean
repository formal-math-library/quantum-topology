import Canon.HigherCat.DerivedShape

/-!
# The left derived shape in point-set form

The Borel homotopy colimit over cartesian spaces computes the left derived shape functor: its
image in the homotopy category of simplicial sets with an action is the left derived shape of
the image of the presheaf.

## Main results

* `CartesianSpace.nonempty_Q_comp_leftDerivedShape_iso`.
-/

open CategoryTheory MonoidalCategory Opposite Limits HigherCat

noncomputable section

namespace CartesianSpace

/-- The left derived shape functor is induced by the Borel homotopy colimit. -/
theorem nonempty_Q_comp_leftDerivedShape_iso (d : ℕ) :
    let G := ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin d) ℝ)
    let V : MorphismProperty (Mod SSet.{0} G) :=
      MorphismProperty.inverseImage (fun _ _ f => IsWeakEquivalence f) (Mod.forget G)
    Nonempty ((cechWeakEquivalences G).Q ⋙ leftDerivedShape d ≅
      borelHomotopyColimit CartesianSpaceᵒᵖ G ⋙ V.Q) := by
  intro G V
  have := borelHomotopyColimit.isRightAdjoint_const (J := CartesianSpaceᵒᵖ) G
  have := hasLeftDerivedFunctor_shape G
  let F : (CartesianSpaceᵒᵖ ⥤ Mod SSet.{0} G) ⥤ V.Localization :=
    (Functor.const CartesianSpaceᵒᵖ : Mod SSet.{0} G ⥤ _).leftAdjoint ⋙
      V.Q
  have key : ∃ (LB : (cechWeakEquivalences G).Localization ⥤
      V.Localization)
      (e : (cechWeakEquivalences G).Q ⋙ LB ≅
        borelHomotopyColimit CartesianSpaceᵒᵖ G ⋙ V.Q)
      (τ : borelHomotopyColimit CartesianSpaceᵒᵖ G ⟶
        (Functor.const CartesianSpaceᵒᵖ : Mod SSet.{0} G ⥤ _).leftAdjoint),
      LB.IsLeftDerivedFunctor (e.hom ≫ Functor.whiskerRight τ V.Q)
        (cechWeakEquivalences G) :=
    borelHomotopyColimit.exists_isLeftDerivedFunctor G
      (fun _ _ φ => cechWeakEquivalences_of_objectwise φ)
      (fun _ _ _ hφ => isWeakEquivalence_borelHomotopyColimit_map_of_cech hφ)
      (Adjunction.ofIsRightAdjoint (Functor.const CartesianSpaceᵒᵖ : Mod SSet.{0} G ⥤ _))
  obtain ⟨LB, e, τ, h⟩ := key
  let u : F.totalLeftDerived (cechWeakEquivalences G).Q (cechWeakEquivalences G) ≅ LB :=
    Functor.leftDerivedUnique _ _
      (F.totalLeftDerivedCounit (cechWeakEquivalences G).Q (cechWeakEquivalences G))
      (e.hom ≫ Functor.whiskerRight τ V.Q)
      (cechWeakEquivalences G)
  exact ⟨Functor.isoWhiskerLeft (cechWeakEquivalences G).Q u ≪≫ e⟩

end CartesianSpace
