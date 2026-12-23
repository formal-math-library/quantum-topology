import Canon.Lemmas.InfinityCat.LocalObjects.UliftOrth
import Canon.Lemmas.InfinityCat.Transport.UliftStable

/-!
# The diagram on a cone that a limit cone gives

A cocone in the opposite of a simplicial set is a diagram on the opposite of the cone.  If the base
of the cone of its image in a larger universe is orthogonal to a map, so is the base of this
diagram.

## Main definitions and results

* `InfinityCat.limitDiagram`
* `InfinityCat.isOrth_op_limitDiagram`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {A K Q : SSet.{u}}

/-- The diagram on the opposite of the cone that a cocone in the opposite gives. -/
def limitDiagram (c : K ⊗ Δ[1] ⟶ A.op) (x : A.op _⦋0⦌) (hx : ι₁ ≫ c = SSet.const x) :
    (cone K).op ⟶ A :=
  opFunctor.map (coneDesc c x hx) ≫ opFunctorCompOpFunctorIso.hom.app A

/-- The base of the cone of a lifted cocone is orthogonal if that of its image is. -/
theorem isOrth_uliftMap_coneBase {E R : SSet.{max u v}} {π : R ⟶ E} {c : K ⊗ Δ[1] ⟶ A}
    {x : A _⦋0⦌} (hx : ι₁ ≫ c = SSet.const x) (F : SSet.uliftFunctor.{v}.obj A ⟶ E)
    (hx' : ι₁ ≫ uliftCylinder.{v} c ≫ F = SSet.const (F.app _ (ULift.up x)))
    (H : IsOrth π (coneDesc (uliftCylinder.{v} c ≫ F) _ hx')
      (coneBase (SSet.uliftFunctor.{v}.obj K))) :
    IsOrth π (SSet.uliftFunctor.{v}.map (coneDesc c x hx) ≫ F)
      (SSet.uliftFunctor.{v}.map (coneBase K)) := by
  have : Limits.PreservesColimitsOfShape WalkingSpan SSet.uliftFunctor.{v, u} :=
    inferInstanceAs (Limits.PreservesColimitsOfShape WalkingSpan
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj CategoryTheory.uliftFunctor.{v, u}))
  have sq := (IsPushout.of_hasPushout (ι₁ : K ⟶ K ⊗ Δ[1])
    (stdSimplex.isTerminalObj₀.from K)).map SSet.uliftFunctor.{v}
  obtain ⟨r, hr₁, hr₂⟩ : ∃ r : cone (SSet.uliftFunctor.{v}.obj K) ⟶
      SSet.uliftFunctor.{v}.obj (cone K),
      pushout.inl _ _ ≫ r = (uliftCylinderIso K).inv ≫
          SSet.uliftFunctor.{v}.map (pushout.inl _ _) ∧
        pushout.inr _ _ ≫ r = (Ulift.simplexIso ⦋0⦌).inv ≫
          SSet.uliftFunctor.{v}.map (pushout.inr _ _) :=
    ⟨pushout.desc _ _ ((congrArg SSet.uliftFunctor.{v}.map pushout.condition).trans rfl),
      pushout.inl_desc _ _ _, pushout.inr_desc _ _ _⟩
  obtain ⟨s, hs₁, hs₂⟩ : ∃ s : SSet.uliftFunctor.{v}.obj (cone K) ⟶
      cone (SSet.uliftFunctor.{v}.obj K),
      SSet.uliftFunctor.{v}.map (pushout.inl _ _) ≫ s =
          (uliftCylinderIso K).hom ≫ pushout.inl _ _ ∧
        SSet.uliftFunctor.{v}.map (pushout.inr _ _) ≫ s =
          (Ulift.simplexIso ⦋0⦌).hom ≫ pushout.inr _ _ :=
    ⟨sq.desc _ _ ((pushout.condition (f := (ι₁ : SSet.uliftFunctor.{v}.obj K ⟶ _))
      (g := stdSimplex.isTerminalObj₀.from _)).trans rfl), sq.inl_desc _ _ _, sq.inr_desc _ _ _⟩
  have hsr : s ≫ r = 𝟙 _ := sq.hom_ext
    ((congrArg (· ≫ r) hs₁).trans (((uliftCylinderIso K).hom ≫= hr₁).trans
      (Iso.hom_inv_id_assoc _ _)))
    ((congrArg (· ≫ r) hs₂).trans (((Ulift.simplexIso ⦋0⦌).hom ≫= hr₂).trans
      (Iso.hom_inv_id_assoc _ _)))
  refine IsOrth.of_retract (Category.id_comp (𝟙 _)) hsr
    (i' := coneBase (SSet.uliftFunctor.{v}.obj K)) ?_ ?_ ?_
  · rw [coneBase, coneBase, Functor.map_comp, Category.assoc, hs₁, Category.id_comp]
    rfl
  · rw [coneBase, coneBase, Functor.map_comp, Category.assoc, hr₁, Category.id_comp]
    rfl
  · have e : r ≫ SSet.uliftFunctor.{v}.map (coneDesc c x hx) ≫ F =
        coneDesc (uliftCylinder.{v} c ≫ F) _ hx' := by
      refine pushout.hom_ext ?_ ?_
      · rw [reassoc_of% hr₁, ← Functor.map_comp_assoc, coneDesc, pushout.inl_desc]
        exact (pushout.inl_desc _ _ _).symm
      · rw [reassoc_of% hr₂, ← Functor.map_comp_assoc, coneDesc, pushout.inr_desc,
          coneDesc, pushout.inr_desc]
        exact SSet.const_comp (ULift.up x) F
    rwa [e]

/-- The base of the diagram of a limit cone is orthogonal in the opposite if the base of the cone of
the lifted cocone is. -/
theorem isOrth_op_limitDiagram {E R : SSet.{max u v}} {π : R ⟶ E.op} {c : K ⊗ Δ[1] ⟶ A.op}
    {x : A.op _⦋0⦌} (hx : ι₁ ≫ c = SSet.const x) (χ : SSet.uliftFunctor.{v}.obj A ⟶ E)
    (H : IsOrth π (SSet.uliftFunctor.{v}.map (coneDesc c x hx) ≫ (uliftOpIso.{v} A).inv ≫
      opFunctor.map χ) (SSet.uliftFunctor.{v}.map (coneBase K))) :
    IsOrth π (opFunctor.map (SSet.uliftFunctor.{v}.map (limitDiagram c x hx) ≫ χ))
      (opFunctor.map (SSet.uliftFunctor.{v}.map (opFunctor.map (coneBase K)))) := by
  let e (Z : SSet.{u}) : (SSet.uliftFunctor.{v}.obj Z.op).op ≅ SSet.uliftFunctor.{v}.obj Z :=
    uliftOpIso.{v} Z.op ≪≫ SSet.uliftFunctor.{v}.mapIso (opFunctorCompOpFunctorIso.app Z)
  exact IsOrth.of_retract (e K).hom_inv_id (e (cone K)).hom_inv_id
    (i' := SSet.uliftFunctor.{v}.map (coneBase K)) rfl rfl H

end InfinityCat

end
