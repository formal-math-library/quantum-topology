import Canon.Lemmas.Pivotal.RigidDuals
import Canon.StandardForms.SkeinBaseChange.Recolour

/-!
# Recolouring along a composite functor

Recolouring a ribbon graph along `F` and then along `G` is recolouring it along `F ⋙ G`: the
comparisons with duals and tensor products of the composite are the composites of the comparisons.

## Main results

* `FurtherNotions.Recolour.dualComparison_comp`: the comparison of duals.
* `FurtherNotions.Recolour.mapColouring_comp`: colourings.
* `FurtherNotions.Recolour.exists_isRecolouring_of_comp`: graphs in a manifold.
-/

open CategoryTheory MonoidalCategory RibbonGraphB StandardForms.SkeinBaseChange
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped ContDiff

universe v u v' u' v'' u''

namespace FurtherNotions.Recolour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [RightRigidCategory D]
  {B : Type u''} [Category.{v''} B] [MonoidalCategory B] [RightRigidCategory B]
  (F : C ⥤ D) [F.Monoidal] (G : D ⥤ B) [G.Monoidal]

/-- The comparison of duals carries the evaluation of the dual of `F X` to the image of that of the
dual of `X`. -/
theorem dualComparison_whiskerRight_evaluation (X : C) :
    (dualComparison F X).hom ▷ F.obj X ≫ ε_ (F.obj X) (F.obj X)ᘁ =
      μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F :=
  Pivotal.RigidDuals.rightDualIso_hom_whiskerRight_evaluation
    (Functor.Monoidal.mapExactPairing F X Xᘁ) HasRightDual.exact

/-- The comparison of duals of a composite functor. -/
theorem dualComparison_comp (X : C) :
    dualComparison (F ⋙ G) X = G.mapIso (dualComparison F X) ≪≫ dualComparison G (F.obj X) := by
  refine Iso.ext (Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq
    (B := (F ⋙ G).obj X) ?_)
  rw [dualComparison_whiskerRight_evaluation, Iso.trans_hom, comp_whiskerRight, Category.assoc]
  erw [dualComparison_whiskerRight_evaluation G (F.obj X)]
  have h := congrArg G.map (dualComparison_whiskerRight_evaluation F X)
  simp only [Functor.map_comp] at h
  simp [reassoc_of% h]

/-- The comparison for one leg of a composite functor. -/
theorem legComparison_comp (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (below : Bool)
    (b : Fin Γ.ribbons × Bool) :
    legComparison (F ⋙ G) Γ col below b = G.mapIso (legComparison F Γ col below b) ≪≫
      legComparison G Γ (fun r => F.obj (col r)) below b := by
  unfold legComparison
  split_ifs with h
  · ext
    simp [eqToHom_map]
  · ext
    simp [eqToHom_map, dualComparison_comp]

/-- The comparison for the legs of a composite functor. -/
theorem legsComparison_comp (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (below : Bool) :
    ∀ l : List (Fin Γ.ribbons × Bool),
      legsComparison (F ⋙ G) Γ col below l = G.mapIso (legsComparison F Γ col below l) ≪≫
        legsComparison G Γ (fun r => F.obj (col r)) below l
  | [] => Iso.ext (comp_η F G)
  | [b] => legComparison_comp F G Γ col below b
  | b :: b' :: l => by
    refine Iso.ext ?_
    change δ (F ⋙ G) _ _ ≫ ((legComparison (F ⋙ G) Γ col below b).hom ⊗ₘ
        (legsComparison (F ⋙ G) Γ col below (b' :: l)).hom) =
      G.map (δ F _ _ ≫ ((legComparison F Γ col below b).hom ⊗ₘ
        (legsComparison F Γ col below (b' :: l)).hom)) ≫ δ G _ _ ≫
          ((legComparison G Γ _ below b).hom ⊗ₘ (legsComparison G Γ _ below (b' :: l)).hom)
    rw [legComparison_comp, legsComparison_comp Γ col below (b' :: l), Iso.trans_hom,
      Iso.trans_hom, ← tensorHom_comp_tensorHom, comp_δ, Category.assoc, Functor.mapIso_hom,
      Functor.mapIso_hom, δ_natural_assoc, Functor.map_comp, Category.assoc]

/-- Colourings moved along a composite functor. -/
theorem mapColouring_comp {Γ : RibbonGraphB} (col : Γ.Colouring C) :
    mapColouring (F ⋙ G) col = mapColouring G (mapColouring F col) := by
  have key : ∀ {X Y : C} {X' Y' : D} {X'' Y'' : B} (p : F.obj X ≅ X') (p' : G.obj X' ≅ X'')
      (r : F.obj Y ≅ Y') (r' : G.obj Y' ≅ Y'') (f : X ⟶ Y),
      (G.mapIso p ≪≫ p').inv ≫ (F ⋙ G).map f ≫ (G.mapIso r ≪≫ r').hom =
        p'.inv ≫ G.map (p.inv ≫ F.map f ≫ r.hom) ≫ r'.hom := by
    intros
    simp
  refine congrArg (Colouring.mk fun r => G.obj (F.obj (col.ribbon r))) (funext fun c => ?_)
  rw [legsComparison_comp, legsComparison_comp]
  exact key _ _ _ _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {o : Manifold.Orientation J M}

/-- Drawings recoloured along a composite functor. -/
theorem mapDrawing_comp (P : InManifold.Drawing C o) :
    mapDrawing (F ⋙ G) P = mapDrawing G (mapDrawing F P) := by
  simp only [mapDrawing, mapDiagram, mapColouring_comp, InManifold.Drawing.diagram]
  rfl

/-- A graph recoloured along `F ⋙ G` is the graph recoloured along `F` and then along `G`. -/
theorem exists_isRecolouring_of_comp {T : InManifold C o} {T'' : InManifold B o}
    (h : IsRecolouring (F ⋙ G) T T'') :
    ∃ T' : InManifold D o, IsRecolouring F T T' ∧ IsRecolouring G T' T'' := by
  obtain ⟨h, h'⟩ | ⟨P, rfl, rfl⟩ := h
  · exact ⟨⟨∅, ∅, ∅, Or.inl ⟨rfl, rfl, rfl⟩⟩, Or.inl ⟨h, rfl⟩, Or.inl ⟨rfl, h'⟩⟩
  · exact ⟨_, Or.inr ⟨P, rfl, rfl⟩, Or.inr ⟨_, rfl, by rw [mapDrawing_comp]⟩⟩

end FurtherNotions.Recolour
