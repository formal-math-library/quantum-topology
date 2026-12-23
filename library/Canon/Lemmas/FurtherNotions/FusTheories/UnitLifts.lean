/-
1-morphisms from the unit to itself over one 1-morphism have the same 2-morphisms from the identity.
-/
import Canon.HigherFusion.GappedBoundary.LoopValues
import Canon.Lemmas.FurtherNotions.FusTheories.UnitAutomorphism

/-!
# 1-morphisms from the unit to itself

A path between two 1-morphisms in the space of all 1-morphisms moves their ends. Between
endomorphisms of a unit this costs nothing, since a unit has no automorphisms: if 1-morphisms of
the fully dualizable part from units to themselves are equivalent among all 1-morphisms, then their
categories of 2-morphisms from the identity are equivalent, linearly for the scalars of `Fus`. So
the linear category that underlies a 1-morphism does not depend on the unit, nor on the 1-morphism
of the part over it.

* `FurtherNotions.FusTheories.isEquivalentObj_of_π₀_mk_arrow_eq`
* `FurtherNotions.FusTheories.exists_unitArrow_comparison`
* `FurtherNotions.FusTheories.exists_comparison_of_isArrowLift`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
  HigherFusion FurtherTheory.FusionLoops FurtherTheory.FusionLoops.HigherCat
  FurtherTheory.FusionLoops.HigherFusion

open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace FurtherNotions.FusTheories

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
  {u u' : (E.part.obj (1 : ℕ)).Obj}

/-- Endomorphisms of a unit in one component of all 1-morphisms are equivalent. -/
theorem isEquivalentObj_of_π₀_mk_arrow_eq (hu : IsUnitObj E.part u)
    {w w' : ((E.part.obj (1 : ℕ)).homSpace u u).Obj}
    (h : SSet.π₀.mk (objMap (homSpaceArrow _ u u) w) =
      SSet.π₀.mk (objMap (homSpaceArrow _ u u) w')) :
    IsEquivalentObj ((E.part.obj (1 : ℕ)).homSpace u u) w w' := by
  obtain ⟨i⟩ := nonempty_arrowIso_of_π₀_mk_eq w w' h
  have h₀ : i.hom.left = 𝟙 _ := eq_id_of_isUnitObj E hu i.hom.left
  have h₁ : i.hom.right = 𝟙 _ := eq_id_of_isUnitObj E hu i.hom.right
  refine (FusionFieldTheory.homMk_eq_iff (E.part_complete.2 (1 : ℕ))).1 ?_
  have hw := i.hom.w
  rw [h₀, h₁] at hw
  exact ((Category.comp_id _).symm.trans hw.symm).trans (Category.id_comp _)

/-- **Endomorphisms of units.** For 1-morphisms from units to themselves that are equivalent among
all 1-morphisms the 2-morphisms from the identity form equivalent categories, multiples going to
multiples. -/
theorem exists_unitArrow_comparison (hu : IsUnitObj E.part u) (hu' : IsUnitObj E.part u')
    {w : ((E.part.obj (1 : ℕ)).homSpace u u).Obj} {w' : ((E.part.obj (1 : ℕ)).homSpace u' u').Obj}
    (h : IsEquivalentObj ((E.part.obj (1 : ℕ)).curry _⦋1⦌) (objMap (homSpaceArrow _ u u) w)
      (objMap (homSpaceArrow _ u' u') w')) :
    ∃ T : hoCat (((E.part.obj (1 : ℕ)).homSpace u u).homSpace ((E.part.obj (1 : ℕ)).idHom u) w) ⥤
        hoCat (((E.part.obj (1 : ℕ)).homSpace u' u').homSpace ((E.part.obj (1 : ℕ)).idHom u') w'),
      T.IsEquivalence ∧ ∀ (z : ℂ) {g g'} (η θ : g ⟶ g'), E.IsScalarMultiple z η θ →
        E.IsScalarMultiple z (T.map η) (T.map θ) := by
  have hP := E.part_complete
  have hπ := (isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_firstArrows (hP.2 (1 : ℕ))) _ _).1 h
  obtain ⟨-, e, he⟩ := hu
  obtain ⟨-, e', he'⟩ := id hu'
  have huu : IsEquivalentObj (E.part.obj (1 : ℕ)) u u' :=
    isEquivalentObj_trans_of_isCompleteNFoldSegal (hP.2 (1 : ℕ)) (isEquivalentObj_symm he)
      (isEquivalentObj_trans_of_isCompleteNFoldSegal (hP.2 (1 : ℕ))
        (isEquivalentObj_unit_image hP e e') he')
  obtain ⟨w₁, T₁, hw₁, hT₁, hm₁⟩ := exists_multiples_equivalence_of_isEquivalentObj hP huu w
  obtain ⟨T₂, hT₂, hm₂⟩ := exists_multiples_equivalence_target hP
    (f := (E.part.obj (1 : ℕ)).idHom u')
    (isEquivalentObj_of_π₀_mk_arrow_eq E hu' (hw₁.trans hπ))
  refine ⟨T₁ ⋙ T₂, inferInstance, ?_⟩
  rintro z g g' η θ ⟨a, φ, hφ, H⟩
  have h₁ := hm₁ φ _ _ H
  have h₂ := hm₂ φ _ _ h₁
  simp only [Functor.comp_map]
  exact ⟨a, φ, hφ, h₂⟩

/-- **Lifts of a 1-morphism.** In a 3-category with duals, 1-morphisms of the part from units to
themselves over one 1-morphism have equivalent categories of 2-morphisms from the identity,
multiples going to multiples. -/
theorem exists_comparison_of_isArrowLift (hC : IsFullyDualizableCategory C)
    (hu : IsUnitObj E.part u) (hu' : IsUnitObj E.part u')
    {w : ((E.part.obj (1 : ℕ)).homSpace u u).Obj} {w' : ((E.part.obj (1 : ℕ)).homSpace u' u').Obj}
    {p : ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj} (hw : E.IsArrowLift w p) (hw' : E.IsArrowLift w' p) :
    ∃ T : hoCat (((E.part.obj (1 : ℕ)).homSpace u u).homSpace ((E.part.obj (1 : ℕ)).idHom u) w) ⥤
        hoCat (((E.part.obj (1 : ℕ)).homSpace u' u').homSpace ((E.part.obj (1 : ℕ)).idHom u') w'),
      T.IsEquivalence ∧ ∀ (z : ℂ) {g g'} (η θ : g ⟶ g'), E.IsScalarMultiple z η θ →
        E.IsScalarMultiple z (T.map η) (T.map θ) := by
  have : Mono E.partι := by
    simpa [NatTrans.mono_iff_mono_app, mono_iff_injective] using fun m K => (E.isPart.2.1.1 m K).1
  obtain ⟨κ, hκ⟩ := E.isPart.2.2 C (𝟙 C)
    ⟨fun _ _ => ⟨fun _ => Function.injective_id, fun s _ _ => ⟨s, rfl⟩⟩, hC⟩
  have hι : E.partι ≫ κ = 𝟙 _ := by
    rw [← cancel_mono E.partι, Category.assoc, hκ, Category.comp_id, Category.id_comp]
  refine exists_unitArrow_comparison E hu hu' ?_
  have h := isEquivalentObj_objMap ((curryMap (κ.app (1 : ℕ))).app (op ⦋1⦌))
    (isEquivalentObj_trans_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_firstArrows (E.isPart.1.2 (1 : ℕ))) hw (isEquivalentObj_symm hw'))
  have e : ∀ q, objMap ((curryMap (κ.app (1 : ℕ))).app (op ⦋1⦌))
      (objMap ((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌)) q) = q := fun q =>
    congrArg (fun f : E.part ⟶ E.part => ((f.app (1 : ℕ)).app _).app (op ⦋0⦌) q) hι
  rwa [e, e] at h

end FurtherNotions.FusTheories
