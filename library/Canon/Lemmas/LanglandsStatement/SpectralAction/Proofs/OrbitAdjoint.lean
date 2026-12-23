import Canon.Lemmas.InfinityCat.EquivalentOverFibre
import Canon.Lemmas.InfinityCat.RelativeAdjoint.PullbackBase
import Canon.Lemmas.LanglandsTheory.Tori.ColourInverse
import Canon.Lemmas.LanglandsStatement.RightAdjointOnSections
import Canon.Lemmas.LanglandsStatement.RightAdjointOnUniversal
import Canon.Lemmas.LanglandsStatement.SpectralAction.Proofs.AloneLabels
import Canon.Lemmas.LanglandsStatement.SpectralAction.Proofs.Unique
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap

/-!
# Actions over the Ran space as left adjoints

Let `y` be an object of a family with Hecke functors whose values `V_J · y` have right adjoints over
all sets of labels.  Then the functor `V ↦ V ⋆ y` on representations over the Ran space is left
adjoint to the functor that gives objects the sheaves over the Ran space with their sections of
colours.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.2 and 1.4.

## Main results

* `LanglandsStatement.isRanAction_iff_isLeftAdjoint`
-/

universe u

open Opposite CategoryTheory AlgebraicGeometry Limits SSet Simplicial MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsSpectral FurtherNotions SatakeTheory

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k}
  {A C : SSet.{u + 1}} {q : A ⟶ nerve HeckeActionOperad.{u + 1}}

/-! ### Colours and modules with labels -/

variable (X BG) in
/-- Colours with these labels, as new colours. -/
private def toNewColours :
    pullback (representationFamily.proj X BG) (nerveMap LabelSet.toColour.{u}) ⟶
      newColours (representationFamily.proj X BG) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ nerveMap aloneLabels) (by
    rw [pullback.condition, Category.assoc]
    exact congrArg (pullback.snd _ _ ≫ nerveMap ·) aloneLabels_colours.symm)

private theorem toNewColours_fst : toNewColours X BG ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

private theorem isPullback_toNewColours : IsPullback (toNewColours X BG) (pullback.snd _ _)
    (pullback.snd _ _) (nerveMap aloneLabels.{u}) := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  have e : nerveMap aloneLabels.{u} ≫ nerveMap LabelledOperator.colours =
    nerveMap LabelSet.toColour := congrArg (nerveMap ·) aloneLabels_colours
  rw [e, toNewColours_fst]
  exact IsPullback.of_hasPullback _ _

variable (q) in
/-- Modules with these labels, as relabelled modules. -/
private def toRelabelled :
    pullback q (nerveMap LabelSet.toModule.{u}) ⟶ relabelled (plainProj q) :=
  pullback.lift (pullback.lift (pullback.fst _ _)
      (pullback.snd _ _ ≫ nerveMap aloneLabels ≫ nerveMap LabelledOperator.relabel) (by
        rw [pullback.condition, Category.assoc]
        exact congrArg (pullback.snd _ _ ≫ nerveMap ·) aloneLabels_relabel.symm))
    (pullback.snd _ _ ≫ nerveMap aloneLabels) (by rw [pullback.lift_snd, Category.assoc])

private theorem toRelabelled_fst :
    toRelabelled q ≫ pullback.fst _ _ ≫ pullback.fst _ _ = pullback.fst _ _ := by
  rw [toRelabelled, pullback.lift_fst_assoc, pullback.lift_fst]

private theorem isPullback_toRelabelled : IsPullback (toRelabelled q) (pullback.snd _ _)
    (pullback.snd _ _) (nerveMap aloneLabels.{u}) := by
  refine IsPullback.of_right (h₁₂ := pullback.fst _ _ ≫ pullback.fst _ _) (v₁₃ := q)
    (h₂₂ := nerveMap LabelledOperator.relabel ≫ nerveMap PlainOperator.toHecke) ?_
    (pullback.lift_snd _ _ _) ((IsPullback.of_hasPullback _ _).paste_horiz
      (IsPullback.of_hasPullback _ _))
  have e : nerveMap aloneLabels.{u} ≫ nerveMap LabelledOperator.relabel ≫
    nerveMap PlainOperator.toHecke = nerveMap LabelSet.toModule :=
      congrArg (nerveMap ·) aloneLabels_relabel
  rw [e, toRelabelled_fst]
  exact IsPullback.of_hasPullback _ _

variable [CharZero k] {colours : A ⟶ representationFamily X BG} {i : C ⟶ fibre q moduleVertex}
  {i' : C ⟶ fibre (plainProj q) (nerveEquiv.symm (PlainOperator.moduleObject 0))} {y : C _⦋0⦌}

/-! ### The values -/

variable (X BG) in
/-- Sheaves over the Ran space, with their labels. -/
private abbrev ranColours :
    nerve LabelSet.{u} ⊗ (Prestack.QCoh (ranSpread X BG) : SSet.{u + 1}) ⟶
      pullback (representationFamily.proj X BG) (nerveMap LabelSet.toColour.{u}) :=
  pullback.lift ((β_ _ _).hom ≫ ranReading X BG) (fst _ _) rfl

variable (hq : IsCoCartesianFibration q)
  (hi : i' ≫ (fibre _ _).ι ≫ pullback.fst _ _ = i ≫ (fibre _ _).ι)
  (Y : OrbitEmbedding (plainProj q) (representationFamily.proj X BG) (pullback.fst _ _ ≫ colours)
    (i'.app _ y))

include hq in
/-- The part of a family beside the module is coCartesian over the family. -/
private theorem isCoCartesianEdge_plainPart (e) (he : IsCoCartesianEdge (plainProj q) e) :
    IsCoCartesianEdge q ((pullback.fst q (nerveMap PlainOperator.toHecke)).app _ e) :=
  hq.isCoCartesianEdge_app_of_isPullback (IsPullback.of_hasPullback _ _) he

include hq hi in
/-- The values of colours with labels on `y`. -/
private theorem exists_isHeckeOrbit
    {F : pullback (representationFamily.proj X BG) (nerveMap LabelSet.toColour.{u}) ⟶
      pullback q (nerveMap LabelSet.toModule)}
    (hF : F ≫ toRelabelled q = toNewColours X BG ≫ Y.orbit)
    (hF' : F ≫ pullback.snd _ _ = pullback.snd _ _)
    (hFc : MapsCoCartesianEdges (pullback.snd _ _) (pullback.snd _ _) F) :
    ∃ h : (Prestack.QCoh (ranSpread X BG) : SSet.{u + 1}) ⟶ overRan q,
      IsHeckeOrbit q colours i y h ∧
        _ ◁ h ≫ MarkedPair.familyOver q _ = ranColours X BG ≫ F ≫ pullback.fst _ _ := by
  have hr := isCoCartesianFibration_representationFamily X BG
  have hv : ranColours X BG ≫ pullback.fst _ _ = (β_ _ _).hom ≫ ranReading X BG :=
    pullback.lift_fst _ _ _
  have hv' : ranColours X BG ≫ pullback.snd _ _ = fst _ _ := pullback.lift_snd _ _ _
  obtain ⟨h, hh⟩ := MarkedPair.exists_hom_sectionsAt (q := q)
    (g := fst (nerve LabelSet.{u}) (Δ[0] : SSet.{u + 1}) ≫ nerveMap LabelSet.toModule)
    (t := stdSimplex.obj₀Equiv.symm 0) (ranColours X BG ≫ F ≫ pullback.fst _ _)
    (by rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hF', reassoc_of% hv',
      MarkedPair.baseAt_fst])
    fun e z => by
      refine hq.isCoCartesianEdge_app_of_isPullback (IsPullback.of_hasPullback _ _)
        (hFc _ (.of_isPullback (IsPullback.of_hasPullback _ _) ?_))
      have h := MarkedPair.isCoCartesianEdge_sectionFamily (q := representationFamily.proj X BG)
        (g := fst (nerve LabelSet.{u}) (Δ[0] : SSet.{u + 1}) ≫ nerveMap LabelSet.toColour)
        (t := stdSimplex.obj₀Equiv.symm 0) e ((ranSections X BG).app _ z)
      have e₁ := congrArg (fun φ : nerve LabelSet.{u} ⊗ (Prestack.QCoh (ranSpread X BG) :
        SSet.{u + 1}) ⟶ representationFamily X BG => φ.app (op ⦋1⦌)
          (e, (Prestack.QCoh (ranSpread X BG) : SSet.{u + 1}).σ 0 z))
            (hv.trans (ranSections_family X BG).symm)
      refine (congrArg (IsCoCartesianEdge _) (e₁.trans ?_)).mpr h
      exact congrArg (fun s => (MarkedPair.familyOver (representationFamily.proj X BG)
        (nerveMap LabelSet.toColour)).app (op ⦋1⦌) (e, s))
          (σ_naturality_apply (ranSections X BG) 0 z)
  have sP := IsPullback.of_hasPullback q (nerveMap PlainOperator.toHecke.{u + 1})
  have := hq.1
  have := (hq.of_isPullback sP).1
  have hV : ((β_ _ _).hom ≫ ranReading X BG) ≫ representationFamily.proj X BG =
    fst _ _ ≫ nerveMap LabelSet.toColour := rfl
  refine ⟨h, ⟨((β_ _ _).hom ≫ ranReading X BG) ≫ Y.beside ≫ pullback.fst _ _,
    ((β_ _ _).hom ≫ ranReading X BG) ≫ Y.module ≫ (fibre _ _).ι ≫ pullback.fst _ _,
    ?_, ?_, ?_, ?_⟩, hh⟩
  · have := CatTransfer.areNaturallyEquivalentOver_comp_left ((β_ _ _).hom ≫ ranReading X BG)
      Y.beside_colours
    rwa [Category.comp_id, ← Category.assoc, ← Category.assoc,
      Category.assoc ((β_ _ _).hom ≫ _)] at this
  · have := (Y.isTransportOf_module.comp_left ((β_ _ _).hom ≫ ranReading X BG)).comp_right
      pullback.condition (isCoCartesianEdge_plainPart hq)
    exact (this.of_eq hV (Category.assoc _ _ _) (by simp only [Category.assoc])).forget_of_toColour
  · have := CatTransfer.areNaturallyEquivalentOver_comp_left ((β_ _ _).hom ≫ ranReading X BG)
      (LanglandsTheory.areNaturallyEquivalentOver_comp_base (r := q) (pullback.fst _ _) sP.w
        Y.module_equivalent.comp_fibre_ι)
    rw [Category.assoc, const_comp, const_comp, comp_const] at this
    refine (congrArg (fun z => AreNaturallyEquivalentOver q _ (SSet.const z)) ?_).mp this
    exact congrArg (fun φ : C ⟶ A => φ.app (op ⦋0⦌) y) hi
  · have := (Y.isTransportOf_orbit.comp_left (ranColours X BG ≫ toNewColours X BG)).comp_right
      sP.w (isCoCartesianEdge_plainPart hq)
    refine (this.of_eq ?_ ?_ ?_).act_of_aloneLabels
    · rw [Category.assoc, toNewColours, pullback.lift_snd, reassoc_of% hv']
    · rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% toNewColours_fst,
        reassoc_of% hv, Category.assoc]
    · rw [hh, ← toRelabelled_fst, reassoc_of% hF, Category.assoc, Category.assoc, Category.assoc]

omit [CharZero k] in
include hq hi in
/-- The pullbacks of objects to sets of labels. -/
private theorem exists_isPullbackToRan :
    ∃ (r : C ⟶ overRan q) (w : nerve LabelSet.{u} ⊗ C ⟶ pullback q (nerveMap LabelSet.toModule)),
      IsPullbackToRan q i r ∧ w ≫ pullback.snd _ _ = fst _ _ ∧
        w ≫ pullback.fst _ _ = _ ◁ r ≫ MarkedPair.familyOver q _ ∧ w ≫ toRelabelled q =
          nerveMap newLabels ▷ C ≫ withLabels (comp_fibre_ι i') ≫ Y.restrict := by
  have hw₀ : (nerveMap newLabels.{u} ▷ C ≫ withLabels (comp_fibre_ι i') ≫ Y.restrict) ≫
      pullback.snd _ _ = fst _ _ ≫ nerveMap aloneLabels := by
    rw [Category.assoc, Category.assoc, Y.restrict_comp, withLabels_snd, whiskerRight_fst_assoc]
    rfl
  obtain ⟨w, hw, hw'⟩ : ∃ w : nerve LabelSet.{u} ⊗ C ⟶ pullback q (nerveMap LabelSet.toModule),
      w ≫ toRelabelled q = nerveMap newLabels ▷ C ≫ withLabels (comp_fibre_ι i') ≫ Y.restrict ∧
        w ≫ pullback.snd _ _ = fst _ _ :=
    ⟨_, isPullback_toRelabelled.lift_fst _ _ hw₀, isPullback_toRelabelled.lift_snd _ _ _⟩
  obtain ⟨r, hr⟩ := MarkedPair.exists_hom_sectionsAt (q := q)
    (g := fst (nerve LabelSet.{u}) (Δ[0] : SSet.{u + 1}) ≫ nerveMap LabelSet.toModule)
    (t := stdSimplex.obj₀Equiv.symm 0) (w ≫ pullback.fst _ _)
    (by rw [Category.assoc, pullback.condition, reassoc_of% hw', MarkedPair.baseAt_fst])
    fun e z => by
      refine hq.isCoCartesianEdge_app_of_isPullback (IsPullback.of_hasPullback _ _)
        (.of_isPullback isPullback_toRelabelled ?_)
      refine (congrArg (IsCoCartesianEdge _) (congrArg (fun φ : nerve LabelSet.{u} ⊗ C ⟶
        relabelled (plainProj q) => φ.app (op ⦋1⦌) (e, C.σ 0 z)) hw)).mpr
          (Y.isCoCartesianEdge_restrict _ ?_)
      exact (congrArg (IsCoCartesianEdge (plainProj q))
        (σ_naturality_apply (i' ≫ (fibre _ _).ι) 0 z)).mpr
          (isCoCartesianEdge_σ_zero (hq.of_isPullback (IsPullback.of_hasPullback _ _)).1 _)
  refine ⟨r, w, ?_, hw', hr.symm, hw⟩
  have := (Y.isTransportOf_restrict.comp_left (nerveMap newLabels.{u} ▷ C ≫
    withLabels (comp_fibre_ι i'))).comp_right pullback.condition (isCoCartesianEdge_plainPart hq)
  refine (this.of_eq ?_ ?_ ?_).pullback_of_aloneLabels
  · rw [Category.assoc, withLabels_snd, whiskerRight_fst_assoc]
    rfl
  · have e : (nerveMap newLabels.{u} ▷ C ≫ withLabels (comp_fibre_ι i')) ≫
        (matchedPairs _ _).ι ≫ fst _ _ = snd _ _ ≫ i' ≫ (fibre _ _).ι :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (withLabels_fst _)).trans
        (whiskerRight_snd_assoc _ _ _))
    exact (congrArg (· ≫ pullback.fst _ _) e).trans (congrArg (snd _ _ ≫ ·) hi)
  · rw [hr, ← toRelabelled_fst, reassoc_of% hw]
    simp only [Category.assoc]

/-! ### The right adjoint -/

variable {t : newColours (representationFamily.proj X BG) ⟶ representationFamily X BG}
  (ht : t ≫ representationFamily.proj X BG =
    pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)
  (ht' : IsTransportOf (representationFamily.proj X BG) LabelledOperator.coloursIso.hom
    (pullback.snd _ _) (pullback.fst _ _) t)

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

include hq hi ht' in
/-- Values on an object with a right adjoint on the pullbacks of objects without labels. -/
private theorem exists_heckeOrbit
    (hY : ∀ {b b' : NewLabels.{u + 1} 0} (f : b ⟶ b') (e : (relabelled (plainProj q)) _⦋1⦌),
      (pullback.snd (plainProj q) (nerveMap LabelledOperator.relabel)).app _ e =
        ComposableArrows.mk₁ ((NewLabels.over (PlainOperator.moduleObject 0)).map f) →
      IsCoCartesianEdge (pullback.snd _ _) e →
        IsCoCartesianEdge (pullback.snd _ _) (Y.adjoint.app _ e))
    {μ : C ⟶ Prestack.QCoh (ranSpread X BG)} (hμ : Y.HasColourSections ht i' μ) :
    ∃ (h : (Prestack.QCoh (ranSpread X BG) : SSet.{u + 1}) ⟶ overRan q) (r : C ⟶ overRan q),
      IsHeckeOrbit q colours i y h ∧ IsPullbackToRan q i r ∧ ∀ {h' r'},
        AreNaturallyEquivalent h' h → AreNaturallyEquivalent r' r → IsRightAdjointOn h' r' μ := by
  have hr := isCoCartesianFibration_representationFamily X BG
  have sq := IsPullback.of_hasPullback q (nerveMap LabelSet.toModule.{u})
  have sr := IsPullback.of_hasPullback (representationFamily.proj X BG)
    (nerveMap LabelSet.toColour.{u})
  have := hq.1
  have := (hq.of_isPullback sq).1
  have := (hr.of_isPullback sr).1
  have hv : ranColours X BG ≫ pullback.fst _ _ = (β_ _ _).hom ≫ ranReading X BG :=
    pullback.lift_fst _ _ _
  obtain ⟨F, G, adj, hadj, hF, hG, -⟩ := Y.isOver.exists_of_isPullback
    (C' := ⟨_, quasicategory_of_innerFibration (pullback.snd (representationFamily.proj X BG) _)⟩)
    (D' := ⟨_, quasicategory_of_innerFibration (pullback.snd q _)⟩)
    isPullback_toNewColours isPullback_toRelabelled
  have hFc : MapsCoCartesianEdges (pullback.snd _ _) (pullback.snd _ _) F.hom := fun e he => by
    refine .of_isPullback isPullback_toRelabelled ?_
    rw [← NatTrans.comp_app_apply, hF]
    exact Y.isCoCartesianEdge_orbit ((hr.of_isPullback
      (IsPullback.of_hasPullback _ _)).isCoCartesianEdge_app_of_isPullback
        isPullback_toNewColours he)
  have hGc : MapsCoCartesianEdges (pullback.snd _ _) (pullback.snd _ _) G.hom := fun e he => by
    refine .of_isPullback isPullback_toNewColours ?_
    rw [← NatTrans.comp_app_apply, hG]
    obtain ⟨J, J', f, hf⟩ := ComposableArrows.mk₁_surjective ((pullback.snd q _).app _ e)
    refine hY (newLabels.map f) _ ?_ (((hq.of_isPullback
      (IsPullback.of_hasPullback _ _)).of_isPullback
        (IsPullback.of_hasPullback _ _)).isCoCartesianEdge_app_of_isPullback
          isPullback_toRelabelled he)
    have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
      toRelabelled q ≫ pullback.snd _ _ = pullback.snd _ _ ≫ nerveMap aloneLabels) (op ⦋1⦌)) e
    refine e₁.trans ((congrArg ((nerveMap aloneLabels).app (op ⦋1⦌)) hf).trans ?_)
    exact CategoryTheory.nerveMap_app_mk₁ aloneLabels f
  obtain ⟨h, hh, hh'⟩ := exists_isHeckeOrbit hq hi Y hF hadj.1 hFc
  obtain ⟨r, w, hr', hw, hw', hw''⟩ := exists_isPullbackToRan hq hi Y
  refine ⟨h, r, hh, hr', isRightAdjointOn_of_sections hadj hFc hGc hr sr hq sq
    (isEquivalence_ranSections X BG) (v := ranColours X BG)
    (hv.trans (ranSections_family X BG).symm) (pullback.lift_snd _ _ _) hh' hw' hw ?_⟩
  have h₀ := CatTransfer.areNaturallyEquivalentOver_comp_left
    ((β_ (nerve LabelSet.{u}) C).hom ≫ C ◁ nerveMap newLabels)
    (Y.toColourEmbedding.areNaturallyEquivalentOver_labelledSheaves ht ht' i' hμ)
  have e₁ : w ≫ G.hom ≫ pullback.fst _ _ = (nerveMap newLabels.{u} ▷ C ≫
      withLabels (comp_fibre_ι i') ≫ Y.restrict) ≫ Y.adjoint ≫ pullback.fst _ _ := by
    rw [← toNewColours_fst, reassoc_of% hG, reassoc_of% hw'']
    rfl
  have e₂ : nerve LabelSet.{u} ◁ μ ≫ ranColours X BG ≫ pullback.fst _ _ =
      ((β_ (nerve LabelSet.{u}) C).hom ≫ C ◁ nerveMap newLabels) ≫ labelledSheaves μ := by
    rw [hv]
    rfl
  rw [e₁, e₂]
  exact CatTransfer.areNaturallyEquivalentOver_symm hr h₀

variable
  (hcol : colours ≫ representationFamily.proj X BG = q ≫ nerveMap HeckeActionOperad.algebraPart)
  (hcc : ∀ e, IsCoCartesianEdge q e →
    IsCoCartesianEdge (representationFamily.proj X BG) (colours.app _ e))
  (hid : ∀ {Y : HeckeActionOperad.{u + 1}} {n : ℕ} (f : Y ⟶ HeckeActionOperad.moduleObject n),
    Y.scalars.card = 0 → (∀ a, f.act a = none) → Function.Bijective f.label →
      LanglandsTheory.IdentifiesFibre hcol f)

include hq hi ht' hcc hid in
/-- **The action on an object is left adjoint** to the functor that gives objects the sheaves over
the Ran space with their sections of colours. -/
theorem isRanAction_iff_isLeftAdjoint [Quasicategory C]
    (hY : ∀ {b b' : NewLabels.{u + 1} 0} (f : b ⟶ b') (e : (relabelled (plainProj q)) _⦋1⦌),
      (pullback.snd (plainProj q) (nerveMap LabelledOperator.relabel)).app _ e =
        ComposableArrows.mk₁ ((NewLabels.over (PlainOperator.moduleObject 0)).map f) →
      IsCoCartesianEdge (pullback.snd _ _) e →
        IsCoCartesianEdge (pullback.snd _ _) (Y.adjoint.app _ e))
    {μ : C ⟶ Prestack.QCoh (ranSpread X BG)} (hμ : Y.HasColourSections ht i' μ)
    {T : (Prestack.QCoh (ranSpread X BG) : SSet.{u + 1}) ⟶ C} :
    IsRanAction q colours i y T ↔ IsLeftAdjoint T μ := by
  have := MarkedPair.quasicategory_sectionsOver hq.1 (nerveMap LabelSet.toModule.{u})
  have := (isEquivalence_ranSections X BG).1
  obtain ⟨h, r, hh, hr, H⟩ := exists_heckeOrbit hq hi Y ht ht' hY hμ
  refine ⟨fun ⟨h', r', θ, hh', hr', hθ⟩ => ?_, fun hT => ?_⟩
  · exact (isLeftAdjoint_iff_exists_universal (H (hh'.areNaturallyEquivalent hq hcol hcc hid hh)
      (hr'.areNaturallyEquivalent hq hr)) T).2 ⟨θ, hθ⟩
  · obtain ⟨θ, hθ⟩ := (isLeftAdjoint_iff_exists_universal (H (areNaturallyEquivalent_refl _)
      (areNaturallyEquivalent_refl _)) T).1 hT
    exact ⟨h, r, θ, hh, hr, hθ⟩

end LanglandsStatement

end
