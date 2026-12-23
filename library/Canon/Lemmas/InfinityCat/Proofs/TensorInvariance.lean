import Canon.InfinityCat.StableTensorProduct
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.PresentableTensor.FullParts
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousTransfer
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityCat.Stable.RightExactPrecomposition
import Canon.Lemmas.InfinityCat.TensorAdjunction
import Canon.Lemmas.InfinityCat.UnitorTensorProduct

/-!
# Invariance of tensor products of presentable stable categories

Preservation of colimits in each variable is invariant under natural equivalence, and a tensor
product stays one under natural equivalence, under composition with an equivalence in
one variable and under composition with an equivalence of the target.

See more: Lurie, *Higher algebra*, Section 4.8.1.

## Main results

* `InfinityCat.PreservesColimitsInEachVariable.of_areNaturallyEquivalent`
* `InfinityCat.IsStableTensorProduct.of_areNaturallyEquivalent`
* `InfinityCat.IsStableTensorProduct.precomp_equivalence`, `precomp_equivalence_right`
* `InfinityCat.IsStableTensorProduct.comp_equivalence`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (pre)

namespace InfinityCat

variable {X X' Y Z : SSet.{u}} [Quasicategory X] [Quasicategory Y] [Quasicategory Z]

/-- Preservation of colimits in each variable is invariant under natural equivalence. -/
theorem PreservesColimitsInEachVariable.of_areNaturallyEquivalent
    (hZ : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K Z)
    {F G : X ⊗ Y ⟶ Z} (hF : PreservesColimitsInEachVariable.{w} F)
    (e : AreNaturallyEquivalent F G) : PreservesColimitsInEachVariable.{w} G :=
  ⟨fun y => preservesSmallColimits_of_areNaturallyEquivalent hZ (hF.1 y) (e.comp_left _),
    fun x => preservesSmallColimits_of_areNaturallyEquivalent hZ (hF.2 x) (e.comp_left _)⟩

omit [Quasicategory X] [Quasicategory Y] [Quasicategory Z] in
/-- Precomposition in the second variable keeps the preservation of colimits in each variable. -/
theorem PreservesColimitsInEachVariable.whiskerLeft_comp {G : X ⊗ Y ⟶ Z}
    (hG : PreservesColimitsInEachVariable.{w} G) {φ : X' ⟶ Y}
    (hφ : SSet.PreservesSmallColimits.{w} φ) :
    PreservesColimitsInEachVariable.{w} ((X ◁ φ) ≫ G) := by
  refine ⟨fun y => ?_, fun x => ?_⟩
  · rw [lift_whiskerLeft_assoc, SSet.const_comp]
    exact hG.1 _
  · rw [show lift (SSet.const x) (𝟙 X') ≫ (X ◁ φ) ≫ G =
        φ ≫ lift (SSet.const x) (𝟙 Y) ≫ G by
      rw [lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc φ, comp_lift, SSet.comp_const,
        Category.comp_id]]
    exact PresentableObj.preservesSmallColimits_comp hφ (hG.2 x)

/-- Products with a quasicategory on the left keep natural equivalences. -/
theorem AreNaturallyEquivalent.whiskerLeft {A B : SSet.{u}} [Quasicategory B] {f g : A ⟶ B}
    (h : AreNaturallyEquivalent f g) (Z : SSet.{u}) [Quasicategory Z] :
    AreNaturallyEquivalent (Z ◁ f) (Z ◁ g) := by
  have : Quasicategory (B ⊗ Z : SSet.{u}) := quasicategory_tensorObj B Z
  have := ((h.whiskerRight Z).comp_left (β_ Z A).hom).comp_right (β_ B Z).hom
  simpa using this

namespace IsStableTensorProduct

variable {T : SSet.{u}}

omit [Quasicategory Z] in
/-- A functor naturally equivalent to a tensor product is one. -/
theorem of_areNaturallyEquivalent {P P' : X ⊗ Y ⟶ T} (hP : IsStableTensorProduct.{w} P)
    (e : AreNaturallyEquivalent P P') : IsStableTensorProduct.{w} P' := by
  obtain ⟨⟨_, hTp⟩, hTs, hPc, hR⟩ := hP
  have hP' := hPc.of_areNaturallyEquivalent
    (fun K hK => hasColimitsOfShape_of_isCocomplete hTp.1 hK) e
  refine ⟨⟨inferInstance, hTp⟩, hTs, hP', fun E hE hEp hEs => ?_⟩
  obtain ⟨R, hRi, hRe⟩ := hR E hE hEp hEs
  have hsym : ∀ {V : SSet.{u}} (x : ((ihom V).obj E) _⦋0⦌),
      (homVertexEquiv V E).symm x = SSet.homOfVertex x := fun _ => rfl
  let L := cocontinuousFunctors.{w} T E
  let B := biCocontinuousFunctors.{w} X Y E
  obtain ⟨R', hR'⟩ : ∃ R' : (L : SSet.{u}) ⟶ B, R' ≫ B.ι = L.ι ≫ (pre P').app E :=
    exists_lift_fullSubcomplex (P := cocontinuousMaps.{w} T E)
      (Q := {x | PreservesColimitsInEachVariable.{w} ((homVertexEquiv (X ⊗ Y) E).symm x)}) _
      fun x hx => by
        rw [Set.mem_ofPred_eq, hsym, SSet.homOfVertex_pre_app_vertex]
        exact hP'.comp hx
  refine ⟨R', hR', hRe.of_areNaturallyEquivalent (areNaturallyEquivalent_of_comp_ι ?_)⟩
  change AreNaturallyEquivalent (R ≫ B.ι) (R' ≫ B.ι)
  rw [hRi, hR']
  exact (e.pre (E := E)).comp_left _

omit [Quasicategory Z] in
/-- A tensor product composed with an equivalence of products that respects functors preserving
colimits in each variable is one. -/
theorem precomp_of_respects [Quasicategory X'] {Y' : SSet.{u}} [Quasicategory Y'] {P : X ⊗ Y ⟶ T}
    (hP : IsStableTensorProduct.{w} P) {φ : X' ⊗ Y' ⟶ X ⊗ Y} {ψ : X ⊗ Y ⟶ X' ⊗ Y'}
    (h₁ : AreNaturallyEquivalent (𝟙 _) (φ ≫ ψ)) (h₂ : AreNaturallyEquivalent (ψ ≫ φ) (𝟙 _))
    (hφ : ∀ {E : SSet.{u}} [Quasicategory E] {G : X ⊗ Y ⟶ E},
      PreservesColimitsInEachVariable.{w} G → PreservesColimitsInEachVariable.{w} (φ ≫ G))
    (hψ : ∀ {E : SSet.{u}} [Quasicategory E] {G : X' ⊗ Y' ⟶ E},
      PreservesColimitsInEachVariable.{w} G → PreservesColimitsInEachVariable.{w} (ψ ≫ G)) :
    IsStableTensorProduct.{w} (φ ≫ P) := by
  obtain ⟨⟨_, hTp⟩, hTs, hPc, hR⟩ := hP
  refine ⟨⟨inferInstance, hTp⟩, hTs, hφ hPc, fun E hE hEp hEs => ?_⟩
  obtain ⟨R, hRi, hRe⟩ := hR E hE hEp hEs
  have hcol : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hEp.1 hK
  have : Quasicategory (X' ⊗ Y' : SSet.{u}) := quasicategory_tensorObj X' Y'
  have hpre : IsEquivalence ((pre φ).app E) := by
    refine ⟨inferInstance, inferInstance, (pre ψ).app E, AreNaturallyEquivalent.symm ?_, ?_⟩
    · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map]
      simpa only [MonoidalClosed.pre_id, NatTrans.id_app] using h₂.pre (E := E)
    · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map]
      simpa only [MonoidalClosed.pre_id, NatTrans.id_app] using h₁.symm.pre (E := E)
  have hsym : ∀ {V : SSet.{u}} (x : ((ihom V).obj E) _⦋0⦌),
      (homVertexEquiv V E).symm x = SSet.homOfVertex x := fun _ => rfl
  obtain ⟨F', hF', hFe⟩ := exists_isEquivalence_restrict_of_iff hpre
    (P := {x | PreservesColimitsInEachVariable.{w} ((homVertexEquiv (X ⊗ Y) E).symm x)})
    (Q := {x | PreservesColimitsInEachVariable.{w} ((homVertexEquiv (X' ⊗ Y') E).symm x)})
    (fun x => by
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hsym, hsym, SSet.homOfVertex_pre_app_vertex]
      refine ⟨fun h => hφ h, fun h => (hψ h).of_areNaturallyEquivalent hcol ?_⟩
      rw [← Category.assoc]
      simpa only [Category.id_comp] using h₂.comp_right (homOfVertex x))
    (fun a b hab ha => by
      rw [Set.mem_ofPred_eq] at ha ⊢
      refine ha.of_areNaturallyEquivalent hcol (areNaturallyEquivalent_iff_vertexIso.2 ?_)
      simpa only [Equiv.apply_symm_apply] using hab)
  refine ⟨R ≫ F', ?_, hRe.comp hFe⟩
  exact (Category.assoc _ _ _).trans ((congrArg (R ≫ ·) hF').trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (pre φ).app E) hRi).trans
      (by rw [Category.assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map]))))

omit [Quasicategory Z] in
/-- A tensor product composed with an equivalence in the first variable is one. -/
theorem precomp_equivalence [Quasicategory X'] {P : X ⊗ Y ⟶ T}
    (hP : IsStableTensorProduct.{w} P) {e : X' ⟶ X} (he : IsEquivalence e) :
    IsStableTensorProduct.{w} ((e ▷ Y) ≫ P) := by
  obtain ⟨-, -, e', h₁, h₂⟩ := id he
  have he' : IsEquivalence e' := ⟨inferInstance, inferInstance, e, h₂.symm, h₁.symm⟩
  refine hP.precomp_of_respects (ψ := e' ▷ Y) ?_ ?_
    (fun hG => hG.whiskerRight_comp (IsEquivalence.preservesSmallColimits he))
    fun hG => hG.whiskerRight_comp (IsEquivalence.preservesSmallColimits he')
  · rw [← comp_whiskerRight]
    simpa only [MonoidalCategory.id_whiskerRight] using h₁.whiskerRight Y
  · rw [← comp_whiskerRight]
    simpa only [MonoidalCategory.id_whiskerRight] using h₂.whiskerRight Y

omit [Quasicategory Z] in
/-- A tensor product composed with an equivalence in the second variable is one. -/
theorem precomp_equivalence_right [Quasicategory X'] {P : X ⊗ Y ⟶ T}
    (hP : IsStableTensorProduct.{w} P) {e : X' ⟶ Y} (he : IsEquivalence e) :
    IsStableTensorProduct.{w} ((X ◁ e) ≫ P) := by
  obtain ⟨-, -, e', h₁, h₂⟩ := id he
  have he' : IsEquivalence e' := ⟨inferInstance, inferInstance, e, h₂.symm, h₁.symm⟩
  refine hP.precomp_of_respects (ψ := X ◁ e') ?_ ?_
    (fun hG => hG.whiskerLeft_comp (IsEquivalence.preservesSmallColimits he))
    fun hG => hG.whiskerLeft_comp (IsEquivalence.preservesSmallColimits he')
  · rw [← MonoidalCategory.whiskerLeft_comp]
    simpa only [MonoidalCategory.whiskerLeft_id] using h₁.whiskerLeft X
  · rw [← MonoidalCategory.whiskerLeft_comp]
    simpa only [MonoidalCategory.whiskerLeft_id] using h₂.whiskerLeft X

omit [Quasicategory X] [Quasicategory Y] [Quasicategory Z] in
/-- A tensor product composed with an equivalence of its target is one. -/
theorem comp_equivalence {M : SSet.{u}} [Quasicategory M] {P : X ⊗ Y ⟶ T}
    (hP : IsStableTensorProduct.{w} P) (hMp : IsPresentable.{w} M)
    (hMs : SSet.IsStableCategory M) {Φ : T ⟶ M} (hΦ : IsEquivalence Φ) :
    IsStableTensorProduct.{w} (P ≫ Φ) := by
  obtain ⟨⟨_, hTp⟩, hTs, hPc, hR⟩ := hP
  have hΦc : SSet.PreservesSmallColimits.{w} Φ := IsEquivalence.preservesSmallColimits hΦ
  refine ⟨⟨inferInstance, hMp⟩, hMs, hPc.comp hΦc, fun E hE hEp hEs => ?_⟩
  obtain ⟨R, hRi, hRe⟩ := hR E hE hEp hEs
  obtain ⟨-, -, Ψ, h₁, h₂⟩ := id hΦ
  have hΨ : IsEquivalence Ψ := ⟨inferInstance, inferInstance, Φ, h₂.symm, h₁.symm⟩
  have hcol : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hEp.1 hK
  have hpre : IsEquivalence ((pre Φ).app E) := by
    refine ⟨inferInstance, inferInstance, (pre Ψ).app E, AreNaturallyEquivalent.symm ?_, ?_⟩
    · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map]
      simpa only [MonoidalClosed.pre_id, NatTrans.id_app] using h₂.pre (E := E)
    · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map]
      simpa only [MonoidalClosed.pre_id, NatTrans.id_app] using h₁.symm.pre (E := E)
  obtain ⟨F', hF', hFe⟩ := exists_isEquivalence_restrict_of_iff hpre
    (P := cocontinuousMaps.{w} M E) (Q := cocontinuousMaps.{w} T E)
    (fun x => by
      change SSet.PreservesSmallColimits.{w} (homOfVertex x) ↔
        SSet.PreservesSmallColimits.{w} (homOfVertex _)
      rw [SSet.homOfVertex_pre_app_vertex]
      refine ⟨fun h => PresentableObj.preservesSmallColimits_comp hΦc h, fun h => ?_⟩
      refine preservesSmallColimits_of_areNaturallyEquivalent hcol
        (PresentableObj.preservesSmallColimits_comp
          (IsEquivalence.preservesSmallColimits hΨ) h) ?_
      rw [← Category.assoc]
      simpa only [Category.id_comp] using h₂.comp_right (homOfVertex x))
    (fun a b hab ha => by
      refine preservesSmallColimits_of_areNaturallyEquivalent hcol ha
        (areNaturallyEquivalent_iff_vertexIso.2 ?_)
      change VertexIso _ (SSet.diagramVertex (homOfVertex a)) (SSet.diagramVertex (homOfVertex b))
      rwa [SSet.diagramVertex_homOfVertex_eq, SSet.diagramVertex_homOfVertex_eq])
  refine ⟨F' ≫ R, ?_, hFe.comp hRe⟩
  exact (Category.assoc _ _ _).trans ((congrArg (F' ≫ ·) hRi).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (pre P).app E) hF').trans
      ((Category.assoc _ _ _).trans (congrArg ((cocontinuousFunctors.{w} M E).ι ≫ ·)
        (by rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map]))))))

end IsStableTensorProduct

end InfinityCat
