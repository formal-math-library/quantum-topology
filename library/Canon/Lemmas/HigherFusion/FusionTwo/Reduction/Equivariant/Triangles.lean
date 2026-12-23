/-
The unit of induction to equivariant objects and its triangles.
-/
import Canon.Lemmas.Bicategory.DirectSum.Diagonal
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Biadjoint
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Induction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.LiftTransformation

/-!
# The triangles of induction to equivariant objects

An invertible transformation from the identity to the action of the unit of the group, followed by
the inclusion of that summand, is the unit of a biadjunction between induction and forgetting.

* `HigherFusion.Reduction.ModuleMergeData.inductionι`: the unit.
* `HigherFusion.Reduction.ModuleMergeData.exists_inductionTriangles`: the triangles.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction.ModuleMergeData

open ModuleTwoFunctor

variable {k : Type w} [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)]
  [LocallyLinear k M] [A.IsLinear k] [IsLocallyAdditive M]
  [IsLocallyAdditive (LinearModuleEnd k A)]
  {K : Type} [Group K] [Fintype K] (D : ModuleMergeData k K A)
  (hm : ∀ {g h u : K} (p : g * h = u) (X : M), IsEquivalence ((D.m p).trans.app X))
  (S : FamilyDirectSum D.part) (hD : D.toMergeData.Defect fun _ _ _ _ ↦ (1 : k))

/-- The unit of induction: into the summand at the unit of the group. -/
def inductionι (j : ModuleTwoFunctor.id A ⟶ D.φ 1) :
    ModuleTwoFunctor.id A ⟶
      (D.inductionLift hm S hD).lift.comp D.toModuleMerge.forgetModule :=
  j ≫ (S.incl 1).hom ≫ rightUnitTransformationInv S.pt.1

/-- The component of the unit of induction. -/
def inductionιApp (j : ModuleTwoFunctor.id A ⟶ D.φ 1) (m : M) :
    (D.inductionι hm S hD j).trans.app m ≅ j.trans.app m ≫ (S.incl 1).hom.trans.app m :=
  whiskerLeftIso _ (ρ_ _)

/-- **The triangles of induction.** -/
theorem exists_inductionTriangles (j : ModuleTwoFunctor.id A ⟶ D.φ 1)
    (hj : ∀ m, IsEquivalence (j.trans.app m))
    (ε' : ModuleTwoFunctor.id D.toModuleMerge.equivariantModule ⟶
      D.toModuleMerge.forgetModule.comp (D.inductionLift hm S hD).lift)
    (ε : D.toModuleMerge.forgetModule.comp (D.inductionLift hm S hD).lift ⟶
      ModuleTwoFunctor.id D.toModuleMerge.equivariantModule)
    (hε' : ∀ X : D.toModuleMerge.mergeData.Equivariant,
      Nonempty ((ε'.trans.app X).1.hom ≫ (S.π 1).hom.trans.app X.obj ≅ X.pt 1))
    (hε : ∀ (X : D.toModuleMerge.mergeData.Equivariant) (f : K),
      Nonempty (((S.incl f).hom.trans.app X.obj ≫ (ε.trans.app X).1.hom) ≫ X.pt f ≅ 𝟙 _)) :
    IsBiadjunction (F := (D.inductionLift hm S hD).lift) (G := D.toModuleMerge.forgetModule)
        (D.inductionι hm S hD j) ε ∧
      ∀ X : D.toModuleMerge.mergeData.Equivariant, ∃ v : X.obj ⟶ X.obj, IsEquivalence v ∧
        Nonempty (Retract (v ≫ (D.inductionι hm S hD j).trans.app X.obj)
          (D.toModuleMerge.forgetModule.map (ε'.trans.app X))) := by
  -- the inclusions followed by the counit are inverse to the structure
  have hq (X : D.toModuleMerge.mergeData.Equivariant) (f : K) :
      IsEquivalence ((S.incl f).hom.trans.app X.obj ≫ (ε.trans.app X).1.hom) := by
    obtain ⟨g, ⟨η⟩, ⟨θ⟩⟩ := X.pt_isEquivalence f
    let q := (S.incl f).hom.trans.app X.obj ≫ (ε.trans.app X).1.hom
    have hg : IsEquivalence g := ⟨X.pt f, ⟨θ.symm⟩, ⟨η.symm⟩⟩
    exact hg.of_iso ((λ_ g).symm ≪≫ whiskerRightIso (hε X f).some.symm g ≪≫ α_ q _ g ≪≫
      whiskerLeftIso q η.symm ≪≫ ρ_ q)
  refine ⟨⟨fun m ↦ MergeData.Equivariant.isEquivalence_of_hom _ ?_, fun X ↦ ?_⟩, fun X ↦ ?_⟩
  · let X : D.toModuleMerge.mergeData.Equivariant := (D.inductionLift hm S hD).lift.obj m
    let T := appSum S m
    let ι₀ := (D.inductionι hm S hD j).trans.app m
    let e := (ε.trans.app X).1.hom
    let z : T.pt ⟶ T.pt := S.pt.1.map ι₀ ≫ e
    -- the value on a summand
    have key (f u a : K) (p : a * f = u) :
        Nonempty (T.incl f ≫ z ≫ T.π u ≅ (D.φ f).map (j.trans.app m) ≫
          (D.φ f).map (T.incl 1 ≫ T.π a) ≫ (D.m p).trans.app m) := by
      let q := (S.incl f).hom.trans.app X.obj ≫ e
      let P := (D.shift hm S f).hom.trans.app m
      let c : q ≫ T.π u ≅ (D.φ f).map (T.π a) ≫ (D.m p).trans.app m :=
        whiskerLeftIso q ((appIso (D.shiftIso hm S p) m).symm ≪≫ α_ _ _ _) ≪≫
          (α_ q P _).symm ≪≫ whiskerRightIso (hε X f).some _ ≪≫ λ_ _
      exact ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso
          ((α_ _ _ _).symm ≪≫
            whiskerRightIso ((S.incl f).hom.trans.naturality ι₀).symm e ≪≫
            α_ _ _ _ ≪≫ whiskerRightIso ((D.φ f).map₂Iso (D.inductionιApp hm S hD j m) ≪≫
              (D.φ f).mapComp _ _) q) _ ≪≫
        α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ c ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso ((D.φ f).mapComp _ _).symm _)⟩
    refine T.isEquivalence_of_diagonal z (fun f ↦ ?_) fun {f u} hfu ↦ ?_
    · obtain ⟨κ⟩ := key f f 1 (one_mul f)
      refine IsEquivalence.of_iso κ.symm ?_
      refine (IsEquivalence.map' (D.φ f).toPseudofunctor (hj m)).comp
        (IsEquivalence.of_iso ?_ (hm (one_mul f : 1 * f = f) m))
      exact (λ_ _).symm ≪≫ whiskerRightIso (((D.φ f).toPseudofunctor.mapId _).symm ≪≫
        (D.φ f).map₂Iso (T.unit 1).symm) _
    · obtain ⟨κ⟩ := key f u (u * f⁻¹) (inv_mul_cancel_right u f)
      have := D.linear f
      have := Pseudofunctor.IsLinear.additive (k := k) (F := (D.φ f).toPseudofunctor)
      exact (isZero_comp_of_right _ (isZero_comp_of_left
        (((D.φ f).toPseudofunctor.mapFunctor _ _).map_isZero
          (T.orth fun e ↦ hfu (mul_inv_eq_one.1 e.symm).symm)) _)).of_iso κ
  · exact IsEquivalence.of_iso (whiskerRightIso (D.inductionιApp hm S hD j X.obj) _ ≪≫
      α_ _ _ _).symm ((hj X.obj).comp (hq X 1))
  · obtain ⟨g, ⟨η⟩, ⟨θ⟩⟩ := hj X.obj
    let T := appSum S X.obj
    let w := (ε'.trans.app X).1.hom
    refine ⟨X.pt 1 ≫ g,
      (X.pt_isEquivalence 1).comp ⟨j.trans.app X.obj, ⟨θ.symm⟩, ⟨η.symm⟩⟩, ?_⟩
    let r : Retract (w ≫ T.π 1 ≫ T.incl 1) (w ≫ 𝟙 T.pt) :=
      (⟨T.merge 1, T.split 1, T.merge_split 1⟩ : Retract (T.π 1 ≫ T.incl 1) (𝟙 T.pt)).map
        (precomp T.pt w)
    exact ⟨(Retract.ofIso (whiskerLeftIso _ (D.inductionιApp hm S hD j X.obj) ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso (X.pt 1) ((α_ _ _ _).symm ≪≫ whiskerRightIso θ _ ≪≫ λ_ _) ≪≫
      whiskerRightIso (hε' X).some.symm _ ≪≫ α_ _ _ _)).trans
        (r.trans (Retract.ofIso (ρ_ w)))⟩

end HigherFusion.Reduction.ModuleMergeData

end
