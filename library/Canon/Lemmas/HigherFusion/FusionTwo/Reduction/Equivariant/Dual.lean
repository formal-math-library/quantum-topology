/-
The module 2-category of equivariant objects and its dual.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.DualFusion
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Duals
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.FiniteSemisimple
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.InductionCounit
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.InductionGenerator
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.InductionLinear
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Linear
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Triangles
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.UnitPart
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Generator
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.InducedRetraction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Inverses

/-!
# The module 2-category of equivariant objects and its dual

For a finite group acting coherently by invertible module endofunctors on a module 2-category with
a free retraction, the equivariant objects form an indecomposable finite semisimple module
2-category whose dual is a fusion 2-category.

* `HigherFusion.Reduction.ModuleMergeData.isFusionTwoCategory_dual_equivariant`: the statement.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction.ModuleMergeData

open ModuleTwoFunctor

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u₁}
  [Bicategory.{w₁, v₁} C] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)] [LocallyLinear k M] {A : ModuleTwoCategory MC M}
  [A.IsLinear k] {K : Type} [Group K] [Fintype K] (D : ModuleMergeData k K A)

/-- **Equivariant objects form an indecomposable finite semisimple module 2-category with fusion
dual**, a retract of a free module. -/
theorem isFusionTwoCategory_dual_equivariant (hC : IsFusionTwoCategory k MC)
    (hM : IsFiniteSemisimpleTwoCategory M k) (R : FreeRetraction k A) (hs : HasAdjoints R.sect)
    (hr : HasAdjoints R.retr)
    (hu : ∃ u : ModuleTwoFunctor.id (ModuleTwoCategory.regular MC) ⟶ R.free.comp R.forget,
      IsBiadjunction (F := R.free) (G := R.forget) u R.retr)
    (J : M) [Simple (𝟙 J)]
    (hgen : ∀ m : M, ¬ IsZero (𝟙 m) → ∃ (c : C) (f : A.actObj c J ⟶ m), ¬ IsZero f)
    (hm : ∀ {g h u : K} (p : g * h = u) (X : M), IsEquivalence ((D.m p).trans.app X))
    (hD : D.toMergeData.Defect fun _ _ _ _ ↦ (1 : k))
    (hinv : ∀ g, ∃ G : LinearModuleEnd k A,
      Equivalent (LinearModuleEnd k A)
          ((LinearModuleEnd.monoidal k A).tensorObj G ⟨D.φ g, D.linear g⟩)
          (LinearModuleEnd.monoidal k A).tensorUnit.unit ∧
        Equivalent (LinearModuleEnd k A)
          ((LinearModuleEnd.monoidal k A).tensorObj ⟨D.φ g, D.linear g⟩ G)
          (LinearModuleEnd.monoidal k A).tensorUnit.unit) :
    haveI : ∀ g, (D.toModuleMerge.mergeData.T g).IsLinear k := D.linear
    letI := fun a b : D.toModuleMerge.mergeData.Equivariant ↦
      MergeData.Equivariant.homPreadditive k a b
    letI := fun a b : D.toModuleMerge.mergeData.Equivariant ↦
      MergeData.Equivariant.homLinear k a b
    haveI : LocallyLinear k D.toModuleMerge.mergeData.Equivariant :=
      MergeData.Equivariant.locallyLinear_of_locallyLinear _
    haveI := D.toModuleMerge.isLinear_equivariantModule k
    IsFiniteSemisimpleTwoCategory D.toModuleMerge.mergeData.Equivariant k ∧
      D.toModuleMerge.equivariantModule.IsIndecomposable ∧
      Nonempty (FreeRetraction k D.toModuleMerge.equivariantModule) ∧
      ∃ _ : LocallyLinear k (LinearModuleEnd k D.toModuleMerge.equivariantModule),
        IsFusionTwoCategory k
          (LinearModuleEnd.monoidal k D.toModuleMerge.equivariantModule) := by
  have : ∀ g, (D.toModuleMerge.mergeData.T g).IsLinear k := D.linear
  let := fun a b : D.toModuleMerge.mergeData.Equivariant ↦
    MergeData.Equivariant.homPreadditive k a b
  let := fun a b : D.toModuleMerge.mergeData.Equivariant ↦
    MergeData.Equivariant.homLinear k a b
  have : LocallyLinear k D.toModuleMerge.mergeData.Equivariant :=
    MergeData.Equivariant.locallyLinear_of_locallyLinear _
  have := D.toModuleMerge.isLinear_equivariantModule k
  have := hM.hasFiniteDirectSums
  have := hasFiniteDirectSums_linearEnd k A
  obtain ⟨S⟩ := FamilyDirectSum.exists_of_hasFiniteDirectSums (LinearModuleEnd k A) K D.part
  have hK : (Fintype.card K : k) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨ε', ε, hε', hε, ⟨r⟩, hεπ, hει⟩ := D.exists_inductionCounit hm S hD hK
  let e (b) := (D.nonempty_pointRetraction_inductionLift hm S hD hK b).some
  let I := (D.inductionLift hm S hD).lift
  have hM' := MergeData.Equivariant.isFiniteSemisimpleTwoCategory hK hM I.toPseudofunctor e
  obtain ⟨G, hG, hG'⟩ := hinv 1
  have : Simple (𝟙 ((D.φ 1).obj J)) :=
    simple_id_obj (F := D.part 1) hG' hG hM J
  have := D.simple_id_inductionLift hm S hD hM.isFiniteSemisimple hK J
  have hgen' := D.exists_hom_inductionLift hm S hD hM J
    (fun X hX ↦ hgen X (@Simple.not_isZero _ _ _ _ hX)) e
  refine ⟨hM', isIndecomposable_of_generator k _ (I.obj J) hgen', ?_⟩
  have : S.pt.1.toPseudofunctor.IsLinear k := S.pt.2
  obtain ⟨R', hsR, hrR, huR⟩ := exists_freeRetraction_induced R
    D.toModuleMerge.forgetModule_isLinear (D.inductionLift hm S hD).lift_isLinear r
  obtain ⟨u, hu⟩ := hu
  obtain ⟨j, hj⟩ := D.exists_unitPart hm hG
  have hι := (D.exists_inductionTriangles hm S hD j hj ε' ε (fun X ↦ hεπ X 1) hει).1
  have := R'.locallyLinear_linearEnd hM'.isFiniteSemisimple
  have := hC.isLinear.toLocallyLinear
  exact ⟨⟨R'⟩, ‹_›, R'.isFusionTwoCategory_linearEnd hM' (hsR hs hε') (hrR hr hε) (J := I.obj J)
    hgen' fun X ↦ R'.exists_dualPairs_linearEnd hC.isLinear
      hC.isFiniteSemisimpleTwoCategory.hasAdjoints (hrR hr hε) (huR u _ hu hι)
      hC.exists_rightDual hM' (hsR hs hε') X⟩

end HigherFusion.Reduction.ModuleMergeData
