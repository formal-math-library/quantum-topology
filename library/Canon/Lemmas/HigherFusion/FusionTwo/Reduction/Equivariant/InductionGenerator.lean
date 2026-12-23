/-
The induced object of an object with simple identity has simple identity.
-/
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.SumRetract
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Induction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.LiftFunctor
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Simples

/-!
# Simplicity of induced objects

The summands of an induced object are permuted by its structure, so an endomorphism of its
identity is fixed by its value on the summand at the unit element of the group.

* `HigherFusion.Reduction.ModuleMergeData.simple_id_inductionLift`: the induced object has simple
  identity when the summand at the unit does.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction.ModuleMergeData

open ModuleTwoFunctor

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  {MC : MonoidalBicategory C} {M : Type u₂} [Bicategory.{w₂, v₂} M]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)] [LocallyLinear k M]
  [A.IsLinear k] [IsLocallyAdditive M] [IsLocallyAdditive (LinearModuleEnd k A)]
  {K : Type} [Group K] [Fintype K] (D : ModuleMergeData k K A)
  (hm : ∀ {g h u : K} (p : g * h = u) (X : M), IsEquivalence ((D.m p).trans.app X))
  (S : FamilyDirectSum D.part) (hD : D.toMergeData.Defect fun _ _ _ _ ↦ (1 : k))

/-- **An induced object has simple identity** when its summand at the unit does. -/
theorem simple_id_inductionLift
    (hM : ∀ a b : M, CategoryTheory.Linear.IsFiniteSemisimple k (a ⟶ b)) (hK : (Fintype.card K : k) ≠ 0) (J : M) [Simple (𝟙 ((D.φ 1).obj J))] :
    haveI : ∀ g, (D.toModuleMerge.mergeData.T g).IsLinear k := D.linear
    letI := MergeData.Equivariant.homPreadditive k ((D.inductionLift hm S hD).lift.obj J)
      ((D.inductionLift hm S hD).lift.obj J)
    Simple (𝟙 ((D.inductionLift hm S hD).lift.obj J)) := by
  have : ∀ g, (D.toModuleMerge.mergeData.T g).IsLinear k := D.linear
  let a : D.toModuleMerge.mergeData.Equivariant := (D.inductionLift hm S hD).lift.obj J
  let T := appSum S J
  let e := (D.φ 1).obj J
  let ι : e ⟶ a.obj := T.incl 1
  choose v hv using fun h : K ↦ hm (one_mul h : 1 * h = h) J
  refine MergeData.Equivariant.simple_id_of_translates (k := k) a ι (s := fun h ↦ (D.φ h).obj J)
    T.incl v (fun h ↦ ?_) (fun x hx ↦ ?_) (fun hι ↦ ?_) (fun f ↦ ?_) ?_
  · obtain ⟨-, ⟨ε⟩⟩ := hv h
    have := D.linear h
    have := Pseudofunctor.IsLinear.additive (k := k) (F := (D.φ h).toPseudofunctor)
    let m {f n : K} (p : f * h = n) :
        T.incl h ≫ (D.shift hm S h).hom.trans.app J ≫ ((D.φ h).map (T.π f) ≫
          (D.m p).trans.app J) ≅ T.incl h ≫ T.π n :=
      whiskerLeftIso (T.incl h) ((α_ _ _ _).symm ≪≫ appIso (D.shiftIso hm S p) J)
    let γ : ∀ {f n : K} (p : f * h = n),
        Nonempty ((T.incl h ≫ (D.shift hm S h).hom.trans.app J) ≫ (D.φ h).map (T.π f) ≫
            (D.m p).trans.app J ≅
          (v h ≫ (D.φ h).map ι) ≫ (D.φ h).map (T.π f) ≫ (D.m p).trans.app J) := fun {f n} p ↦ by
      let l := α_ (T.incl h) _ _ ≪≫ m p
      let r : (v h ≫ (D.φ h).map ι) ≫ (D.φ h).map (T.π f) ≫ (D.m p).trans.app J ≅
          v h ≫ (D.φ h).map (ι ≫ T.π f) ≫ (D.m p).trans.app J :=
        α_ _ _ _ ≪≫ whiskerLeftIso (v h) ((α_ _ _ _).symm ≪≫
          whiskerRightIso ((D.φ h).toPseudofunctor.mapComp _ _).symm _)
      by_cases hf : f = 1
      · subst hf
        obtain rfl : n = h := p.symm.trans (one_mul h)
        exact ⟨l ≪≫ T.unit n ≪≫ ε.symm ≪≫ whiskerLeftIso (v n) ((λ_ _).symm ≪≫
          whiskerRightIso (((D.φ n).toPseudofunctor.mapId _).symm ≪≫
            (D.φ n).map₂Iso (T.unit 1).symm) _) ≪≫ r.symm⟩
      · have hn : h ≠ n := fun e ↦ hf (mul_right_cancel (p.trans (e.symm.trans (one_mul h).symm)))
        have h₁ := (T.orth hn).of_iso l
        have h₂ := (isZero_comp_of_right (v h) (isZero_comp_of_left
          (((D.φ h).toPseudofunctor.mapFunctor _ _).map_isZero (T.orth (Ne.symm hf)))
          ((D.m p).trans.app J))).of_iso r
        exact ⟨h₁.iso h₂⟩
    obtain ⟨η, -⟩ := D.exists_whiskerRight_image hm S J (u := h) fun {f n} p ↦ (γ p).some
    exact ⟨η⟩
  · have key (y : 𝟙 T.pt ⟶ 𝟙 T.pt) (hy : ∀ h, T.incl h ◁ y = 0) : y = 0 := by
      refine (whiskerLeft_iff y 0).1 ?_
      rw [whiskerLeft_zero', ← Category.id_comp (𝟙 T.pt ◁ y), ← id_whiskerRight, ← T.total,
        Bicategory.sum_whiskerRight, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [comp_whiskerRight, Category.assoc, ← whisker_exchange, comp_whiskerLeft, hy j,
        whiskerLeft_zero', zero_comp, comp_zero, zero_comp, comp_zero]
    exact key x hx
  · exact Simple.not_isZero (𝟙 ((D.φ 1).obj J))
      ((isZero_comp_of_left hι (T.π 1)).of_iso (T.unit 1).symm)
  · have := (hM e e).1.toIsPresemisimple
    have : Module.Finite k (End (𝟙 e)) := (hM e e).2.1 _ _
    have key (g : T.incl 1 ⟶ T.incl 1) : ∃ c : k, g = c • 𝟙 (T.incl 1) := by
      let z : End (𝟙 e) := (T.unit 1).inv ≫ g ▷ T.π 1 ≫ (T.unit 1).hom
      obtain ⟨c, hc⟩ := (bijective_algebraMap_end_of_simple k (𝟙 e)).surjective z
      have hz : z = c • 𝟙 (𝟙 e) := hc.symm.trans (Algebra.algebraMap_eq_smul_one c)
      have h₁ : g ▷ T.π 1 = c • 𝟙 (T.incl 1 ≫ T.π 1) := by
        rw [← Iso.hom_inv_id (T.unit 1), ← cancel_epi (T.unit 1).inv,
          ← cancel_mono (T.unit 1).hom]
        simp only [Category.assoc, CategoryTheory.Linear.comp_smul,
          CategoryTheory.Linear.smul_comp, Iso.inv_hom_id, Iso.inv_hom_id_assoc]
        exact hz
      refine ⟨c, T.eq_of_whiskerRight fun j ↦ ?_⟩
      by_cases hj : (1 : K) = j
      · subst hj
        rw [LocallyLinear.smul_whiskerRight, id_whiskerRight, h₁]
      · exact (T.orth hj).eq_of_src _ _
    exact key f
  · exact (MergeData.Equivariant.isFiniteSemisimple_hom (k := k) hK
      (hM a.obj a.obj)).1.toIsPresemisimple

end HigherFusion.Reduction.ModuleMergeData

end
