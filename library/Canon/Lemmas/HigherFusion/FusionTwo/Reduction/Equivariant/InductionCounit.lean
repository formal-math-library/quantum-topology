/-
The counit of induction to equivariant objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.InductionUnit
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.LiftRetraction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.UnderlyingUnit
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.GeneratorRetraction

/-!
# The counit of induction

For a finite group of order invertible in the field, acting weakly by linear module 2-functors,
the unit of induction to equivariant objects and its lifted adjoint exhibit the identity as a
retract of forgetting followed by induction. In particular every equivariant object is a retract
of an induced one.

* `HigherFusion.Reduction.ModuleMergeData.exists_inductionCounit`: the two transformations.
* `HigherFusion.Reduction.ModuleMergeData.nonempty_pointRetraction_inductionLift`: the retractions
  of equivariant objects.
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
  [LocallyLinear k M] [A.IsLinear k]
  [IsLocallyAdditive M] [IsLocallyAdditive (LinearModuleEnd k A)]
  {K : Type} [Group K] [Fintype K] (D : ModuleMergeData k K A)
  (hm : ∀ {g h u : K} (p : g * h = u) (X : M), IsEquivalence ((D.m p).trans.app X))
  (S : FamilyDirectSum D.part)
  (hD : D.toMergeData.Defect fun _ _ _ _ ↦ (1 : k))

/-- **The unit and counit of induction**: adjoints of both, the identity a retract of their
composite, and their values on the summands the 1-morphisms into the images and their inverses. -/
theorem exists_inductionCounit (hK : (Fintype.card K : k) ≠ 0) :
    ∃ (ε' : ModuleTwoFunctor.id D.toModuleMerge.equivariantModule ⟶
        D.toModuleMerge.forgetModule.comp (D.inductionLift hm S hD).lift)
      (ε : D.toModuleMerge.forgetModule.comp (D.inductionLift hm S hD).lift ⟶
        ModuleTwoFunctor.id D.toModuleMerge.equivariantModule),
      HasAdjoints ε' ∧ HasAdjoints ε ∧
      Nonempty (Retract (𝟙 (ModuleTwoFunctor.id D.toModuleMerge.equivariantModule)) (ε' ≫ ε)) ∧
      (∀ (X : D.toModuleMerge.mergeData.Equivariant) (f : K),
        Nonempty ((ε'.trans.app X).1.hom ≫ (S.π f).hom.trans.app X.obj ≅ X.pt f)) ∧
      ∀ (X : D.toModuleMerge.mergeData.Equivariant) (f : K),
        Nonempty (((S.incl f).hom.trans.app X.obj ≫ (ε.trans.app X).1.hom) ≫ X.pt f ≅ 𝟙 _) := by
  have : ∀ g, (D.toModuleMerge.mergeData.T g).IsLinear k := D.linear
  obtain ⟨e, e₀, a, ρ, hρ, ⟨a'⟩, hη, he, he₀⟩ := D.exists_underlyingUnit S
  obtain ⟨ε, h', h, r, hεe⟩ := ModuleMerge.exists_retraction_lift hK
    (D.inductionUnit hm S e (fun f ↦ (hη f).some) hD) a a' ρ hρ
  exact ⟨_, ε, h', h, r, he, fun X f ↦
    ⟨whiskerRightIso (whiskerLeftIso _ (eqToIso (hεe X))) _ ≪≫ (he₀ X f).some⟩⟩

include hD in
/-- **Every equivariant object is a retract of an induced one.** -/
theorem nonempty_pointRetraction_inductionLift (hK : (Fintype.card K : k) ≠ 0)
    (b : D.toModuleMerge.mergeData.Equivariant) :
    Nonempty (PointRetraction ((D.inductionLift hm S hD).lift.obj b.obj) b) := by
  obtain ⟨ε', ε, -, -, ⟨r⟩, -⟩ := D.exists_inductionCounit hm S hD hK
  exact ⟨⟨ε.trans.app b, ε'.trans.app b, r.i.1.as.app b, r.r.1.as.app b,
    congrArg (fun Γ ↦ Γ.1.as.app b) r.retract⟩⟩

end HigherFusion.Reduction.ModuleMergeData
