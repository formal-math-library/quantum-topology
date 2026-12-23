/-
The underlying unit of induction to equivariant objects.
-/
import Canon.Lemmas.Bicategory.DirectSum.Adjoint
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Induction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.PointTransformation
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PreSum

/-!
# The underlying unit of induction

For a finite group acting weakly by linear module 2-functors, the forgetful module 2-functor maps
to its composite with the sum of the action by a transformation with the tautological
transformations as its projections.  It has an adjoint on both sides, inverse to each tautological
transformation on its summand, and the unit of the adjunction has a retraction.

* `HigherFusion.Reduction.ModuleMergeData.exists_underlyingUnit`: the transformation, its adjoint
  and their values.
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
  [IsLocallyAdditive (LinearModuleEnd k A)] {K : Type} [Group K] [Fintype K]
  (D : ModuleMergeData k K A) (S : FamilyDirectSum D.part)

/-- **The underlying unit of induction**: a transformation from the forgetful module 2-functor to
its composite with the sum, with the tautological transformations as its projections, with an
adjoint on both sides whose values invert them on the summands and a unit with a retraction. -/
theorem exists_underlyingUnit :
    ∃ (e : D.toModuleMerge.forgetModule ⟶ D.toModuleMerge.forgetModule.comp S.pt.1)
      (e₀ : D.toModuleMerge.forgetModule.comp S.pt.1 ⟶ D.toModuleMerge.forgetModule)
      (a : Bicategory.Adjunction e e₀) (ρ : e ≫ e₀ ⟶ 𝟙 D.toModuleMerge.forgetModule),
      a.unit ≫ ρ = 𝟙 _ ∧ Nonempty (Bicategory.Adjunction e₀ e) ∧
      (∀ f, Nonempty (e ≫ preTransformation D.toModuleMerge.forgetModule (S.π f).hom ≅
        D.toModuleMerge.ptTransformation f)) ∧
      (∀ (X : D.toModuleMerge.mergeData.Equivariant) (f : K),
        Nonempty (e.trans.app X ≫ (S.π f).hom.trans.app X.obj ≅ X.pt f)) ∧
      ∀ (X : D.toModuleMerge.mergeData.Equivariant) (f : K),
        Nonempty (((S.incl f).hom.trans.app X.obj ≫ e₀.trans.app X) ≫ X.pt f ≅ 𝟙 _) := by
  let := fun F G : ModuleTwoFunctor D.toModuleMerge.equivariantModule A =>
    homPreadditive k D.toModuleMerge.equivariantModule A F G
  have := isLocallyAdditive_moduleTwoFunctor k A D.toModuleMerge.equivariantModule
  let T := preSum D.toModuleMerge.forgetModule S
  obtain ⟨e, he⟩ := exists_comp_iso_of_orthogonal T.π T.incl (fun f => ⟨T.unit f⟩) T.orth
    fun f => D.toModuleMerge.ptTransformation f
  have hpe (f : K) : Bicategory.IsEquivalence (e ≫ T.π f) :=
    isEquivalence_of_iso (he f).some.symm (ModuleTwoFunctor.isEquivalence_of_app _
      fun X => X.pt_isEquivalence f)
  obtain ⟨e₀, a, a', hinv, hρ⟩ := T.exists_adjoint_of_projections e hpe
  obtain ⟨ρ, h⟩ := hρ 1
  refine ⟨e, e₀, a, ρ, h, a', he, fun X f => ⟨?_⟩, fun X f => ⟨?_⟩⟩
  · exact (evalFunctor _ _ X).mapIso (he f).some
  · exact whiskerLeftIso _ ((evalFunctor _ _ X).mapIso (he f).some).symm ≪≫
      (evalFunctor _ _ X).mapIso (hinv f).some

end HigherFusion.Reduction.ModuleMergeData
