/-
The dual of the module of equivariant objects is connected.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.InductionCounit
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.InductionLinear
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Triangles
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.InducedRetraction

/-!
# Connectedness of the dual of the module of equivariant objects

When every nonzero endofunctor of a module 2-category receives a nonzero 1-morphism from one of
the group, every nonzero endofunctor of the module of equivariant objects receives one from the
identity.

* `HigherFusion.Reduction.ModuleMergeData.exists_hom_part`: endofunctors of the group covering
  the simple ones map to every nonzero endofunctor.
* `HigherFusion.Reduction.ModuleMergeData.exists_hom_equivariant`: the dual is connected.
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
  [LocallyLinear k M] [A.IsLinear k] {K : Type} [Group K] (D : ModuleMergeData k K A)

/-- **Endofunctors covering the simple ones map to every nonzero one.** -/
theorem exists_hom_part [IsAlgClosed k] [LocallyLinear k (LinearModuleEnd k A)]
    (hE : IsFiniteSemisimpleTwoCategory (LinearModuleEnd k A) k)
    (hcover : ∀ F : LinearModuleEnd k A, Simple (𝟙 F) →
      ∃ g, Equivalent (LinearModuleEnd k A) F ⟨D.φ g, D.linear g⟩)
    (G₀ : LinearModuleEnd k A) (hG : ¬ IsZero (𝟙 G₀)) :
    ∃ (g : K) (f : D.part g ⟶ G₀), ¬ IsZero f := by
  obtain ⟨d⟩ := exists_simpleSummands hE G₀
  obtain ⟨i, hi⟩ : ∃ i, ¬ IsZero (d.ι i ≫ 𝟙 G₀) := by
    by_contra! h
    exact hG (d.isZero_of_ι (k := k) h)
  obtain ⟨g, hg⟩ : ∃ g, Equivalent (LinearModuleEnd k A) (d.obj i) (D.part g) :=
    hcover (d.obj i) (d.simple i)
  obtain ⟨e, e', ⟨η⟩, ⟨ε⟩⟩ := hg
  exact ⟨g, e' ≫ d.ι i ≫ 𝟙 G₀,
    fun h ↦ hi (isZero_of_isEquivalence_comp k ⟨e, ⟨ε.symm⟩, ⟨η.symm⟩⟩ h)⟩

variable [IsLocallyAdditive M] [IsLocallyAdditive (LinearModuleEnd k A)] [Fintype K]
  (hm : ∀ {g h u : K} (p : g * h = u) (X : M), IsEquivalence ((D.m p).trans.app X))
  (S : FamilyDirectSum D.part) (hD : D.toMergeData.Defect fun _ _ _ _ ↦ (1 : k))

include hm S hD in
/-- **The dual of the module of equivariant objects is connected** when the endofunctors of the
group map to every nonzero endofunctor of the module below and the one at the unit is invertible
with an invertible transformation from the identity. -/
theorem exists_hom_equivariant (hK : (Fintype.card K : k) ≠ 0)
    (j : ModuleTwoFunctor.id A ⟶ D.φ 1) (hj : ∀ m, IsEquivalence (j.trans.app m))
    (hφ : ∀ G₀ : LinearModuleEnd k A, ¬ IsZero (𝟙 G₀) →
      ∃ (g : K) (f : D.part g ⟶ G₀), ¬ IsZero f) :
    haveI : ∀ g, (D.toModuleMerge.mergeData.T g).IsLinear k := D.linear
    letI := fun a b : D.toModuleMerge.mergeData.Equivariant ↦
      MergeData.Equivariant.homPreadditive k a b
    letI := fun a b : D.toModuleMerge.mergeData.Equivariant ↦
      MergeData.Equivariant.homLinear k a b
    ∀ [LocallyLinear k D.toModuleMerge.mergeData.Equivariant]
      [D.toModuleMerge.equivariantModule.IsLinear k]
      (G : LinearModuleEnd k D.toModuleMerge.equivariantModule), ¬ IsZero (𝟙 G) →
      ∃ t : LinearModuleEnd.unit k D.toModuleMerge.equivariantModule ⟶ G, ¬ IsZero t := by
  have : ∀ g, (D.toModuleMerge.mergeData.T g).IsLinear k := D.linear
  let := fun a b : D.toModuleMerge.mergeData.Equivariant ↦
    MergeData.Equivariant.homPreadditive k a b
  let := fun a b : D.toModuleMerge.mergeData.Equivariant ↦
    MergeData.Equivariant.homLinear k a b
  intro _ _ G hG
  obtain ⟨ε', ε, -, -, ⟨r⟩, hε', hε⟩ := D.exists_inductionCounit hm S hD hK
  obtain ⟨hb, hι⟩ := D.exists_inductionTriangles hm S hD j hj ε' ε (fun X ↦ hε' X 1) hε
  exact exists_hom_of_induced D.toModuleMerge.forgetModule_isLinear
    (ModuleMerge.LiftData.lift_isLinear _ (hS := S.pt.2)) r
    (D.inductionι hm S hD j) hb.zag hb.zig hι D.part D.toModuleMerge.ptTransformation
    (fun g X ↦ X.pt_isEquivalence g) hφ G hG

end HigherFusion.Reduction.ModuleMergeData
