import Canon.Lemmas.CategoryTheory.KrullSchmidt.LocalEnd
import Canon.Lemmas.GradedModule.LocalEnd

/-!
# Krull–Schmidt for finitely generated projective graded modules, in the ambient category

The existence of Krull–Schmidt decompositions in the category of finitely generated projective
graded modules over a graded algebra is restated here for objects of `GradedModuleCatB 𝒜` that
satisfy `GradedModuleCatB.isFGProjective`, with direct sums `⨁ S` taken in `GradedModuleCatB 𝒜`.

## Main results

* `GradedModuleCatB.isLocalRing_end_obj_iff`: a finitely generated projective graded module has
  the same endomorphism ring in the ambient category and in the category of such modules; in
  particular locality of the endomorphism ring means the same in both.
* `GradedModuleCatB.isFGProjective_biproduct`: a finite direct sum of finitely generated
  projective graded modules is finitely generated projective.
* `GradedModuleCatB.exists_iso_biproduct_of_isFGProjective`: existence of a decomposition into
  modules with local endomorphism rings.
-/

universe u v w

open CategoryTheory CategoryTheory.Limits

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

namespace GradedModuleCatB

section Ring

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- A finitely generated projective graded module has a local endomorphism ring in the ambient
category exactly when it has one in the category of finitely generated projective graded
modules. -/
theorem isLocalRing_end_obj_iff (P : (isFGProjective 𝒜).FullSubcategory) :
    IsLocalRing (End P.obj) ↔ IsLocalRing (End P) :=
  (isFGProjective 𝒜).ι.isLocalRing_end_obj_iff P

/-- The direct sum in the ambient category of a finite family of finitely generated projective
graded modules is the direct sum in their category. -/
noncomputable def biproductObjIso {J : Type} [Fintype J]
    (S : J → (isFGProjective 𝒜).FullSubcategory) : (⨁ S).obj ≅ ⨁ fun j => (S j).obj :=
  (isFGProjective 𝒜).ι.mapBiproduct S

/-- A finite direct sum of finitely generated projective graded modules is finitely
generated projective. -/
theorem isFGProjective_biproduct {J : Type} [Fintype J] (S : J → GradedModuleCatB 𝒜)
    (hS : ∀ j, isFGProjective 𝒜 (S j)) : isFGProjective 𝒜 (⨁ S) :=
  isFGProjective_of_iso (biproductObjIso fun j => ⟨S j, hS j⟩)
    (⨁ fun j => (⟨S j, hS j⟩ : (isFGProjective 𝒜).FullSubcategory)).property

end Ring

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

/-- Krull–Schmidt existence in the ambient category: a finitely generated projective
graded module over a graded algebra with finite-dimensional pieces is a finite direct sum of
finitely generated projective graded modules with local endomorphism rings. -/
theorem exists_iso_biproduct_of_isFGProjective (hfin : ∀ m, Module.Finite k (𝒜 m))
    {X : GradedModuleCatB 𝒜} (hX : isFGProjective 𝒜 X) :
    ∃ (n : ℕ) (S : Fin n → GradedModuleCatB 𝒜), (∀ i, isFGProjective 𝒜 (S i)) ∧
      (∀ i, IsLocalRing (End (S i))) ∧ Nonempty (X ≅ ⨁ S) := by
  obtain ⟨n, Y, hY, ⟨e⟩⟩ := exists_iso_biproduct_isLocalRing_end hfin ⟨X, hX⟩
  exact ⟨n, fun i => (Y i).obj, fun i => (Y i).property,
    fun i => (isLocalRing_end_obj_iff (Y i)).2 (hY i),
    ⟨(isFGProjective 𝒜).ι.mapIso e ≪≫ biproductObjIso Y⟩⟩

end GradedModuleCatB
