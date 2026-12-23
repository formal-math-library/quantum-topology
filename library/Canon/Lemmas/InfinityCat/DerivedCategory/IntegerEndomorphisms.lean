import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.Stable
import Canon.Lemmas.InfinityCat.DerivedCategory.DerivedEquivalence
import Canon.Lemmas.InfinityCat.DerivedCategory.SingleVertices
import Canon.Lemmas.InfinityCat.Stable.Additive.Biproduct
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Endomorphisms of the integers in the derived ∞-category

In the derived ∞-category of abelian groups the endomorphisms of `ℤ` are determined by an integer.

## Main results

* `InfinityCat.exists_end_int`
-/

open CategoryTheory CategoryTheory.Limits Simplicial SSet
open InfinityCat.DerivedHo FurtherTheory.DerivedInfinityCategory

noncomputable section

namespace InfinityCat

/-- The derived ∞-category of abelian groups has an object, the group `ℤ`, with an injective
additive map from its endomorphisms to the integers that takes the identity to `1`. -/
theorem exists_end_int : ∃ x : (derivedInfinityCategory (ModuleCat.{0} ℤ)) _⦋0⦌,
    Nonempty ((derivedUnderlying (ModuleCat.{0} ℤ) x).homology 0 ≅ ModuleCat.of ℤ ℤ) ∧
      ∀ _ : Preadditive (hoFunctor.obj (derivedInfinityCategory (ModuleCat.{0} ℤ))),
        ∃ f : (hoObj x ⟶ hoObj x) →+ ℤ, Function.Injective f ∧ f (𝟙 _) = 1 := by
  let A := ModuleCat.{0} ℤ
  let := HasDerivedCategory.standard A
  obtain ⟨x, i, hi⟩ :=
    exists_vertex_replacement.{0} ((CochainComplex.singleFunctor A 0).obj (ModuleCat.of ℤ ℤ))
  refine ⟨x, (homology_of_quasiIso_single neg_zero i).2, fun _ ↦ ?_⟩
  have hC := isStableCategory_derivedInfinityCategory A
  have := hC.quasicategory
  have := hasBinaryBiproducts_hoFunctor hC
  let F : hoFunctor.obj (derivedInfinityCategory A) ⥤ DerivedCategory A := toDerived A
  have : F.IsEquivalence := isEquivalence_toDerived.{_, 0} (A := A)
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  let S := DerivedCategory.singleFunctor A 0
  let j : S.obj (ModuleCat.of ℤ ℤ) ≅ F.obj (hoObj x) :=
    (asIso (DerivedCategory.Q.map i) : _) ≪≫ (toDerivedObjIso x).symm
  let p (e : hoObj x ⟶ hoObj x) := S.preimage (j.hom ≫ F.map e ≫ j.inv)
  have hp (e : hoObj x ⟶ hoObj x) : S.map (p e) = j.hom ≫ F.map e ≫ j.inv := S.map_preimage _
  let f : (hoObj x ⟶ hoObj x) →+ ℤ := AddMonoidHom.mk' (fun e ↦ (p e).hom (1 : ℤ)) fun a b ↦ by
    rw [show p (a + b) = p a + p b from S.map_injective (by
      rw [S.map_add, hp, hp, hp, F.map_add, Preadditive.add_comp, Preadditive.comp_add])]
    rfl
  refine ⟨f, (injective_iff_map_eq_zero f).2 fun e he ↦ F.map_injective ?_, ?_⟩
  · have h := hp e
    rw [show p e = 0 from ModuleCat.hom_ext (LinearMap.ext_ring he), S.map_zero] at h
    rw [F.map_zero, ← cancel_epi j.hom, ← cancel_mono j.inv, Category.assoc, ← h]
    simp
  · change (p (𝟙 _)).hom (1 : ℤ) = 1
    rw [show p (𝟙 _) = 𝟙 _ from S.map_injective (by rw [hp]; simp)]
    rfl

end InfinityCat

end
