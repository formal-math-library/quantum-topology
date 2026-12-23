/-
Connected fusion 2-categories with given endomorphisms of the unit.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.EndofunctorModel

/-!
# Braided fusion categories as endomorphisms of a unit

Every small braided fusion category is that of the endomorphisms of the unit of a connected fusion
2-category.

* `FurtherProofs.EmergentFermions.exists_connected_of_isFusion`.
-/

universe w w' w₁ w₂ v₁ v₂ u₁ u₂ v u

open CategoryTheory Bicategory MonoidalCategory HigherFusion HigherFusion.Reduction
open FarTopology.Fusion FurtherTheory ModuleTwoCategory TensorCat Functor.LaxMonoidal
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopIsMultifusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (B : Type w) [Category.{w} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B] [TensorCat.IsFusion k B]

/-- **Every small braided fusion category is the endomorphisms of the unit of a connected fusion
2-category.** -/
theorem exists_connected_of_isFusion :
    ∃ (C : Type (w + 1)) (_ : Bicategory.{w, w} C) (_ : ∀ a b : C, Preadditive (a ⟶ b))
      (_ : ∀ a b : C, Linear k (a ⟶ b)) (MC : MonoidalBicategory C),
      IsFusionTwoCategory k MC ∧
      (∀ X : C, ¬ Limits.IsZero (𝟙 X) → ∃ f : MC.tensorUnit.unit ⟶ X, ¬ Limits.IsZero f) ∧
      ∃ (Φ : B ⥤ EndMonoidal MC.tensorUnit.unit) (_ : Φ.Monoidal),
        Φ.IsEquivalence ∧ IsTensorFunctor k Φ ∧
        ∀ (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
          (X Y : B), μ Φ X Y ≫ Φ.map (β_ X Y).hom =
            (MC.tensorUnit.endSwap θ (Φ.obj X) (Φ.obj Y)).hom ≫ μ Φ Y X := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := B)
  have := IsMultitensor.monoidalLinear (k := k) (C := B)
  have := TensorCat.IsLocallyFinite.isIdempotentComplete k B
  obtain ⟨Pr⟩ := TensorCat.Suspension.nonempty_products.{w, w, w} k B
  obtain ⟨-, K, i₀, -, -, -, -, h⟩ := exists_suspension_data k B Pr
  have := h.isLinear.toLocallyLinear
  refine ⟨_, inferInstance, inferInstance, inferInstance, Pr.monoidalBicategory, h,
    exists_hom_products Pr, ?_⟩
  obtain ⟨i, hi⟩ := exists_monoidal_unitEndFunctor K
  let o := MonoidalSingleObj.star B
  have := Suspension.inclusion_mapFunctor_isEquivalence k B o o
  have hE := isEquivalence_mapFunctor_of_equivalence i₀ o o
  have hΦ := isEquivalence_unitEndFunctor K hE
  have hk : (unitEndFunctor K).Linear k :=
    linear_unitEndFunctor K (Bicategory.Equivalence.id _) fun t c => by
      exact (map₂_eq_smul_of_equivalence i₀
        (inclusion_map₂_smul k c t))
  have := IsLocallyFinite.hasFiniteBiproducts k B
  have := Limits.hasBinaryBiproducts_of_finite_biproducts B
  have := Limits.preservesBinaryBiproducts_of_preservesBinaryProducts (unitEndFunctor K)
  have ha : (unitEndFunctor K).Additive := Functor.additive_of_preservesBinaryBiproducts _
  exact ⟨unitEndFunctor K, i, hΦ, @IsTensorFunctor.of_isEquivalence _ _ _ _ _ _ _ _ _ _ _ _
    (unitEndFunctor K) i ha hk hΦ, hi⟩

end FurtherProofs.EmergentFermions
