/-
The laws of the identifications of sections on disjoint unions with tensor products.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Union.AssocImage
import Canon.Lemmas.FurtherProofs.LevelVacua.Union.Natural

/-!
# The laws of sections on disjoint unions

Identifications of the sections on disjoint unions with tensors of sections, by products, commute
with disjoint unions of morphisms and with the morphisms which move the brackets.

## Main results

* `LevelVacua.labeledProduct_apply_of_isSectionProduct`: they invert products.
* `LevelVacua.map_unionEquiv`: they are natural.
* `LevelVacua.assoc_unionEquiv`: they are associative.
-/

open BordismB BordismB.MarkedSurface CFT FarTopology.ConformalBlocks
open scoped TensorProduct

noncomputable section

namespace LevelVacua

variable {D : LevelData}

/-- An identification by products is inverse to the product. -/
theorem labeledProduct_apply_of_isSectionProduct {X Y : Labeled D.Label}
    {P : sectionSpace (X.sum Y) ≃ₗ[ℂ] sectionSpace X ⊗[ℂ] sectionSpace Y}
    (hP : ∀ Ψ, IsSectionProduct (P Ψ) Ψ) (Ψ : sectionSpace (X.sum Y)) :
    labeledProduct X Y (P Ψ) = Ψ :=
  (isSectionProduct_sectionProduct (P Ψ)).unique (hP Ψ)

/-- An identification by products carries the product of a tensor to it. -/
theorem apply_labeledProduct_of_isSectionProduct {X Y : Labeled D.Label}
    {P : sectionSpace (X.sum Y) ≃ₗ[ℂ] sectionSpace X ⊗[ℂ] sectionSpace Y}
    (hP : ∀ Ψ, IsSectionProduct (P Ψ) Ψ) (t : sectionSpace X ⊗[ℂ] sectionSpace Y) :
    P (labeledProduct X Y t) = t := by
  obtain ⟨Ψ, rfl⟩ := P.surjective t
  rw [labeledProduct_apply_of_isSectionProduct hP]

variable (P : ∀ X Y : Labeled D.Label,
  sectionSpace (X.sum Y) ≃ₗ[ℂ] sectionSpace X ⊗[ℂ] sectionSpace Y)
  (hP : ∀ X Y Ψ, IsSectionProduct (P X Y Ψ) Ψ)

include hP in
/-- **Identifications by products are natural** in morphisms of the two summands. -/
theorem map_unionEquiv {X X' Y Y' : Labeled D.Label} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : X.sum Y ⟶ X'.sum Y') (hh : h.toMorphism = Morphism.sum f.toMorphism g.toMorphism)
    (F : sectionSpace X →ₗ[ℂ] sectionSpace X') (G : sectionSpace Y →ₗ[ℂ] sectionSpace Y')
    (hF : ∀ Φ, IsSectionImage f Φ (F Φ)) (hG : ∀ Φ, IsSectionImage g Φ (G Φ))
    (Φ : sectionSpace (X.sum Y)) (Ψ : sectionSpace (X'.sum Y')) (hΨ : IsSectionImage h Φ Ψ) :
    P X' Y' Ψ = TensorProduct.map F G (P X Y Φ) := by
  have hΨ' : IsSectionImage h (labeledProduct X Y (P X Y Φ)) Ψ :=
    (labeledProduct_apply_of_isSectionProduct (hP X Y) Φ).symm ▸ hΨ
  exact (congrArg (P X' Y') (labeledProduct_map hh hF hG hΨ')).trans
    (apply_labeledProduct_of_isSectionProduct (hP X' Y') _)

include hP in
/-- **Identifications by products are associative.** -/
theorem assoc_unionEquiv (X Y Z : Labeled D.Label) (Φ : sectionSpace ((X.sum Y).sum Z))
    (Ψ : sectionSpace (X.sum (Y.sum Z))) (hΨ : IsSectionImage (Labeled.sumAssoc X Y Z) Φ Ψ) :
    TensorProduct.assoc ℂ (sectionSpace X) (sectionSpace Y) (sectionSpace Z)
    (TensorProduct.map (P X Y).toLinearMap LinearMap.id (P (X.sum Y) Z Φ)) = TensorProduct.map
    LinearMap.id (P Y Z).toLinearMap (P X (Y.sum Z) Ψ) := by
  have h₁ : ∀ w : sectionSpace (X.sum Y) ⊗[ℂ] sectionSpace Z,
      TensorProduct.map (labeledProduct X Y) LinearMap.id
        (TensorProduct.map (P X Y).toLinearMap LinearMap.id w) = w := fun w => by
    rw [TensorProduct.map_map, LinearMap.id_comp,
      show labeledProduct X Y ∘ₗ (P X Y).toLinearMap = LinearMap.id from
        LinearMap.ext (labeledProduct_apply_of_isSectionProduct (hP X Y)),
      TensorProduct.map_id, LinearMap.id_apply]
  have h₂ : ∀ w : sectionSpace X ⊗[ℂ] (sectionSpace Y ⊗[ℂ] sectionSpace Z),
      TensorProduct.map LinearMap.id (P Y Z).toLinearMap
        (TensorProduct.map LinearMap.id (labeledProduct Y Z) w) = w := fun w => by
    rw [TensorProduct.map_map, LinearMap.id_comp,
      show (P Y Z).toLinearMap ∘ₗ labeledProduct Y Z = LinearMap.id from
        LinearMap.ext (apply_labeledProduct_of_isSectionProduct (hP Y Z)),
      TensorProduct.map_id, LinearMap.id_apply]
  have hΦ := (congrArg (labeledProduct (X.sum Y) Z) (h₁ _)).trans
    (labeledProduct_apply_of_isSectionProduct (hP (X.sum Y) Z) Φ)
  have hΞ := labeledProduct_sumAssoc _ (hΦ.symm ▸ hΨ)
  exact ((congrArg (TensorProduct.map LinearMap.id (P Y Z).toLinearMap)
    ((congrArg (P X (Y.sum Z)) hΞ).trans
      (apply_labeledProduct_of_isSectionProduct (hP _ _) _))).trans (h₂ _)).symm

end LevelVacua

end
