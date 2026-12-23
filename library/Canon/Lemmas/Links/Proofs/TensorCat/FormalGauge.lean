import Canon.Lemmas.SharedLemmasB.FormalGauge

/-!
# Gauges and equivalent formal deformations

A formal gauge of a preadditive monoidal category `C` is a family `μ` of automorphisms of the tensor
products in the formal extension of `C`, with an automorphism `ε` of the unit object. It carries a
formal deformation `D` to `D'` when `(μ, ε)` makes the identity functor monoidal from `D` to `D'`.
Two deformations are equivalent when such a pair exists, so they are equivalent exactly when a gauge
carries one to the other, and the gauges that do so are all the monoidal structures on the identity
functor that the definition of an equivalence allows.

## Main results

* `Published.Links.FormalGauge.isEquivalent_iff_exists_carries`: equivalence is the existence of a
  gauge.
* `Published.Links.FormalGauge.exists_carries_iff`: which pairs `(μ, ε)` are the gauges that carry
  `D` to `D'`.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.FormalExt

namespace Published.Links.FormalGauge

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  (D D' : FormalDeformation C)

/-- **Equivalences of deformations are gauges.** Two formal deformations are equivalent in the sense
of `TensorCat.FormalDeformation.IsEquivalent` exactly when some formal gauge carries the first to
the second in the sense of `TensorCat.FormalGauge.Carries`. -/
theorem isEquivalent_iff_exists_carries :
    D.IsEquivalent D' ↔ ∃ G : FormalGauge C, G.Carries D D' :=
  SharedLemmasB.isEquivalent_iff_exists_carries

/-- A pair `(μ, ε)` is a gauge that carries `D` to `D'`, in the sense of
`TensorCat.FormalGauge.Carries`, exactly when it meets the conditions that
`TensorCat.FormalDeformation.IsEquivalent` puts on a pair: the constant terms are identities, `μ` is
natural, and `(μ, ε)` is compatible with the associators and the unitors of `D` and `D'`. -/
theorem exists_carries_iff (μ : ∀ X Y : C, of (X ⊗ Y) ≅ of (X ⊗ Y)) (ε : of (𝟙_ C) ≅ of (𝟙_ C)) :
    (∃ G : FormalGauge C, G.μ = μ ∧ G.ε = ε ∧ G.Carries D D') ↔
      (∀ X Y : C, (μ X Y).hom 0 = 𝟙 (X ⊗ Y)) ∧ ε.hom 0 = 𝟙 (𝟙_ C) ∧
      (∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
        const (f ⊗ₘ g) ≫ (μ Y₁ Y₂).hom = (μ X₁ X₂).hom ≫ const (f ⊗ₘ g)) ∧
      (∀ X Y Z : C,
        FormalExt.whiskerRight (μ X Y).hom Z ≫ (μ (X ⊗ Y) Z).hom ≫ (D.assoc X Y Z).hom =
          (D'.assoc X Y Z).hom ≫ FormalExt.whiskerLeft X (μ Y Z).hom ≫ (μ X (Y ⊗ Z)).hom) ∧
      (∀ X : C, (D'.leftUnitor X).hom =
        FormalExt.whiskerRight ε.hom X ≫ (μ (𝟙_ C) X).hom ≫ (D.leftUnitor X).hom) ∧
      (∀ X : C, (D'.rightUnitor X).hom =
        FormalExt.whiskerLeft X ε.hom ≫ (μ X (𝟙_ C)).hom ≫ (D.rightUnitor X).hom) := by
  constructor
  · rintro ⟨G, rfl, rfl, h⟩
    refine ⟨G.μ_zero, G.ε_zero, G.μ_naturality, fun X Y Z => ?_, h.leftUnitor, h.rightUnitor⟩
    have := h.assoc X Y Z
    rwa [TensorCat.FormalGauge.left_hom, TensorCat.FormalGauge.right_hom, Category.assoc] at this
  · rintro ⟨hμ, hε, hn, ha, hl, hr⟩
    refine ⟨⟨μ, ε, hμ, hε, hn⟩, rfl, rfl, fun X Y Z => ?_, hl, hr⟩
    rw [TensorCat.FormalGauge.left_hom, TensorCat.FormalGauge.right_hom, Category.assoc]
    exact ha X Y Z

end Published.Links.FormalGauge
