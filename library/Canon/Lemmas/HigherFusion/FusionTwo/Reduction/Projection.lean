/-
The projection onto compatible 1-morphisms.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Retraction

/-!
# Projecting onto compatible 1-morphisms

For augmented algebras on two objects, the target algebra being separable, a Casimir element
gives every 1-morphism with a monadic square an endomorphism whose image is compatible.

## Main definitions and results

* `HigherFusion.Reduction.IsCasimir`: Casimir elements of a monad.
* `HigherFusion.Reduction.projection`: the endomorphism.
* `HigherFusion.Reduction.sides_projection`: the two sides of compatibility agree after it.
* `HigherFusion.Reduction.Compat.of_image`: its image is compatible.
* `HigherFusion.Reduction.projection_detected`: it is detected on free augmentations.
-/

universe w v u

open CategoryTheory Bicategory

namespace HigherFusion.Reduction

variable {D : Type u} [Bicategory.{w, v} D]

/-- An element commuting with a monad whose product is the unit. -/
structure IsCasimir {X : D} {t : X ⟶ X} (μ : t ≫ t ⟶ t) (η : 𝟙 X ⟶ t) (c : 𝟙 X ⟶ t ≫ t) :
    Prop where
  /-- The two products with a further factor agree. -/
  comm : (ρ_ t).inv ≫ t ◁ c ≫ (α_ t t t).inv ≫ μ ▷ t =
    (λ_ t).inv ≫ c ▷ t ≫ (α_ t t t).hom ≫ t ◁ μ
  /-- The product is the unit. -/
  mul : c ≫ μ = η

variable {Z W : D} {tZ : Z ⟶ Z} {tW : W ⟶ W} {εZ : tZ ⟶ 𝟙 Z} {εW : tW ⟶ 𝟙 W}
  {G : Z ⟶ W} (σ : G ≫ tW ≅ tZ ≫ G)

/-- The action on a 1-morphism through the augmentation of its source. -/
def leftAct (εZ : tZ ⟶ 𝟙 Z) : G ≫ tW ⟶ G :=
  σ.hom ≫ εZ ▷ G ≫ (λ_ G).hom

/-- The action through the source is associative. -/
theorem leftAct_mul {μZ : tZ ≫ tZ ⟶ tZ} {ηZ : 𝟙 Z ⟶ tZ} {μW : tW ≫ tW ⟶ tW} {ηW : 𝟙 W ⟶ tW}
    (hZ : IsAlgebra μZ ηZ εZ) (hσ : IsMonadNatural μZ ηZ μW ηW σ) :
    leftAct σ εZ ▷ tW ≫ leftAct σ εZ = (α_ _ _ _).hom ≫ G ◁ μW ≫ leftAct σ εZ := by
  unfold leftAct
  rw [reassoc_of% hσ.mul, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, hZ.mul]
  calc _ = 𝟙 _ ⊗≫ σ.hom ▷ tW ⊗≫ (εZ ▷ (G ≫ tW) ≫ 𝟙 Z ◁ σ.hom) ⊗≫ εZ ▷ G ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ σ.hom ▷ tW ⊗≫ tZ ◁ σ.hom ⊗≫ (εZ ▷ (tZ ≫ G) ≫ 𝟙 Z ◁ (εZ ▷ G)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The endomorphism of `G` made of a Casimir element, the source acting on its first factor and
the target on its second. -/
def projection (εZ : tZ ⟶ 𝟙 Z) (εW : tW ⟶ 𝟙 W) (c : 𝟙 W ⟶ tW ≫ tW) : G ⟶ G :=
  (ρ_ G).inv ≫ G ◁ c ≫ (α_ _ _ _).inv ≫ leftAct σ εZ ▷ tW ≫ G ◁ εW ≫ (ρ_ G).hom

/-- The two sides of compatibility agree after the projection. -/
theorem sides_projection {μZ : tZ ≫ tZ ⟶ tZ} {ηZ : 𝟙 Z ⟶ tZ} {μW : tW ≫ tW ⟶ tW}
    {ηW : 𝟙 W ⟶ tW} {c : 𝟙 W ⟶ tW ≫ tW} (hZ : IsAlgebra μZ ηZ εZ) (hW : IsAlgebra μW ηW εW)
    (hσ : IsMonadNatural μZ ηZ μW ηW σ) (hc : IsCasimir μW ηW c) :
    (G ◁ εW ≫ (ρ_ G).hom) ≫ projection σ εZ εW c = leftAct σ εZ ≫ projection σ εZ εW c := by
  have h := leftAct_mul σ hZ hσ
  unfold projection
  generalize leftAct σ εZ = a at h ⊢
  calc _ = 𝟙 _ ⊗≫ G ◁ (tW ◁ 𝟙 (𝟙 W) ≫ εW ▷ 𝟙 W ≫ 𝟙 W ◁ c) ⊗≫ a ▷ tW ⊗≫ G ◁ εW ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ G ◁ (c ▷ tW) ⊗≫ ((G ≫ tW) ◁ (tW ◁ εW ≫ (ρ_ tW).hom) ≫ a ▷ tW) ⊗≫
        G ◁ εW ⊗≫ 𝟙 _ := by
        rw [Bicategory.whiskerLeft_id, Category.id_comp, ← whisker_exchange]
        have h₁ : 𝟙 tW ⊗≫ (tW ◁ c ≫ εW ▷ (tW ≫ tW)) ⊗≫ 𝟙 (tW ≫ tW) =
            𝟙 tW ⊗≫ (c ▷ tW ≫ (tW ≫ tW) ◁ εW) ⊗≫ 𝟙 (tW ≫ tW) := by
          rw [whisker_exchange, ← whisker_exchange (η := c)]
          bicategory
        calc _ = 𝟙 (G ≫ tW) ⊗≫ G ◁ (𝟙 tW ⊗≫ (tW ◁ c ≫ εW ▷ (tW ≫ tW)) ⊗≫ 𝟙 (tW ≫ tW)) ⊗≫
              a ▷ tW ⊗≫ G ◁ εW ⊗≫ 𝟙 G := by bicategory
          _ = _ := by rw [h₁]; bicategory
    _ = 𝟙 _ ⊗≫ G ◁ (c ▷ tW) ⊗≫ a ▷ (tW ≫ tW) ⊗≫
        G ◁ (tW ◁ εW ≫ (ρ_ tW).hom ≫ εW) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ G ◁ (c ▷ tW) ⊗≫ (a ▷ (tW ≫ tW) ≫ G ◁ μW) ⊗≫ G ◁ εW ⊗≫ 𝟙 _ := by
        rw [← hW.mul]; bicategory
    _ = 𝟙 _ ⊗≫ G ◁ ((λ_ tW).inv ≫ c ▷ tW ≫ (α_ _ _ _).hom ≫ tW ◁ μW) ⊗≫ a ▷ tW ⊗≫
        G ◁ εW ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (G ≫ tW) ◁ c ⊗≫ ((α_ _ _ _).hom ≫ G ◁ μW ≫ a) ▷ tW ⊗≫ G ◁ εW ⊗≫ 𝟙 _ := by
        rw [← hc.comm]; bicategory
    _ = 𝟙 _ ⊗≫ ((G ≫ tW) ◁ c ≫ a ▷ (tW ≫ tW)) ⊗≫ a ▷ tW ⊗≫ G ◁ εW ⊗≫ 𝟙 _ := by
        rw [← h]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A retract of `G` onto which the projection retracts is compatible. -/
theorem Compat.of_image {μZ : tZ ≫ tZ ⟶ tZ} {ηZ : 𝟙 Z ⟶ tZ} {μW : tW ≫ tW ⟶ tW}
    {ηW : 𝟙 W ⟶ tW} {c : 𝟙 W ⟶ tW ≫ tW} (hZ : IsAlgebra μZ ηZ εZ) (hW : IsAlgebra μW ηW εW)
    (hσ : IsMonadNatural μZ ηZ μW ηW σ) (hc : IsCasimir μW ηW c) {H : Z ⟶ W}
    {τ : H ≫ tW ≅ tZ ≫ H} (i : H ⟶ G) (p : G ⟶ H) (hip : i ≫ p = 𝟙 H)
    (hpi : p ≫ i = projection σ εZ εW c) (hi : IsNatural τ σ i) : Compat εZ εW τ := by
  have hp : projection σ εZ εW c ≫ p = p := by rw [← hpi, Category.assoc, hip, Category.comp_id]
  obtain ⟨h₁, h₂⟩ := hi.sides (εX := εZ) (εY := εW)
  have h := congrArg (i ▷ tW ≫ · ≫ p) (sides_projection σ hZ hW hσ hc)
  simp only [leftAct, Category.assoc, hp] at h
  have h₁' := congrArg (· ≫ p) h₁
  have h₂' := congrArg (· ≫ p) h₂
  simp only [Category.assoc, hip, Category.comp_id] at h₁' h₂'
  exact h₁'.trans (h.trans h₂'.symm)

/-- On a free augmentation the projection is seen by the unit. -/
theorem projection_detected {μW : tW ≫ tW ⟶ tW}
    {ηW : 𝟙 W ⟶ tW} {c : 𝟙 W ⟶ tW ≫ tW} (hW : IsAlgebra μW ηW εW) (hc : IsCasimir μW ηW c)
    {F : W ⟶ Z} (e : F ≫ G ≅ tW)
    (he : (α_ F G tW).hom ≫ F ◁ leftAct σ εZ ≫ e.hom = e.hom ▷ tW ≫ μW) :
    ηW ≫ e.inv ≫ F ◁ projection σ εZ εW c ≫ e.hom ≫ εW = 𝟙 _ := by
  have key : F ◁ projection σ εZ εW c ≫ e.hom ≫ εW = e.hom ≫ εW := by
    unfold projection
    generalize leftAct σ εZ = a at he ⊢
    calc _ = 𝟙 _ ⊗≫ (F ≫ G) ◁ c ⊗≫ ((α_ F G tW).hom ≫ F ◁ a) ▷ tW ⊗≫
          ((F ≫ G) ◁ εW ≫ e.hom ▷ 𝟙 W) ⊗≫ εW := by bicategory
      _ = 𝟙 _ ⊗≫ (F ≫ G) ◁ c ⊗≫ ((α_ F G tW).hom ≫ F ◁ a ≫ e.hom) ▷ tW ⊗≫
          tW ◁ εW ⊗≫ εW := by rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ ((F ≫ G) ◁ c ≫ e.hom ▷ (tW ≫ tW)) ⊗≫ μW ▷ tW ⊗≫
          tW ◁ εW ⊗≫ εW := by rw [he]; bicategory
      _ = 𝟙 _ ⊗≫ e.hom ⊗≫ tW ◁ c ⊗≫ (μW ▷ tW ≫ tW ◁ εW) ⊗≫ εW ⊗≫ 𝟙 _ := by
          rw [whisker_exchange (η := e.hom)]; bicategory
      _ = 𝟙 _ ⊗≫ e.hom ⊗≫ tW ◁ c ⊗≫ ((tW ≫ tW) ◁ εW ≫ μW ▷ 𝟙 W) ⊗≫ εW ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ e.hom ⊗≫ tW ◁ (c ≫ tW ◁ εW ≫ (ρ_ tW).hom) ⊗≫ (μW ≫ εW) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ e.hom ⊗≫ tW ◁ ((c ≫ μW) ≫ εW) ⊗≫ εW ⊗≫ 𝟙 _ := by
          rw [Category.assoc c μW, hW.mul]; bicategory
      _ = _ := by rw [hc.mul, hW.one]; bicategory
  rw [key, Iso.inv_hom_id_assoc, hW.one]

end HigherFusion.Reduction
