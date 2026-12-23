/-
Conjugation by the component of a pseudonatural equivalence on endomorphism categories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.EndUnit

/-!
# Conjugating endomorphisms by a component of a pseudonatural equivalence

Let `F : B ⥤ᵖ B`, let `e : a ≌ F a` and let `F f ≫ e⁻¹ ≅ e⁻¹ ≫ f` be isomorphisms that are
natural in the endomorphism `f` of `a` and compatible with composition, as the naturality
squares of a transformation from `F` to the identity are. Then `f ↦ e ≫ F f ≫ e⁻¹` is
monoidally isomorphic to the identity.

## Main results

* `HigherFusion.Conjugation.compareIso`: the isomorphism `e ≫ F f ≫ e⁻¹ ≅ f`.
* `HigherFusion.Conjugation.reindexSquare`: squares on an isomorphic 1-morphism.
* `HigherFusion.Conjugation.compareIso_naturality`, `HigherFusion.Conjugation.compareIso_comp`:
  it is natural and monoidal.
-/

universe w v u

open CategoryTheory Bicategory

namespace HigherFusion.Conjugation

variable {B : Type u} [Bicategory.{w, v} B] (F : B ⥤ᵖ B) {a : B}
  (e : Bicategory.Equivalence a (F.obj a))
  (ν : ∀ f : a ⟶ a, F.map f ≫ e.inv ≅ e.inv ≫ f)

/-- The comparison `e ≫ F f ≫ e⁻¹ ≅ f`: the square at `f`, then the unit of `e`. -/
def compareIso (f : a ⟶ a) : e.hom ≫ F.map f ≫ e.inv ≅ f :=
  whiskerLeftIso e.hom (ν f) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso e.unit.symm f ≪≫ λ_ f

/-- The comparison is natural when the squares are. -/
theorem compareIso_naturality
    (hν : ∀ {f f' : a ⟶ a} (η : f ⟶ f'),
      F.map₂ η ▷ e.inv ≫ (ν f').hom = (ν f).hom ≫ e.inv ◁ η)
    {f f' : a ⟶ a} (η : f ⟶ f') :
    e.hom ◁ F.map₂ η ▷ e.inv ≫ (compareIso F e ν f').hom = (compareIso F e ν f).hom ≫ η := by
  simp only [compareIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc]
  calc _ = 𝟙 _ ⊗≫ e.hom ◁ (F.map₂ η ▷ e.inv ≫ (ν f').hom) ⊗≫
        e.unit.inv ▷ f' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ (ν f).hom ⊗≫ ((e.hom ≫ e.inv) ◁ η ≫ e.unit.inv ▷ f') ⊗≫ 𝟙 _ := by
      rw [hν]
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

/-- Contracting two conjugated composites and pasting their squares is the horizontal composite
of the two comparisons. -/
theorem contract_squares {b : B} (e : Bicategory.Equivalence a b) {x y : b ⟶ b} {f g : a ⟶ a}
    (σ : x ≫ e.inv ≅ e.inv ≫ f) (τ : y ≫ e.inv ≅ e.inv ≫ g) :
    (e.endFunctorCompIso x y).hom ≫ e.hom ◁ ((α_ _ _ _).hom ≫ x ◁ τ.hom ≫ (α_ _ _ _).inv ≫
          σ.hom ▷ g ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ e.unit.inv ▷ (f ≫ g) ≫ (λ_ _).hom =
      ((e.hom ◁ σ.hom ≫ (α_ _ _ _).inv ≫ e.unit.inv ▷ f ≫ (λ_ f).hom) ▷
          (e.hom ≫ y ≫ e.inv)) ≫
        f ◁ (e.hom ◁ τ.hom ≫ (α_ _ _ _).inv ≫ e.unit.inv ▷ g ≫ (λ_ g).hom) := by
  have ht : 𝟙 ((e.inv ≫ e.hom) ≫ e.inv) ⊗≫ e.counit.hom ▷ e.inv ⊗≫ 𝟙 e.inv =
      𝟙 ((e.inv ≫ e.hom) ≫ e.inv) ⊗≫ e.inv ◁ e.unit.inv ⊗≫ 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ (e.inv ◁ (e.unit.inv ≫ e.unit.hom)) ⊗≫ e.counit.hom ▷ e.inv ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id]
          bicategory
      _ = 𝟙 _ ⊗≫ e.inv ◁ e.unit.inv ⊗≫ rightZigzag e.unit.hom e.counit.hom ⊗≫ 𝟙 _ := by
          simp only [rightZigzag]
          bicategory
      _ = _ := by
          rw [e.right_triangle_hom]
          bicategory
  simp only [Equivalence.endFunctorCompIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ e.hom ◁ x ◁ (e.counit.hom ▷ (y ≫ e.inv) ≫ 𝟙 _ ◁ τ.hom) ⊗≫
        e.hom ◁ σ.hom ▷ g ⊗≫ e.unit.inv ▷ (f ≫ g) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ x ◁ ((e.inv ≫ e.hom) ◁ τ.hom) ⊗≫
        e.hom ◁ x ◁ (𝟙 ((e.inv ≫ e.hom) ≫ e.inv) ⊗≫ e.counit.hom ▷ e.inv ⊗≫ 𝟙 e.inv) ▷ g ⊗≫
        e.hom ◁ σ.hom ▷ g ⊗≫ e.unit.inv ▷ (f ≫ g) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ x ◁ ((e.inv ≫ e.hom) ◁ τ.hom) ⊗≫
        e.hom ◁ ((x ≫ e.inv) ◁ e.unit.inv ≫ σ.hom ▷ 𝟙 a) ▷ g ⊗≫
        e.unit.inv ▷ (f ≫ g) ⊗≫ 𝟙 _ := by
        rw [ht]
        bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ ((x ≫ e.inv) ◁ (e.hom ◁ τ.hom) ≫
          σ.hom ▷ (e.hom ≫ e.inv ≫ g)) ⊗≫
        ((e.hom ≫ e.inv) ◁ f ◁ e.unit.inv ≫ e.unit.inv ▷ (f ≫ 𝟙 a)) ▷ g ⊗≫ 𝟙 _ := by
        rw [whisker_exchange σ.hom e.unit.inv]
        bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ σ.hom ▷ (e.hom ≫ y ≫ e.inv) ⊗≫
        ((e.hom ≫ e.inv) ◁ (f ◁ (e.hom ◁ τ.hom)) ≫
          e.unit.inv ▷ (f ≫ e.hom ≫ e.inv ≫ g)) ⊗≫
        f ◁ e.unit.inv ▷ g ⊗≫ 𝟙 _ := by
        rw [whisker_exchange σ.hom, whisker_exchange e.unit.inv]
        bicategory
    _ = _ := by
        rw [whisker_exchange e.unit.inv]
        bicategory

/-- The comparison is monoidal when the squares are compatible with composition. -/
theorem compareIso_comp
    (hν : ∀ f g : a ⟶ a, (ν (f ≫ g)).hom =
      (F.mapComp f g).hom ▷ e.inv ≫ (α_ _ _ _).hom ≫ F.map f ◁ (ν g).hom ≫
        (α_ _ _ _).inv ≫ (ν f).hom ▷ g ≫ (α_ _ _ _).hom)
    (f g : a ⟶ a) :
    (e.endFunctorCompIso (F.map f) (F.map g)).hom ≫ e.hom ◁ (F.mapComp f g).inv ▷ e.inv ≫
        (compareIso F e ν (f ≫ g)).hom =
      (compareIso F e ν f).hom ▷ (e.hom ≫ F.map g ≫ e.inv) ≫
        f ◁ (compareIso F e ν g).hom := by
  simp only [compareIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [← contract_squares e (ν f) (ν g), hν, ← Bicategory.whiskerLeft_comp_assoc,
    ← Bicategory.comp_whiskerRight_assoc, Iso.inv_hom_id, Bicategory.id_whiskerRight,
    Category.id_comp]

/-- Squares on `l` read on an isomorphic 1-morphism `r`. -/
def reindexSquare {l r : F.obj a ⟶ a} (θ : l ≅ r) (φ : ∀ f : a ⟶ a, F.map f ≫ l ≅ l ≫ f)
    (f : a ⟶ a) : F.map f ≫ r ≅ r ≫ f :=
  whiskerLeftIso _ θ.symm ≪≫ φ f ≪≫ whiskerRightIso θ f

/-- Reindexed squares are natural. -/
theorem reindexSquare_naturality {l r : F.obj a ⟶ a} (θ : l ≅ r)
    (φ : ∀ f : a ⟶ a, F.map f ≫ l ≅ l ≫ f)
    (hφ : ∀ {f f' : a ⟶ a} (η : f ⟶ f'), F.map₂ η ▷ l ≫ (φ f').hom = (φ f).hom ≫ l ◁ η)
    {f f' : a ⟶ a} (η : f ⟶ f') :
    F.map₂ η ▷ r ≫ (reindexSquare F θ φ f').hom = (reindexSquare F θ φ f).hom ≫ r ◁ η := by
  simp only [reindexSquare, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Category.assoc]
  rw [← whisker_exchange_assoc, reassoc_of% hφ, whisker_exchange θ.hom η]

/-- Reindexed squares are compatible with composition. -/
theorem reindexSquare_comp {l r : F.obj a ⟶ a} (θ : l ≅ r)
    (φ : ∀ f : a ⟶ a, F.map f ≫ l ≅ l ≫ f)
    (hφ : ∀ f g : a ⟶ a, (φ (f ≫ g)).hom =
      (F.mapComp f g).hom ▷ l ≫ (α_ _ _ _).hom ≫ F.map f ◁ (φ g).hom ≫
        (α_ _ _ _).inv ≫ (φ f).hom ▷ g ≫ (α_ _ _ _).hom)
    (f g : a ⟶ a) :
    (reindexSquare F θ φ (f ≫ g)).hom =
      (F.mapComp f g).hom ▷ r ≫ (α_ _ _ _).hom ≫ F.map f ◁ (reindexSquare F θ φ g).hom ≫
        (α_ _ _ _).inv ≫ (reindexSquare F θ φ f).hom ▷ g ≫ (α_ _ _ _).hom := by
  simp only [reindexSquare, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    hφ]
  calc _ = 𝟙 _ ⊗≫ (F.map (f ≫ g) ◁ θ.inv ≫ (F.mapComp f g).hom ▷ l) ⊗≫
        F.map f ◁ (φ g).hom ⊗≫ (φ f).hom ▷ g ⊗≫ θ.hom ▷ (f ≫ g) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (F.mapComp f g).hom ▷ r ⊗≫ F.map f ◁ F.map g ◁ θ.inv ⊗≫
        F.map f ◁ (φ g).hom ⊗≫ F.map f ◁ (θ.hom ≫ θ.inv) ▷ g ⊗≫
        (φ f).hom ▷ g ⊗≫ θ.hom ▷ (f ≫ g) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, Iso.hom_inv_id]
        bicategory
    _ = _ := by bicategory

end HigherFusion.Conjugation
