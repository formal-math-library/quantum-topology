/-
The categories of matched retracts.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.MatchedRetract

/-!
# The categories of matched retracts

A 2-morphism of matched retracts is determined by its first side, which is arbitrary. So the
pseudofunctor to the first target is an equivalence on the categories of 1-morphisms when every
1-morphism is a retract of an image. It carries the linear structure of that target, and the
pseudofunctor to the second is linear with the comparison.

## Main results

* `FurtherProofs.EmergentFermions.Matched.cellEquiv`: the 2-morphisms.
* `FurtherProofs.EmergentFermions.Matched.isEquivalence_source`: the equivalence.
* `FurtherProofs.EmergentFermions.Matched.source_locallyLinear`,
  `FurtherProofs.EmergentFermions.Matched.target_locallyLinear`: linearity.
-/

universe w w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory

noncomputable section

namespace FurtherProofs.EmergentFermions.Matched

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {H : A ⥤ᵖ M} {K : A ⥤ᵖ D} {β : ImageComparison H K}

/-- The second side of a 2-morphism. -/
def imageOf {a b : Matched β} (f g : a ⟶ b) (φ : Hom.map f ⟶ Hom.map g) :
    Hom.image f ⟶ Hom.image g :=
  (Hom.retract' f).i ≫ β.equiv _ _ (stretch (Hom.retract f) (Hom.retract g) φ) ≫
    (Hom.retract' g).r

theorem stretch_imageOf {a b : Matched β} (f g : a ⟶ b) (φ : Hom.map f ⟶ Hom.map g) :
    β.equiv _ _ (stretch (Hom.retract f) (Hom.retract g) φ) =
      stretch (Hom.retract' f) (Hom.retract' g) (imageOf f g φ) := by
  have h : stretch (Hom.retract' f) (Hom.retract' g) (imageOf f g φ) =
      stretch (Hom.retract' f) (Hom.retract' f) (𝟙 _) ≫
        β.equiv _ _ (stretch (Hom.retract f) (Hom.retract g) φ) ≫
          stretch (Hom.retract' g) (Hom.retract' g) (𝟙 _) := by
    simp [stretch, imageOf]
  rw [h, ← Hom.comm f, ← Hom.comm g, ← β.comp, ← β.comp]
  simp

theorem imageOf_map {a b : Matched β} {f g : a ⟶ b} (s : f ⟶ g) :
    imageOf f g (Cell.map s) = Cell.image s := by
  rw [imageOf, Cell.comm s]
  simp [stretch]

/-- A 2-morphism is determined by its first side. -/
@[simps apply]
def cellEquiv {a b : Matched β} (f g : a ⟶ b) : (f ⟶ g) ≃ (Hom.map f ⟶ Hom.map g) where
  toFun s := Cell.map s
  invFun φ := ⟨φ, imageOf f g φ, stretch_imageOf f g φ⟩
  left_inv s := Cell.ext rfl (imageOf_map s)
  right_inv _ := rfl

/-- Where every 1-morphism is a retract of an image, the first side is an equivalence on the
categories of 1-morphisms. -/
theorem isEquivalence_source (hD : ∀ a b : D, IsIdempotentComplete (a ⟶ b))
    (h : ∀ {a b : A} (x : H.obj a ⟶ H.obj b), ∃ f : a ⟶ b, Nonempty (Retract x (H.map f)))
    (a b : Matched β) : ((source β).mapFunctor a b).IsEquivalence where
  faithful := ⟨fun {f g} _ _ e => (cellEquiv f g).injective e⟩
  full := ⟨fun {f g} φ => ⟨(cellEquiv f g).symm φ, rfl⟩⟩
  essSurj := ⟨fun x => by
    obtain ⟨f, ⟨p⟩⟩ := h x
    obtain ⟨y, i, r, h₁, h₂⟩ := (hD _ _).idempotents_split (K.map f)
      (β.equiv f f (stretch p p (𝟙 x))) (by rw [← β.comp, stretch_comp, Category.comp_id])
    exact ⟨⟨x, y, f, p, ⟨i, r, h₁⟩, by rw [← h₂, stretch, Category.id_comp]⟩, ⟨Iso.refl _⟩⟩⟩

section Linear

variable [∀ a b : M, Preadditive (a ⟶ b)]

instance (a b : Matched β) : Preadditive (a ⟶ b) where
  homGroup f g := (cellEquiv f g).addCommGroup
  add_comp _ _ _ s t u := (cellEquiv _ _).injective
    (Preadditive.add_comp _ _ _ (Cell.map s) (Cell.map t) (Cell.map u))
  comp_add _ _ _ s t u := (cellEquiv _ _).injective
    (Preadditive.comp_add _ _ _ (Cell.map s) (Cell.map t) (Cell.map u))

variable {k : Type w} [Field k] [∀ a b : M, Linear k (a ⟶ b)]

instance (a b : Matched β) : Linear k (a ⟶ b) where
  homModule f g := (cellEquiv f g).module k
  smul_comp _ _ _ c s t := (cellEquiv _ _).injective
    (Linear.smul_comp _ _ _ c (Cell.map s) (Cell.map t))
  comp_smul _ _ _ s c t := (cellEquiv _ _).injective
    (Linear.comp_smul _ _ _ (Cell.map s) c (Cell.map t))

variable (k) in
theorem source_locallyLinear : (source β).LocallyLinear k where
  map₂_add _ _ := rfl
  map₂_smul _ _ := rfl

theorem target_locallyLinear [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
    (h : ∀ {a b : A} {f g : a ⟶ b} (φ ψ : H.map f ⟶ H.map g) (c : k),
      β.equiv f g (φ + c • ψ) = β.equiv f g φ + c • β.equiv f g ψ) :
    (target β).LocallyLinear k := by
  have e {a b : Matched β} {f g : a ⟶ b} (s t : f ⟶ g) (c : k) :
      Cell.image (s + c • t) = Cell.image s + c • Cell.image t := by
    rw [← imageOf_map s, ← imageOf_map t, ← imageOf_map (s + c • t)]
    change imageOf f g (Cell.map s + c • Cell.map t) = _
    simp [imageOf, stretch, h]
  have e₀ {a b : Matched β} (f g : a ⟶ b) : Cell.image (0 : f ⟶ g) = 0 := by
    simpa using e (0 : f ⟶ g) 0 1
  exact ⟨fun s t => by simpa using e s t 1, fun c s => by simpa [e₀] using e 0 s c⟩

end Linear

end FurtherProofs.EmergentFermions.Matched

end
