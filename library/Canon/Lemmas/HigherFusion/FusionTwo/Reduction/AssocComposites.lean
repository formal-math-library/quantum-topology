/-
The constraints of the two bracketings of a tensor product.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Basic

/-!
# The two bracketings of a tensor product

* `HigherFusion.Reduction.map₂_pair_merge`, `HigherFusion.Reduction.mapComp_inv_natural`: tools.
* `HigherFusion.Reduction.leftAssoc_mapComp`, `HigherFusion.Reduction.leftAssoc_mapId`,
  `HigherFusion.Reduction.rightAssoc_mapComp`, `HigherFusion.Reduction.rightAssoc_mapId`: their
  constraints, spelt out.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace HigherFusion.Reduction

variable {M : Type u} [Bicategory.{w, v} M] (T : M × M ⥤ᵖ M) {X Y Z : (M × M) × M}

/-- Three successive images of pairs. -/
theorem map₂_pair_merge {A B A' B' : M} {x₀ x₁ x₂ x₃ : A ⟶ A'} {y₀ y₁ y₂ y₃ : B ⟶ B'}
    (p : x₀ ⟶ x₁) (q : x₁ ⟶ x₂) (r : x₂ ⟶ x₃) (p' : y₀ ⟶ y₁) (q' : y₁ ⟶ y₂)
    (r' : y₂ ⟶ y₃) :
    T.map₂ (f := x₀ ×ₘ y₀) (g := x₁ ×ₘ y₁) (p ×ₘ p') ≫
        T.map₂ (f := x₁ ×ₘ y₁) (g := x₂ ×ₘ y₂) (q ×ₘ q') ≫
          T.map₂ (f := x₂ ×ₘ y₂) (g := x₃ ×ₘ y₃) (r ×ₘ r') =
      T.map₂ (f := x₀ ×ₘ y₀) (g := x₃ ×ₘ y₃) ((p ≫ q ≫ r) ×ₘ (p' ≫ q' ≫ r')) := by
  rw [← T.map₂_comp, ← T.map₂_comp]
  rfl

/-- The inverse composition constraint is natural in both 1-morphisms. -/
theorem mapComp_inv_natural {E : Type*} [Bicategory E] {D : Type*} [Bicategory D] (P : E ⥤ᵖ D)
    {A B C : E}
    {f f' : A ⟶ B} {g g' : B ⟶ C} (p : f ⟶ f') (q : g ⟶ g') :
    P.map₂ p ▷ P.map g ≫ P.map f' ◁ P.map₂ q ≫ (P.mapComp f' g').inv =
      (P.mapComp f g).inv ≫ P.map₂ (p ▷ g ≫ f' ◁ q) := by
  simp [P.map₂_whisker_left, P.map₂_whisker_right]

/-- Images of 2-morphisms between two composition constraints, conjugated by whiskerings. -/
theorem mapComp_conj {E : Type*} [Bicategory E] {D : Type*} [Bicategory D] (P : E ⥤ᵖ D)
    {A B A' B' : E} {F : A ⟶ B} {G : A' ⟶ B'} {x : B ⟶ B'} {x' : B ⟶ B'} {z : A ⟶ A'}
    {z' : A ⟶ A'} {k₁ k₂ : A ⟶ B'} (q : x' ⟶ x) (u : F ≫ x ⟶ k₁) (v : k₁ ⟶ k₂)
    (w : k₂ ⟶ z ≫ G) (p : z ⟶ z') :
    P.map F ◁ P.map₂ q ≫
        (((P.mapComp F x).inv ≫ P.map₂ u) ≫ P.map₂ v ≫ P.map₂ w ≫ (P.mapComp z G).hom) ≫
          P.map₂ p ▷ P.map G =
      (P.mapComp F x').inv ≫ P.map₂ (F ◁ q ≫ u ≫ v ≫ w ≫ p ▷ G) ≫
        (P.mapComp z' G).hom := by
  simp [P.map₂_whisker_left, P.map₂_whisker_right]

/-- Three images of 2-morphisms inside a composite. -/
theorem map₂_inner_merge {E : Type*} [Bicategory E] {D : Type*} [Bicategory D] (P : E ⥤ᵖ D)
    {A B : E} {W W' : P.obj A ⟶ P.obj B} {k₀ k₁ k₂ k₃ : A ⟶ B} (l : W ⟶ P.map k₀)
    (u : k₀ ⟶ k₁) (v : k₁ ⟶ k₂) (w : k₂ ⟶ k₃) (r : P.map k₃ ⟶ W') :
    (l ≫ P.map₂ u) ≫ P.map₂ v ≫ P.map₂ w ≫ r = l ≫ P.map₂ (u ≫ v ≫ w) ≫ r := by
  simp

/-- Multiplying two images of an identity. -/
theorem mapId_mul {E : Type*} [Bicategory E] {D : Type*} [Bicategory D] (P : E ⥤ᵖ D) (A : E) :
    (P.mapComp (𝟙 A) (𝟙 A)).inv ≫ P.map₂ (λ_ (𝟙 A)).hom ≫ (P.mapId A).hom =
      (P.mapId A).hom ▷ P.map (𝟙 A) ≫ 𝟙 (P.obj A) ◁ (P.mapId A).hom ≫ (λ_ _).hom := by
  simp only [P.map₂_left_unitor, Category.assoc, Iso.inv_hom_id_assoc, leftUnitor_naturality]

/-- The exchange of a 1-morphism with identities, carried by a pseudofunctor. -/
theorem map_unitor_swap {E : Type*} [Bicategory E] {D : Type*} [Bicategory D] (P : E ⥤ᵖ D)
    {A B : E}
    (x : A ⟶ B) :
    P.map x ◁ (P.mapId B).inv ≫ (P.mapComp x (𝟙 B)).inv ≫
        P.map₂ ((ρ_ x).hom ≫ (λ_ x).inv) ≫ (P.mapComp (𝟙 A) x).hom ≫
          (P.mapId A).hom ▷ P.map x =
      (ρ_ (P.map x)).hom ≫ (λ_ (P.map x)).inv := by
  have h : P.map₂ (λ_ x).inv = (λ_ (P.map x)).inv ≫ (P.mapId A).inv ▷ P.map x ≫
      (P.mapComp (𝟙 A) x).inv := by
    rw [← cancel_epi (P.map₂ (λ_ x).hom), ← P.map₂_comp, Iso.hom_inv_id, P.map₂_id,
      P.map₂_left_unitor]
    simp
  simp [h, P.map₂_right_unitor]

/-- The composition constraint bracketed on the left. -/
theorem leftAssoc_mapComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((tensorLeftAssoc T).mapComp f g).inv =
      (T.mapComp (T.map f.1 ×ₘ f.2) (T.map g.1 ×ₘ g.2)).inv ≫
        T.map₂ (f := (T.map f.1 ≫ T.map g.1) ×ₘ (f.2 ≫ g.2))
          (g := T.map (f.1 ≫ g.1) ×ₘ (f.2 ≫ g.2)) ((T.mapComp f.1 g.1).inv ×ₘ 𝟙 _) :=
  rfl

/-- The composition constraint bracketed on the left, forwards. -/
theorem leftAssoc_mapComp_hom (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((tensorLeftAssoc T).mapComp f g).hom =
      T.map₂ (f := T.map (f.1 ≫ g.1) ×ₘ (f.2 ≫ g.2))
          (g := (T.map f.1 ≫ T.map g.1) ×ₘ (f.2 ≫ g.2)) ((T.mapComp f.1 g.1).hom ×ₘ 𝟙 _) ≫
        (T.mapComp (T.map f.1 ×ₘ f.2) (T.map g.1 ×ₘ g.2)).hom :=
  rfl

/-- The unit constraint bracketed on the left. -/
theorem leftAssoc_mapId :
    ((tensorLeftAssoc T).mapId X).inv = (T.mapId (T.obj X.1, X.2)).inv ≫
      T.map₂ (f := 𝟙 (T.obj X.1, X.2)) (g := T.map (𝟙 X.1) ×ₘ 𝟙 X.2)
        ((T.mapId X.1).inv ×ₘ 𝟙 _) :=
  rfl

/-- The composition constraint bracketed on the right. -/
theorem rightAssoc_mapComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((tensorRightAssoc T).mapComp f g).inv =
      (T.mapComp (f.1.1 ×ₘ T.map (f.1.2 ×ₘ f.2)) (g.1.1 ×ₘ T.map (g.1.2 ×ₘ g.2))).inv ≫
        T.map₂ (f := (f.1.1 ≫ g.1.1) ×ₘ (T.map (f.1.2 ×ₘ f.2) ≫ T.map (g.1.2 ×ₘ g.2)))
          (g := (f.1.1 ≫ g.1.1) ×ₘ T.map ((f.1.2 ≫ g.1.2) ×ₘ (f.2 ≫ g.2)))
          (𝟙 _ ×ₘ (T.mapComp (f.1.2 ×ₘ f.2) (g.1.2 ×ₘ g.2)).inv) := by
  refine Eq.trans (b := ((T.mapComp (f.1.1 ×ₘ T.map (f.1.2 ×ₘ f.2))
      (g.1.1 ×ₘ T.map (g.1.2 ×ₘ g.2))).inv ≫
        T.map₂ (f := (f.1.1 ≫ g.1.1) ×ₘ (T.map (f.1.2 ×ₘ f.2) ≫ T.map (g.1.2 ×ₘ g.2)))
          (g := (f.1.1 ≫ g.1.1) ×ₘ T.map ((f.1.2 ≫ g.1.2) ×ₘ (f.2 ≫ g.2)))
          (𝟙 _ ×ₘ (T.mapComp (f.1.2 ×ₘ f.2) (g.1.2 ×ₘ g.2)).inv)) ≫
      T.map₂ (f := (f.1.1 ≫ g.1.1) ×ₘ T.map ((f.1.2 ≫ g.1.2) ×ₘ (f.2 ≫ g.2)))
        (𝟙 _ ×ₘ T.map₂ (𝟙 ((f.1.2 ≫ g.1.2) ×ₘ (f.2 ≫ g.2))))) rfl ?_
  rw [T.map₂_id]
  exact (congrArg (_ ≫ ·) (T.map₂_id _)).trans (Category.comp_id _)

/-- The composition constraint bracketed on the right, forwards. -/
theorem rightAssoc_mapComp_hom (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((tensorRightAssoc T).mapComp f g).hom =
      T.map₂ (f := (f.1.1 ≫ g.1.1) ×ₘ T.map ((f.1.2 ≫ g.1.2) ×ₘ (f.2 ≫ g.2)))
          (g := (f.1.1 ≫ g.1.1) ×ₘ (T.map (f.1.2 ×ₘ f.2) ≫ T.map (g.1.2 ×ₘ g.2)))
          (𝟙 _ ×ₘ (T.mapComp (f.1.2 ×ₘ f.2) (g.1.2 ×ₘ g.2)).hom) ≫
        (T.mapComp (f.1.1 ×ₘ T.map (f.1.2 ×ₘ f.2)) (g.1.1 ×ₘ T.map (g.1.2 ×ₘ g.2))).hom := by
  refine Eq.trans (b := T.map₂ (f := (f.1.1 ≫ g.1.1) ×ₘ T.map ((f.1.2 ≫ g.1.2) ×ₘ (f.2 ≫ g.2)))
      (𝟙 _ ×ₘ T.map₂ (𝟙 ((f.1.2 ≫ g.1.2) ×ₘ (f.2 ≫ g.2)))) ≫
    T.map₂ (f := (f.1.1 ≫ g.1.1) ×ₘ T.map ((f.1.2 ≫ g.1.2) ×ₘ (f.2 ≫ g.2)))
        (g := (f.1.1 ≫ g.1.1) ×ₘ (T.map (f.1.2 ×ₘ f.2) ≫ T.map (g.1.2 ×ₘ g.2)))
        (𝟙 _ ×ₘ (T.mapComp (f.1.2 ×ₘ f.2) (g.1.2 ×ₘ g.2)).hom) ≫
      (T.mapComp (f.1.1 ×ₘ T.map (f.1.2 ×ₘ f.2)) (g.1.1 ×ₘ T.map (g.1.2 ×ₘ g.2))).hom) rfl ?_
  rw [T.map₂_id]
  exact (congrArg (· ≫ _) (T.map₂_id _)).trans (Category.id_comp _)

/-- The unit constraint bracketed on the right. -/
theorem rightAssoc_mapId :
    ((tensorRightAssoc T).mapId X).inv = (T.mapId (X.1.1, T.obj (X.1.2, X.2))).inv ≫
      T.map₂ (f := 𝟙 (X.1.1, T.obj (X.1.2, X.2))) (g := 𝟙 X.1.1 ×ₘ T.map (𝟙 X.1.2 ×ₘ 𝟙 X.2))
        (𝟙 _ ×ₘ (T.mapId (X.1.2, X.2)).inv) := by
  refine Eq.trans (b := ((T.mapId (X.1.1, T.obj (X.1.2, X.2))).inv ≫
      T.map₂ (f := 𝟙 (X.1.1, T.obj (X.1.2, X.2))) (g := 𝟙 X.1.1 ×ₘ T.map (𝟙 X.1.2 ×ₘ 𝟙 X.2))
        (𝟙 _ ×ₘ (T.mapId (X.1.2, X.2)).inv)) ≫
      T.map₂ (f := 𝟙 X.1.1 ×ₘ T.map (𝟙 X.1.2 ×ₘ 𝟙 X.2))
        (𝟙 _ ×ₘ T.map₂ (𝟙 (𝟙 X.1.2 ×ₘ 𝟙 X.2)))) rfl ?_
  rw [T.map₂_id]
  exact (congrArg (_ ≫ ·) (T.map₂_id _)).trans (Category.comp_id _)

end HigherFusion.Reduction
