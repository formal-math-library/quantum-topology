import Canon.Lemmas.HigherFusion.FusionTwo.MultiplicationBraiding
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# The interchange law of a unital monoidal multiplication

A unital monoidal multiplication `Ψ` identifies `A ⊗ B` with `Ψ (A, B)`, and in the braiding that
is the reverse of `HigherFusion.Multiplication.braided` the monoidal structure of `Ψ` is, under
this identification, the interchange of the middle factors.

## Main results

* `HigherFusion.Multiplication.interchange`: the interchange.
* `HigherFusion.Multiplication.comparison`: `A ⊗ B ≅ Ψ (A, B)`, with its unit laws.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal BraidedDualizability.ThreeCells

namespace HigherFusion.Multiplication

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

section Mapped

variable {P : Type u'} [Category.{v'} P] [MonoidalCategory P] (F : P ⥤ D) [F.Monoidal]

/-- A commutation of the middle factors, carried along a monoidal functor. -/
theorem mapped_interchange {p q x t u v w z : P} (e₁ : p ⊗ q ⟶ u) (e₂ : x ⊗ t ⟶ v)
    (e₃ : p ⊗ x ⟶ w) (e₄ : q ⊗ t ⟶ z) (e₅ : w ⊗ z ⟶ u ⊗ v) (s : q ⊗ x ≅ x ⊗ q)
    (h : (e₁ ⊗ₘ e₂) = (α_ p q (x ⊗ t)).hom ≫ p ◁ ((α_ q x t).inv ≫ s.hom ▷ t ≫ (α_ x q t).hom) ≫
      (α_ p x (q ⊗ t)).inv ≫ (e₃ ⊗ₘ e₄) ≫ e₅) :
    ((μ F p q ≫ F.map e₁) ⊗ₘ (μ F x t ≫ F.map e₂)) ≫ μ F u v =
      (α_ _ _ _).hom ≫ F.obj p ◁ ((α_ _ _ _).inv ≫ (mappedCommutation F s).hom ▷ F.obj t ≫
        (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ ((μ F p x ≫ F.map e₃) ⊗ₘ (μ F q t ≫ F.map e₄)) ≫
          μ F w z ≫ F.map e₅ := by
  have h' := congrArg (fun m => (μ F p q ⊗ₘ μ F x t) ≫ μ F (p ⊗ q) (x ⊗ t) ≫ F.map m) h
  simp only [F.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_tensor] at h'
  simp only [mappedCommutation, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, Category.assoc, ← tensorHom_comp_tensorHom] at h' ⊢
  simp only [Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc] at h'
  rw [h', tensorHom_def', Category.assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc (F.obj p), ← whiskerLeft_comp,
    Functor.Monoidal.μ_δ, whiskerLeft_id, whiskerLeft_id, Category.id_comp,
    associator_inv_naturality_right_assoc, ← tensorHom_def'_assoc]

end Mapped

variable (Ψ : D × D ⥤ D) [Ψ.Monoidal]

/-- Unit isomorphisms of a multiplication, natural and monoidal. -/
structure Units where
  /-- The right unit. -/
  left : ∀ A, Ψ.obj (A, 𝟙_ D) ≅ A
  /-- The left unit. -/
  right : ∀ B, Ψ.obj (𝟙_ D, B) ≅ B
  left_natural : ∀ {A A' : D} (f : A ⟶ A'),
    Ψ.map (Prod.mkHom f (𝟙 (𝟙_ D))) ≫ (left A').hom = (left A).hom ≫ f
  right_natural : ∀ {B B' : D} (g : B ⟶ B'),
    Ψ.map (Prod.mkHom (𝟙 (𝟙_ D)) g) ≫ (right B').hom = (right B).hom ≫ g
  left_tensor : ∀ A A', μ Ψ (A, 𝟙_ D) (A', 𝟙_ D) ≫
    Ψ.map (Prod.mkHom (𝟙 (A ⊗ A')) (λ_ (𝟙_ D)).hom) ≫ (left (A ⊗ A')).hom =
      (left A).hom ⊗ₘ (left A').hom
  right_tensor : ∀ B B', μ Ψ (𝟙_ D, B) (𝟙_ D, B') ≫
    Ψ.map (Prod.mkHom (λ_ (𝟙_ D)).hom (𝟙 (B ⊗ B'))) ≫ (right (B ⊗ B')).hom =
      (right B).hom ⊗ₘ (right B').hom
  left_unit : ε Ψ ≫ (left (𝟙_ D)).hom = 𝟙 _
  right_unit : ε Ψ ≫ (right (𝟙_ D)).hom = 𝟙 _

variable {Ψ} (U : Units Ψ)

/-- The braiding of the multiplication, read through its units. -/
def Units.commutation (A B : D) : A ⊗ B ≅ B ⊗ A :=
  (MonoidalCategory.tensorIso (U.left A) (U.right B)).symm ≪≫
    mappedCommutation Ψ (sectionCommutation A B) ≪≫
      MonoidalCategory.tensorIso (U.right B) (U.left A)

/-- The braided category in which a multiplication interchanges the middle factors. -/
@[reducible]
def Units.braided : BraidedCategory D :=
  letI := Multiplication.braided Ψ U.left U.right U.commutation
    (fun A B => by simp [Units.commutation]) U.left_natural U.right_natural U.left_tensor
    U.right_tensor
  reverseBraiding D

/-- The tensor product as a value of the multiplication. -/
def Units.comparison (A B : D) : A ⊗ B ≅ Ψ.obj (A, B) :=
  (MonoidalCategory.tensorIso (U.left A) (U.right B)).symm ≪≫
    Functor.Monoidal.μIso Ψ (A, 𝟙_ D) (𝟙_ D, B) ≪≫ Ψ.mapIso (Iso.prod (ρ_ A) (λ_ B))

/-- The comparison is natural. -/
theorem Units.comparison_naturality {A A' B B' : D} (f : A ⟶ A') (g : B ⟶ B') :
    (f ⊗ₘ g) ≫ (U.comparison A' B').hom = (U.comparison A B).hom ≫ Ψ.map (Prod.mkHom f g) := by
  have h₁ : f ≫ (U.left A').inv = (U.left A).inv ≫ Ψ.map (Prod.mkHom f (𝟙 (𝟙_ D))) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← U.left_natural, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have h₂ : g ≫ (U.right B').inv = (U.right B).inv ≫ Ψ.map (Prod.mkHom (𝟙 (𝟙_ D)) g) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← U.right_natural, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  simp only [Units.comparison, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.tensorIso_inv,
    Functor.Monoidal.μIso_hom, Functor.mapIso_hom, Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, h₁, h₂, ← tensorHom_comp_tensorHom_assoc, μ_natural_assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  congr 3
  ext <;> simp

/-- The comparison at a left unit is the unit of the multiplication. -/
theorem Units.comparison_right (B : D) :
    (U.comparison (𝟙_ D) B).hom ≫ (U.right B).hom = (λ_ B).hom := by
  have h : (U.left (𝟙_ D)).inv = ε Ψ := by
    rw [← cancel_mono (U.left (𝟙_ D)).hom, Iso.inv_hom_id]
    exact U.left_unit.symm
  have hc : ε Ψ ▷ Ψ.obj (𝟙_ D, B) ≫ μ Ψ (𝟙_ D, 𝟙_ D) (𝟙_ D, B) ≫
      Ψ.map (Iso.prod (ρ_ (𝟙_ D)) (λ_ B)).hom = (λ_ _).hom := by
    refine Eq.trans ?_ (Functor.LaxMonoidal.left_unitality Ψ (𝟙_ D, B)).symm
    congr 3
    ext <;> simp [unitors_equal]
  simp only [Units.comparison, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.tensorIso_inv,
    Functor.Monoidal.μIso_hom, Functor.mapIso_hom, Category.assoc]
  rw [h, tensorHom_def', Category.assoc, reassoc_of% hc, leftUnitor_naturality_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The comparison at a right unit is the unit of the multiplication. -/
theorem Units.comparison_left (A : D) :
    (U.comparison A (𝟙_ D)).hom ≫ (U.left A).hom = (ρ_ A).hom := by
  have h : (U.right (𝟙_ D)).inv = ε Ψ := by
    rw [← cancel_mono (U.right (𝟙_ D)).hom, Iso.inv_hom_id]
    exact U.right_unit.symm
  have hc : Ψ.obj (A, 𝟙_ D) ◁ ε Ψ ≫ μ Ψ (A, 𝟙_ D) (𝟙_ D, 𝟙_ D) ≫
      Ψ.map (Iso.prod (ρ_ A) (λ_ (𝟙_ D))).hom = (ρ_ _).hom := by
    refine Eq.trans ?_ (Functor.LaxMonoidal.right_unitality Ψ (A, 𝟙_ D)).symm
    congr 3
    ext <;> simp [unitors_equal]
  simp only [Units.comparison, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.tensorIso_inv,
    Functor.Monoidal.μIso_hom, Functor.mapIso_hom, Category.assoc]
  rw [h, tensorHom_def, Category.assoc, reassoc_of% hc, rightUnitor_naturality_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The middle of the interchange, moved along the units. -/
theorem middle_transport {a b c d a' b' c' d' : D} (i : a' ≅ a) (j : b' ≅ b) (k : c' ≅ c)
    (m : d' ≅ d) (g : b' ⊗ c' ≅ c' ⊗ b') :
    ((i.inv ⊗ₘ j.inv) ⊗ₘ (k.inv ⊗ₘ m.inv)) ≫ (α_ _ _ _).hom ≫
        a' ◁ ((α_ _ _ _).inv ≫ g.hom ▷ d' ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv =
      (α_ a b (c ⊗ d)).hom ≫ a ◁ (α_ b c d).inv ≫
        a ◁ ((j.inv ⊗ₘ k.inv) ≫ g.hom ≫ (k.hom ⊗ₘ j.hom)) ▷ d ≫ a ◁ (α_ c b d).hom ≫
          (α_ a c (b ⊗ d)).inv ≫ ((i.inv ⊗ₘ k.inv) ⊗ₘ (j.inv ⊗ₘ m.inv)) := by
  have hY : (α_ b c d).inv ≫ ((j.inv ⊗ₘ k.inv) ≫ g.hom ≫ (k.hom ⊗ₘ j.hom)) ▷ d ≫
      (α_ c b d).hom ≫ (k.inv ⊗ₘ (j.inv ⊗ₘ m.inv)) =
      (α_ b c d).inv ≫ (((j.inv ⊗ₘ k.inv) ≫ g.hom) ⊗ₘ m.inv) ≫ (α_ c' b' d').hom := by
    rw [← associator_naturality, ← tensorHom_id _ d, tensorHom_comp_tensorHom_assoc,
      Category.assoc, Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id,
      id_tensorHom_id, Category.comp_id, Category.id_comp]
  rw [associator_naturality_assoc, ← id_tensorHom a', tensorHom_comp_tensorHom_assoc,
    Category.comp_id, associator_inv_naturality_assoc, ← tensorHom_id g.hom,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, ← hY, ← associator_inv_naturality]
  simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- **The interchange.** -/
theorem Units.interchange (a b c d : D) :
    letI := U.braided
    ((U.comparison a b).hom ⊗ₘ (U.comparison c d).hom) ≫ μ Ψ (a, b) (c, d) =
      tensorμ a b c d ≫ (U.comparison (a ⊗ c) (b ⊗ d)).hom := by
  let := U.braided
  have hm := mapped_interchange Ψ (p := (a, 𝟙_ D)) (q := (𝟙_ D, b)) (x := (c, 𝟙_ D))
    (t := (𝟙_ D, d)) (u := (a, b)) (v := (c, d)) (w := (a ⊗ c, 𝟙_ D)) (z := (𝟙_ D, b ⊗ d))
    (Iso.prod (ρ_ a) (λ_ b)).hom (Iso.prod (ρ_ c) (λ_ d)).hom
    (Prod.mkHom (𝟙 (a ⊗ c)) (λ_ (𝟙_ D)).hom) (Prod.mkHom (λ_ (𝟙_ D)).hom (𝟙 (b ⊗ d)))
    (Iso.prod (ρ_ (a ⊗ c)) (λ_ (b ⊗ d))).hom (sectionCommutation c b).symm
    (by ext <;> (simp [sectionCommutation, tensorHom_def, unitors_equal]; try monoidal))
  have hac : ((U.left a).inv ⊗ₘ (U.left c).inv) ≫ μ Ψ (a, 𝟙_ D) (c, 𝟙_ D) ≫
      Ψ.map (Prod.mkHom (𝟙 (a ⊗ c)) (λ_ (𝟙_ D)).hom) = (U.left (a ⊗ c)).inv := by
    rw [← cancel_mono (U.left (a ⊗ c)).hom, Category.assoc, Category.assoc, U.left_tensor,
      Iso.inv_hom_id, tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id]
  have hbd : ((U.right b).inv ⊗ₘ (U.right d).inv) ≫ μ Ψ (𝟙_ D, b) (𝟙_ D, d) ≫
      Ψ.map (Prod.mkHom (λ_ (𝟙_ D)).hom (𝟙 (b ⊗ d))) = (U.right (b ⊗ d)).inv := by
    rw [← cancel_mono (U.right (b ⊗ d)).hom, Category.assoc, Category.assoc, U.right_tensor,
      Iso.inv_hom_id, tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id]
  have hmid := middle_transport (U.left a) (U.right b) (U.left c) (U.right d)
    (mappedCommutation Ψ (sectionCommutation c b).symm)
  have hg : (mappedCommutation Ψ (sectionCommutation c b).symm).hom =
      (mappedCommutation Ψ (sectionCommutation c b)).inv := by
    simp [mappedCommutation]
  have hβ : (β_ b c).hom = ((U.right b).inv ⊗ₘ (U.left c).inv) ≫
      (mappedCommutation Ψ (sectionCommutation c b).symm).hom ≫
        ((U.left c).hom ⊗ₘ (U.right b).hom) := by
    show (U.commutation c b).inv = _
    simp [Units.commutation, hg]
  have hT : tensorμ a b c d ≫
      (((U.left a).inv ⊗ₘ (U.left c).inv) ⊗ₘ ((U.right b).inv ⊗ₘ (U.right d).inv)) =
      (((U.left a).inv ⊗ₘ (U.right b).inv) ⊗ₘ ((U.left c).inv ⊗ₘ (U.right d).inv)) ≫
        (α_ _ _ _).hom ≫ _ ◁ ((α_ _ _ _).inv ≫
          (mappedCommutation Ψ (sectionCommutation c b).symm).hom ▷ _ ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv := by
    rw [hmid, ← hβ]
    simp only [tensorμ, Category.assoc]
  simp only [Units.comparison, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.tensorIso_inv,
    Functor.Monoidal.μIso_hom, Functor.mapIso_hom]
  rw [← tensorHom_comp_tensorHom, Category.assoc, hm, ← hac, ← hbd]
  simp only [← tensorHom_comp_tensorHom, Category.assoc]
  rw [reassoc_of% hT]

end HigherFusion.Multiplication
