/-
Commutations of a unital monoidal multiplication, read through its units, form a braiding.
-/
import Canon.Lemmas.BraidedDualizability.ThreeCells.Multiplication

/-!
# Braidings read through the units of a multiplication

`BraidedDualizability.ThreeCells.nonempty_braidedCategory_of_multiplication` asserts that a
braiding exists. Here the braiding is given: any family of isomorphisms that is, through the two
units, the commutation of the multiplication satisfies the laws of a braiding.

## Main results

* `HigherFusion.Multiplication.braided`: the braided category with the given braiding.
-/

universe v u

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal BraidedDualizability.ThreeCells

namespace HigherFusion.Multiplication

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- The first hexagon, carried along isomorphisms of the objects. -/
theorem hexagon_forward_transport {a b c d A B C : D} (i : a ≅ A) (j : b ≅ B) (l : c ≅ C)
    (m : d ≅ B ⊗ C) (e : b ⊗ c ⟶ d) (he : e ≫ m.hom = j.hom ⊗ₘ l.hom)
    (γ : a ⊗ b ⟶ b ⊗ a) (γ' : a ⊗ c ⟶ c ⊗ a) (γ'' : a ⊗ d ⟶ d ⊗ a)
    (h : a ◁ e ≫ γ'' = (α_ a b c).inv ≫ γ ▷ c ≫ (α_ b a c).hom ≫ b ◁ γ' ≫
      (α_ b c a).inv ≫ e ▷ a) :
    (α_ A B C).hom ≫ ((i.inv ⊗ₘ m.inv) ≫ γ'' ≫ (m.hom ⊗ₘ i.hom)) ≫ (α_ B C A).hom =
      ((i.inv ⊗ₘ j.inv) ≫ γ ≫ (j.hom ⊗ₘ i.hom)) ▷ C ≫ (α_ B A C).hom ≫
        B ◁ ((i.inv ⊗ₘ l.inv) ≫ γ' ≫ (l.hom ⊗ₘ i.hom)) := by
  have hm : m.inv = (j.inv ⊗ₘ l.inv) ≫ e := by
    rw [← cancel_mono m.hom, Iso.inv_hom_id, Category.assoc, he, tensorHom_comp_tensorHom,
      Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id]
  have h₁ : i.inv ⊗ₘ m.inv = (i.inv ⊗ₘ (j.inv ⊗ₘ l.inv)) ≫ a ◁ e := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, ← hm]
  have h₂ : e ▷ a ≫ (m.hom ⊗ₘ i.hom) = (j.hom ⊗ₘ l.hom) ⊗ₘ i.hom := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, he]
  have h₃ : ((i.inv ⊗ₘ j.inv) ≫ γ ≫ (j.hom ⊗ₘ i.hom)) ▷ C =
      ((i.inv ⊗ₘ j.inv) ⊗ₘ l.inv) ≫ γ ▷ c ≫ ((j.hom ⊗ₘ i.hom) ⊗ₘ l.hom) := by
    rw [← tensorHom_id γ c, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Iso.inv_hom_id, tensorHom_id]
  have h₄ : (j.hom ⊗ₘ (i.hom ⊗ₘ l.hom)) ≫
        B ◁ ((i.inv ⊗ₘ l.inv) ≫ γ' ≫ (l.hom ⊗ₘ i.hom)) =
      b ◁ γ' ≫ (j.hom ⊗ₘ (l.hom ⊗ₘ i.hom)) := by
    rw [← id_tensorHom B, ← id_tensorHom b, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
      Iso.hom_inv_id, id_tensorHom_id, Category.id_comp]
  calc _ = (α_ A B C).hom ≫ (i.inv ⊗ₘ (j.inv ⊗ₘ l.inv)) ≫ (a ◁ e ≫ γ'') ≫
        (m.hom ⊗ₘ i.hom) ≫ (α_ B C A).hom := by
        rw [h₁]; simp only [Category.assoc]
    _ = ((i.inv ⊗ₘ j.inv) ⊗ₘ l.inv) ≫ γ ▷ c ≫ (α_ b a c).hom ≫ b ◁ γ' ≫
        (α_ b c a).inv ≫ ((j.hom ⊗ₘ l.hom) ⊗ₘ i.hom) ≫ (α_ B C A).hom := by
        rw [h, ← h₂, ← associator_naturality_assoc]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = ((i.inv ⊗ₘ j.inv) ⊗ₘ l.inv) ≫ γ ▷ c ≫ (α_ b a c).hom ≫
        (j.hom ⊗ₘ (i.hom ⊗ₘ l.hom)) ≫
          B ◁ ((i.inv ⊗ₘ l.inv) ≫ γ' ≫ (l.hom ⊗ₘ i.hom)) := by
        rw [h₄, associator_naturality, Iso.inv_hom_id_assoc]
    _ = _ := by
        rw [h₃, ← associator_naturality_assoc]
        simp only [Category.assoc]

/-- The second hexagon, carried along isomorphisms of the objects. -/
theorem hexagon_reverse_transport {a b c d A B C : D} (i : a ≅ A) (j : b ≅ B) (l : c ≅ C)
    (m : d ≅ A ⊗ B) (e : a ⊗ b ⟶ d) (he : e ≫ m.hom = i.hom ⊗ₘ j.hom)
    (γ : b ⊗ c ⟶ c ⊗ b) (γ' : a ⊗ c ⟶ c ⊗ a) (γ'' : d ⊗ c ⟶ c ⊗ d)
    (h : e ▷ c ≫ γ'' = (α_ a b c).hom ≫ a ◁ γ ≫ (α_ a c b).inv ≫ γ' ▷ b ≫
      (α_ c a b).hom ≫ c ◁ e) :
    (α_ A B C).inv ≫ ((m.inv ⊗ₘ l.inv) ≫ γ'' ≫ (l.hom ⊗ₘ m.hom)) ≫ (α_ C A B).inv =
      A ◁ ((j.inv ⊗ₘ l.inv) ≫ γ ≫ (l.hom ⊗ₘ j.hom)) ≫ (α_ A C B).inv ≫
        ((i.inv ⊗ₘ l.inv) ≫ γ' ≫ (l.hom ⊗ₘ i.hom)) ▷ B := by
  have hm : m.inv = (i.inv ⊗ₘ j.inv) ≫ e := by
    rw [← cancel_mono m.hom, Iso.inv_hom_id, Category.assoc, he, tensorHom_comp_tensorHom,
      Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id]
  have h₁ : m.inv ⊗ₘ l.inv = ((i.inv ⊗ₘ j.inv) ⊗ₘ l.inv) ≫ e ▷ c := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, ← hm]
  have h₂ : c ◁ e ≫ (l.hom ⊗ₘ m.hom) = l.hom ⊗ₘ (i.hom ⊗ₘ j.hom) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, he]
  have h₃ : A ◁ ((j.inv ⊗ₘ l.inv) ≫ γ ≫ (l.hom ⊗ₘ j.hom)) =
      (i.inv ⊗ₘ (j.inv ⊗ₘ l.inv)) ≫ a ◁ γ ≫ (i.hom ⊗ₘ (l.hom ⊗ₘ j.hom)) := by
    rw [← id_tensorHom a γ, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Iso.inv_hom_id, id_tensorHom]
  have h₄ : ((i.hom ⊗ₘ l.hom) ⊗ₘ j.hom) ≫
        ((i.inv ⊗ₘ l.inv) ≫ γ' ≫ (l.hom ⊗ₘ i.hom)) ▷ B =
      γ' ▷ b ≫ ((l.hom ⊗ₘ i.hom) ⊗ₘ j.hom) := by
    rw [← tensorHom_id _ B, ← tensorHom_id γ' b, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
      tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id,
      Category.id_comp]
  calc _ = (α_ A B C).inv ≫ ((i.inv ⊗ₘ j.inv) ⊗ₘ l.inv) ≫ (e ▷ c ≫ γ'') ≫
        (l.hom ⊗ₘ m.hom) ≫ (α_ C A B).inv := by
        rw [h₁]; simp only [Category.assoc]
    _ = (i.inv ⊗ₘ (j.inv ⊗ₘ l.inv)) ≫ a ◁ γ ≫ (α_ a c b).inv ≫ γ' ▷ b ≫
        (α_ c a b).hom ≫ (l.hom ⊗ₘ (i.hom ⊗ₘ j.hom)) ≫ (α_ C A B).inv := by
        rw [h, ← h₂, ← associator_inv_naturality_assoc]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = (i.inv ⊗ₘ (j.inv ⊗ₘ l.inv)) ≫ a ◁ γ ≫ (α_ a c b).inv ≫
        ((i.hom ⊗ₘ l.hom) ⊗ₘ j.hom) ≫
          ((i.inv ⊗ₘ l.inv) ≫ γ' ≫ (l.hom ⊗ₘ i.hom)) ▷ B := by
        rw [h₄, associator_inv_naturality, Iso.hom_inv_id_assoc]
    _ = _ := by
        rw [h₃, ← associator_inv_naturality_assoc]
        simp only [Category.assoc]

variable (Ψ : D × D ⥤ D) [Ψ.Monoidal] (l : ∀ A, Ψ.obj (A, 𝟙_ D) ≅ A)
  (r : ∀ B, Ψ.obj (𝟙_ D, B) ≅ B) (β : ∀ A B : D, A ⊗ B ≅ B ⊗ A)
  (hβ : ∀ A B, ((l A).hom ⊗ₘ (r B).hom) ≫ (β A B).hom =
    (mappedCommutation Ψ (sectionCommutation A B)).hom ≫ ((r B).hom ⊗ₘ (l A).hom))

include hβ in
/-- The braiding through the units, solved. -/
theorem braiding_hom_eq (A B : D) :
    (β A B).hom = ((l A).inv ⊗ₘ (r B).inv) ≫
      (mappedCommutation Ψ (sectionCommutation A B)).hom ≫ ((r B).hom ⊗ₘ (l A).hom) := by
  rw [← hβ, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id,
    Category.id_comp]

/-- The braided category whose braiding is, through the units, the commutation of a unital
monoidal multiplication. -/
@[reducible]
def braided
    (hl : ∀ {A A' : D} (f : A ⟶ A'),
      Ψ.map (Prod.mkHom f (𝟙 (𝟙_ D))) ≫ (l A').hom = (l A).hom ≫ f)
    (hr : ∀ {B B' : D} (g : B ⟶ B'),
      Ψ.map (Prod.mkHom (𝟙 (𝟙_ D)) g) ≫ (r B').hom = (r B).hom ≫ g)
    (hlm : ∀ A A', μ Ψ (A, 𝟙_ D) (A', 𝟙_ D) ≫
      Ψ.map (Prod.mkHom (𝟙 (A ⊗ A')) (λ_ (𝟙_ D)).hom) ≫ (l (A ⊗ A')).hom =
        (l A).hom ⊗ₘ (l A').hom)
    (hrm : ∀ B B', μ Ψ (𝟙_ D, B) (𝟙_ D, B') ≫
      Ψ.map (Prod.mkHom (λ_ (𝟙_ D)).hom (𝟙 (B ⊗ B'))) ≫ (r (B ⊗ B')).hom =
        (r B).hom ⊗ₘ (r B').hom) : BraidedCategory D :=
  have nat : ∀ {A A' B B' : D} (f : A ⟶ A') (g : B ⟶ B'),
      (f ⊗ₘ g) ≫ (β A' B').hom = (β A B).hom ≫ (g ⊗ₘ f) := fun {A A' B B'} f g => by
    have hn : (Ψ.map (Prod.mkHom f (𝟙 _)) ⊗ₘ Ψ.map (Prod.mkHom (𝟙 _) g)) ≫
        (mappedCommutation Ψ (sectionCommutation A' B')).hom =
        (mappedCommutation Ψ (sectionCommutation A B)).hom ≫
          (Ψ.map (Prod.mkHom (𝟙 _) g) ⊗ₘ Ψ.map (Prod.mkHom f (𝟙 _))) := by
      refine mappedCommutation_naturality Ψ _ _ ?_
      ext <;> simp [sectionCommutation]
    rw [← cancel_epi ((l A).hom ⊗ₘ (r B).hom), tensorHom_comp_tensorHom_assoc, ← hl f, ← hr g,
      ← tensorHom_comp_tensorHom_assoc, hβ, reassoc_of% hn, reassoc_of% (hβ A B),
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hl f, hr g]
  { braiding := β
    braiding_naturality_right := fun A _ _ g => by simpa using nat (𝟙 A) g
    braiding_naturality_left := fun f B => by simpa using nat f (𝟙 B)
    hexagon_forward := fun A B C => by
      rw [braiding_hom_eq Ψ l r β hβ, braiding_hom_eq Ψ l r β hβ, braiding_hom_eq Ψ l r β hβ]
      exact hexagon_forward_transport (l A) (r B) (r C) (r (B ⊗ C))
        (μ Ψ _ _ ≫ Ψ.map (Prod.mkHom (λ_ (𝟙_ D)).hom (𝟙 (B ⊗ C))))
        ((Category.assoc _ _ _).trans (hrm B C)) _ _ _
        (mappedCommutation_tensor_right Ψ (p := (A, 𝟙_ D)) (q := (𝟙_ D, B)) (r := (𝟙_ D, C))
          (t := (𝟙_ D, B ⊗ C)) (Prod.mkHom (λ_ (𝟙_ D)).hom (𝟙 (B ⊗ C)))
          (s₁ := sectionCommutation A B) (s₂ := sectionCommutation A C)
          (s := sectionCommutation A (B ⊗ C))
          (by ext <;> (simp [sectionCommutation]; try monoidal)))
    hexagon_reverse := fun A B C => by
      rw [braiding_hom_eq Ψ l r β hβ, braiding_hom_eq Ψ l r β hβ, braiding_hom_eq Ψ l r β hβ]
      exact hexagon_reverse_transport (l A) (l B) (r C) (l (A ⊗ B))
        (μ Ψ _ _ ≫ Ψ.map (Prod.mkHom (𝟙 (A ⊗ B)) (λ_ (𝟙_ D)).hom))
        ((Category.assoc _ _ _).trans (hlm A B)) _ _ _
        (mappedCommutation_tensor_left Ψ (p := (A, 𝟙_ D)) (q := (B, 𝟙_ D)) (r := (𝟙_ D, C))
          (t := (A ⊗ B, 𝟙_ D)) (Prod.mkHom (𝟙 (A ⊗ B)) (λ_ (𝟙_ D)).hom)
          (s₁ := sectionCommutation A C) (s₂ := sectionCommutation B C)
          (s := sectionCommutation (A ⊗ B) C)
          (by ext <;> (simp [sectionCommutation]; try monoidal))) }

end HigherFusion.Multiplication
