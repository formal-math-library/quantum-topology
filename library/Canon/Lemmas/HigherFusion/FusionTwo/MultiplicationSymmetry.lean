/-
A commutation of a unital monoidal multiplication with its opposite makes the braiding symmetric.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.MultiplicationBraiding

/-!
# Multiplications that commute up to an invertible object

Let `Ψ : D × D ⥤ D` be a unital monoidal multiplication, with its braiding. If for an invertible
object `κ` there are isomorphisms `Ψ (A, B) ⊗ κ ≅ κ ⊗ Ψ (B, A)`, natural and compatible with the
tensor product of pairs, then the braiding is symmetric. No compatibility of these isomorphisms
with the units is needed.

## Main results

* `HigherFusion.Multiplication.isEquivalence_tensorLeft`: an invertible object can be cancelled.
* `HigherFusion.Multiplication.braiding_symm`: the braiding squares to the identity.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal BraidedDualizability.ThreeCells

namespace HigherFusion.Multiplication

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- Tensoring on the left with an invertible object is an equivalence. -/
theorem isEquivalence_tensorLeft {κ κ' : D} (i : κ' ⊗ κ ≅ 𝟙_ D) (j : κ ⊗ κ' ≅ 𝟙_ D) :
    (tensorLeft κ).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (tensorLeft κ) (tensorLeft κ')
    (NatIso.ofComponents (fun X => (λ_ X).symm ≪≫ whiskerRightIso i.symm X ≪≫ α_ _ _ _)
      fun {X Y} f => by
        change f ≫ (λ_ Y).inv ≫ i.inv ▷ Y ≫ (α_ κ' κ Y).hom =
          ((λ_ X).inv ≫ i.inv ▷ X ≫ (α_ κ' κ X).hom) ≫ κ' ◁ κ ◁ f
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
        simp)
    (NatIso.ofComponents (fun X => (α_ _ _ _).symm ≪≫ whiskerRightIso j X ≪≫ λ_ X)
      fun {X Y} f => by
        change κ ◁ κ' ◁ f ≫ (α_ κ κ' Y).inv ≫ j.hom ▷ Y ≫ (λ_ Y).hom =
          ((α_ κ κ' X).inv ≫ j.hom ▷ X ≫ (λ_ X).hom) ≫ f
        simp only [Category.assoc]
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
          leftUnitor_naturality])).isEquivalence_functor

/-- Two half-braidings of `κ` pasted at a pair of objects. -/
@[simp]
def paste {A B A' B' κ : D} (h : A ⊗ κ ⟶ κ ⊗ A') (h' : B ⊗ κ ⟶ κ ⊗ B') :
    (A ⊗ B) ⊗ κ ⟶ κ ⊗ (A' ⊗ B') :=
  (α_ A B κ).hom ≫ A ◁ h' ≫ (α_ A κ B').inv ≫ h ▷ B' ≫ (α_ κ A' B').hom

/-- Pasted half-braidings are natural. -/
theorem paste_comp {A B A' B' C E C' E' κ : D} (u : A ⟶ C) (w : B ⟶ E) (h : C ⊗ κ ⟶ κ ⊗ A')
    (h' : E ⊗ κ ⟶ κ ⊗ B') (u' : A' ⟶ C') (w' : B' ⟶ E') :
    (u ⊗ₘ w) ▷ κ ≫ paste h h' ≫ κ ◁ (u' ⊗ₘ w') =
      paste (u ▷ κ ≫ h ≫ κ ◁ u') (w ▷ κ ≫ h' ≫ κ ◁ w') := by
  simp only [paste]
  calc _ = 𝟙 _ ⊗≫ (u ▷ (B ⊗ κ) ≫ C ◁ (w ▷ κ ≫ h')) ⊗≫ h ▷ B' ⊗≫
        κ ◁ (u' ▷ B' ≫ C' ◁ w') ⊗≫ 𝟙 _ := by
        simp only [tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (w ▷ κ ≫ h') ⊗≫ (u ▷ κ ≫ h) ▷ B' ⊗≫
        κ ◁ (A' ◁ w' ≫ u' ▷ E') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange u, ← whisker_exchange u']
        monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (w ▷ κ ≫ h') ⊗≫
        ((u ▷ κ ≫ h) ▷ B' ≫ (κ ⊗ A') ◁ w') ⊗≫ κ ◁ u' ▷ E' ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        monoidal

/-- The Yang–Baxter equation, read as naturality of the braiding in the other two objects. -/
theorem paste_braiding [BraidedCategory D] (A B κ : D) :
    (β_ A B).hom ▷ κ ≫ paste (β_ B κ).hom (β_ A κ).hom =
      paste (β_ A κ).hom (β_ B κ).hom ≫ κ ◁ (β_ A B).hom := by
  simp only [paste, Category.assoc]
  rw [← cancel_epi (α_ A B κ).inv, Iso.inv_hom_id_assoc]
  exact BraidedCategory.yang_baxter A B κ

/-- The images of pasted half-braidings under a monoidal functor. -/
theorem map_paste {E : Type u'} [Category.{v'} E] [MonoidalCategory E] (F : E ⥤ D) [F.Monoidal]
    {a b a' b' t t' c : E} {x : a ⊗ c ⟶ c ⊗ a'} {y : b ⊗ c ⟶ c ⊗ b'} {z : t ⊗ c ⟶ c ⊗ t'}
    (m : a ⊗ b ⟶ t) (m' : a' ⊗ b' ⟶ t') (h : m ▷ c ≫ z = paste x y ≫ c ◁ m') :
    (μ F a b ≫ F.map m) ▷ F.obj c ≫ μ F t c ≫ F.map z ≫ δ F c t' =
      paste (μ F a c ≫ F.map x ≫ δ F c a') (μ F b c ≫ F.map y ≫ δ F c b') ≫
        F.obj c ◁ (μ F a' b' ≫ F.map m') := by
  have h' := congrArg (fun n => μ F a b ▷ F.obj c ≫ μ F (a ⊗ b) c ≫ F.map n ≫ δ F c t') h
  simp only [paste, F.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_associator_inv, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc] at h' ⊢
  simpa only [Functor.Monoidal.μ_δ, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.whiskerLeft_μ_δ_assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc,
    Category.comp_id] using h'

section

variable (Ψ : D × D ⥤ D) [Ψ.Monoidal] {κ : D}
  (σ : ∀ p : D × D, Ψ.obj p ⊗ κ ≅ κ ⊗ Ψ.obj (p.2, p.1))
  (hnat : ∀ {p q : D × D} (η : p ⟶ q),
    Ψ.map η ▷ κ ≫ (σ q).hom = (σ p).hom ≫ κ ◁ Ψ.map (Prod.mkHom η.2 η.1))
  (hmon : ∀ p q : D × D, μ Ψ p q ▷ κ ≫ (σ (p ⊗ q)).hom =
    paste (σ p).hom (σ q).hom ≫ κ ◁ μ Ψ (p.2, p.1) (q.2, q.1))

include hmon in
/-- The isomorphisms at a tensor product, in the other direction. -/
theorem oplax_paste (p q : D × D) :
    δ Ψ p q ▷ κ ≫ paste (σ p).hom (σ q).hom =
      (σ (p ⊗ q)).hom ≫ κ ◁ δ Ψ (p.2, p.1) (q.2, q.1) := by
  rw [← cancel_mono (κ ◁ μ Ψ (p.2, p.1) (q.2, q.1)), Category.assoc, Category.assoc, ← hmon,
    ← comp_whiskerRight_assoc, Functor.Monoidal.δ_μ, id_whiskerRight, Category.id_comp,
    ← MonoidalCategory.whiskerLeft_comp]
  rw [Functor.Monoidal.δ_μ]
  exact ((congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans
    (Category.comp_id _)).symm

include hnat hmon in
/-- The isomorphisms carry a commutation to the image of the swapped commutation. -/
theorem mappedCommutation_paste {p q : D × D} (s : p ⊗ q ≅ q ⊗ p)
    (s' : ((p.2, p.1) : D × D) ⊗ (q.2, q.1) ≅ ((q.2, q.1) : D × D) ⊗ (p.2, p.1))
    (hs : s'.hom = Prod.mkHom s.hom.2 s.hom.1) :
    (mappedCommutation Ψ s).hom ▷ κ ≫ paste (σ q).hom (σ p).hom =
      paste (σ p).hom (σ q).hom ≫ κ ◁ (mappedCommutation Ψ s').hom := by
  simp only [mappedCommutation, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [oplax_paste Ψ σ hmon, reassoc_of% (hnat s.hom), reassoc_of% (hmon p q), hs]

variable (l : ∀ A, Ψ.obj (A, 𝟙_ D) ≅ A) (r : ∀ B, Ψ.obj (𝟙_ D, B) ≅ B)

include hnat hmon in
/-- **A multiplication commuting up to an invertible object has a symmetric braiding.** -/
theorem braiding_symm [BraidedCategory D] [(tensorLeft κ).IsEquivalence]
    (hβ : ∀ A B, ((l A).hom ⊗ₘ (r B).hom) ≫ (β_ A B).hom =
      (mappedCommutation Ψ (sectionCommutation A B)).hom ≫ ((r B).hom ⊗ₘ (l A).hom))
    (A B : D) : (β_ A B).hom ≫ (β_ B A).hom = 𝟙 (A ⊗ B) := by
  let h : A ⊗ κ ≅ κ ⊗ A :=
    whiskerRightIso (l A).symm κ ≪≫ σ (A, 𝟙_ D) ≪≫ whiskerLeftIso κ (r A)
  let h' : B ⊗ κ ≅ κ ⊗ B :=
    whiskerRightIso (r B).symm κ ≪≫ σ (𝟙_ D, B) ≪≫ whiskerLeftIso κ (l B)
  let a : A ≅ A := (tensorLeft κ).preimageIso ((β_ A κ).symm ≪≫ h)
  let c : B ≅ B := (tensorLeft κ).preimageIso ((β_ B κ).symm ≪≫ h')
  have ha : h.hom = (β_ A κ).hom ≫ κ ◁ a.hom := by
    have : κ ◁ a.hom = (β_ A κ).inv ≫ h.hom := (tensorLeft κ).map_preimage _
    rw [this, Iso.hom_inv_id_assoc]
  have hc : h'.hom = (β_ B κ).hom ≫ κ ◁ c.hom := by
    have : κ ◁ c.hom = (β_ B κ).inv ≫ h'.hom := (tensorLeft κ).map_preimage _
    rw [this, Iso.hom_inv_id_assoc]
  have hsplit : ∀ {X Y : D} (x : X ⟶ X) (y : Y ⟶ Y),
      paste ((β_ X κ).hom ≫ κ ◁ x) ((β_ Y κ).hom ≫ κ ◁ y) =
        paste (β_ X κ).hom (β_ Y κ).hom ≫ κ ◁ (x ⊗ₘ y) := by
    intro X Y x y
    have := paste_comp (𝟙 X) (𝟙 Y) (β_ X κ).hom (β_ Y κ).hom x y
    simpa using this.symm
  have key : (β_ A B).hom ▷ κ ≫ paste h'.hom h.hom =
      paste h.hom h'.hom ≫ κ ◁ (β_ B A).inv := by
    have hβ' : (β_ B A).inv = ((r A).inv ⊗ₘ (l B).inv) ≫
        (mappedCommutation Ψ (sectionCommutation B A).symm).hom ≫
          ((l B).hom ⊗ₘ (r A).hom) := by
      rw [← cancel_mono (β_ B A).hom, Iso.inv_hom_id, Category.assoc, Category.assoc, hβ]
      simp [mappedCommutation, tensorHom_comp_tensorHom]
    have hh : h.hom = (l A).inv ▷ κ ≫ (σ (A, 𝟙_ D)).hom ≫ κ ◁ (r A).hom := rfl
    have hh' : h'.hom = (r B).inv ▷ κ ≫ (σ (𝟙_ D, B)).hom ≫ κ ◁ (l B).hom := rfl
    have hγ := mappedCommutation_paste Ψ σ hnat hmon (p := (A, 𝟙_ D)) (q := (𝟙_ D, B))
      (sectionCommutation A B) (sectionCommutation B A).symm
      (by ext <;> simp [sectionCommutation])
    rw [braiding_hom_eq Ψ l r (fun X Y => β_ X Y) hβ, hβ', hh, hh', ← paste_comp, ← paste_comp]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← comp_whiskerRight_assoc (tensorHom (r B).hom (l A).hom), tensorHom_comp_tensorHom,
      Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id, id_whiskerRight, Category.id_comp,
      ← MonoidalCategory.whiskerLeft_comp_assoc κ (tensorHom (r A).hom (l B).hom),
      tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, reassoc_of% hγ]
  rw [ha, hc, hsplit, hsplit, reassoc_of% (paste_braiding A B κ), Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
    ← BraidedCategory.braiding_naturality] at key
  have hP : IsIso (paste (β_ A κ).hom (β_ B κ).hom) := by
    simp only [paste]; infer_instance
  have key' := (tensorLeft κ).map_injective ((cancel_epi _).1 key)
  have e : (β_ A B).hom = (β_ B A).inv := (cancel_epi (a.hom ⊗ₘ c.hom)).1 key'
  rw [e, Iso.inv_hom_id]

end

end HigherFusion.Multiplication
