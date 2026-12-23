/-
Exact pairings from one zigzag.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.FusionFieldTheory.Boundary.CircleIndependence
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Exact pairings from one zigzag

A zigzag gives an exact pairing when its evaluation factors through one which determines
endomorphisms of the partner, by an endomorphism whose one-sided inverses are two-sided. The
tensor product of two partners is carried to that of any other two, also after a braided functor,
compatibly with the halves of the circle.

## Main results

* `FusionFieldTheory.Boundary.exists_exactPairing_of_factor`: the exact pairing.
* `FusionFieldTheory.Boundary.exists_iso_tensor_of_exactPairing`: the halves of two circles.
* `FusionFieldTheory.Boundary.exists_iso_tensor_of_map`: the halves of an image.
* `FusionFieldTheory.Boundary.exists_squares_of_map`: the two squares of an image.
-/

namespace FusionFieldTheory.Boundary

open CategoryTheory MonoidalCategory

section Monoidal

variable {W : Type*} [Category W] [MonoidalCategory W] {X Y : W}

/-- **One zigzag is two** when its evaluation factors through an evaluation `e` which determines
endomorphisms of the partner, by an endomorphism `χ` whose left inverses are right inverses. -/
theorem exists_exactPairing_of_factor (c : 𝟙_ W ⟶ Y ⊗ X) (e : X ⊗ Y ⟶ 𝟙_ W) (χ : Y ⟶ Y)
    (h : X ◁ c ≫ (α_ X Y X).inv ≫ (X ◁ χ ≫ e) ▷ X = (ρ_ X).hom ≫ (λ_ X).inv)
    (hinj : ∀ f : Y ⟶ Y, X ◁ f ≫ e = e → f = 𝟙 Y)
    (hsymm : ∀ r : Y ⟶ Y, r ≫ χ = 𝟙 Y → χ ≫ r = 𝟙 Y) :
    ∃ p : ExactPairing Y X, p.coevaluation' = c ∧ p.evaluation' = X ◁ χ ≫ e := by
  let r : Y ⟶ Y := 𝟙 _ ⊗≫ c ▷ Y ⊗≫ Y ◁ e ⊗≫ 𝟙 _
  have hz : X ◁ (c ≫ χ ▷ X) ⊗≫ e ▷ X = ⊗𝟙.hom := by
    refine Eq.trans ?_ ((h.trans (by monoidal)) : _ = (⊗𝟙.hom : X ⊗ 𝟙_ W ⟶ 𝟙_ W ⊗ X))
    monoidal
  have hr : r ≫ χ = 𝟙 Y := by
    refine hinj _ ?_
    calc _ = 𝟙 _ ⊗≫ X ◁ (c ▷ Y ⊗≫ (Y ◁ e ≫ χ ▷ 𝟙_ W)) ⊗≫ e := by simp only [r]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (c ≫ χ ▷ X) ▷ Y ⊗≫ ((X ⊗ Y) ◁ e ≫ e ▷ 𝟙_ W) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ (c ≫ χ ▷ X) ⊗≫ e ▷ X) ▷ Y ⊗≫ e ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
      _ = e := by rw [hz]; monoidal
  refine ⟨⟨c, X ◁ χ ≫ e, h, ?_⟩, rfl, rfl⟩
  calc _ = 𝟙 _ ⊗≫ (c ▷ Y ≫ (Y ⊗ X) ◁ χ) ⊗≫ Y ◁ e ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (χ ≫ r) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      simp only [r]
      monoidal
    _ = _ := by rw [hsymm r hr]; monoidal

end Monoidal

section Braided

variable {W : Type*} [Category W] [MonoidalCategory W] [SymmetricCategory W] {A B X Y : W}

/-- **The halves of two circles.** For exact pairings of `A` with `B` and of `Y` with `X`, the
first the other way round and with `A` isomorphic to `X`, some isomorphism of the tensor products
carries the halves of the circle of the one to those of the other. -/
theorem exists_iso_tensor_of_exactPairing (p : ExactPairing A B) (q : ExactPairing Y X)
    (i : A ≅ X) :
    ∃ m : A ⊗ B ≅ Y ⊗ X, p.coevaluation' ≫ m.hom = q.coevaluation' ∧
      m.hom ≫ (β_ Y X).hom ≫ q.evaluation' = (β_ A B).hom ≫ p.evaluation' := by
  let q' : ExactPairing X Y := @BraidedCategory.exactPairing_swap _ _ _ _ Y X q
  obtain ⟨f, hc, he⟩ := exists_iso_of_exactPairing q' p i.symm
  refine ⟨(i ⊗ᵢ f) ≪≫ β_ X Y, ?_, ?_⟩
  · change p.coevaluation' ≫ (i.symm.inv ⊗ₘ f.hom) ≫ (β_ X Y).hom = _
    rw [reassoc_of% hc]
    change (q.coevaluation' ≫ (β_ X Y).inv) ≫ _ = _
    simp
  · rw [← he]
    change ((i.hom ⊗ₘ f.hom) ≫ (β_ X Y).hom) ≫ _ =
      (β_ A B).hom ≫ (f.hom ⊗ₘ i.hom) ≫ (β_ Y X).hom ≫ q.evaluation'
    rw [← BraidedCategory.braiding_naturality_assoc, Category.assoc]

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- **The halves of an image.** The same for the image of an exact pairing by a braided functor. -/
theorem exists_iso_tensor_of_map {V : Type*} [Category V] [MonoidalCategory V]
    [SymmetricCategory V] (F : V ⥤ W) [F.Braided] {A B : V} (p : ExactPairing A B)
    (q : ExactPairing Y X) (i : F.obj A ≅ X) :
    ∃ m : F.obj (A ⊗ B) ≅ Y ⊗ X, F.map p.coevaluation' ≫ m.hom = η F ≫ q.coevaluation' ∧
      m.hom ≫ (β_ Y X).hom ≫ q.evaluation' =
        F.map ((β_ A B).hom ≫ p.evaluation') ≫ η F := by
  let p' : ExactPairing (F.obj A) (F.obj B) :=
    @Functor.Monoidal.mapExactPairing _ _ _ _ _ _ F _ A B p
  obtain ⟨m, hc, he⟩ := exists_iso_tensor_of_exactPairing p' q i
  refine ⟨(Functor.Monoidal.μIso F A B).symm ≪≫ m, ?_, ?_⟩
  · rw [← hc, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv]
    change _ = η F ≫ (ε F ≫ F.map p.coevaluation' ≫ δ F A B) ≫ m.hom
    simp
  · rw [Iso.trans_hom, Category.assoc, he, Iso.symm_hom, Functor.Monoidal.μIso_inv]
    change δ F A B ≫ (β_ (F.obj A) (F.obj B)).hom ≫ μ F B A ≫ F.map p.evaluation' ≫ η F = _
    rw [Functor.map_comp, Category.assoc, Functor.map_braiding]
    simp

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- **The two squares of an image.** Arrows isomorphic to the halves of the circle of an exact
pairing are carried by a braided functor and isomorphisms to the halves of any other pairing. -/
theorem exists_squares_of_map {V : Type*} [Category V] [MonoidalCategory V] [SymmetricCategory V]
    (F : V ⥤ W) [F.Braided] {A B : V} (p : ExactPairing A B) (q : ExactPairing Y X)
    (i : F.obj A ≅ X) {M O : W} (T : Y ⊗ X ≅ M) (υ : 𝟙_ W ≅ O) (c : O ⟶ M) (e : M ⟶ O)
    (hc : q.coevaluation' = υ.hom ≫ c ≫ T.inv)
    (he : q.evaluation' = (β_ X Y).hom ≫ T.hom ≫ e ≫ υ.inv)
    {G₀ G₁ G₂ : V} (r : G₀ ⟶ G₁) (s : G₁ ⟶ G₂) (a₀ : G₀ ≅ 𝟙_ V) (n : G₁ ≅ A ⊗ B)
    (a₁ : G₂ ≅ 𝟙_ V) (hr : r ≫ n.hom = a₀.hom ≫ p.coevaluation')
    (hs : s ≫ a₁.hom = n.hom ≫ (β_ A B).hom ≫ p.evaluation') :
    ∃ (k₀ : F.obj G₀ ≅ O) (k₁ : F.obj G₁ ≅ M) (k₂ : F.obj G₂ ≅ O),
      F.map r ≫ k₁.hom = k₀.hom ≫ c ∧ F.map s ≫ k₂.hom = k₁.hom ≫ e := by
  obtain ⟨j, hj, hj'⟩ := exists_iso_tensor_of_map F p q i
  refine ⟨F.mapIso a₀ ≪≫ (Functor.Monoidal.εIso F).symm ≪≫ υ, F.mapIso n ≪≫ j ≪≫ T,
    F.mapIso a₁ ≪≫ (Functor.Monoidal.εIso F).symm ≪≫ υ, ?_, ?_⟩
  · simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.Monoidal.εIso_inv]
    rw [← Functor.map_comp_assoc, hr, Functor.map_comp_assoc, reassoc_of% hj, hc]
    simp
  · simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.Monoidal.εIso_inv]
    rw [← Functor.map_comp_assoc, hs, Functor.map_comp_assoc, ← reassoc_of% hj', he]
    simp

end Braided

end FusionFieldTheory.Boundary
