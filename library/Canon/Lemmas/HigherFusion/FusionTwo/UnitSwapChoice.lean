/-
The interchange of endomorphisms of the unit does not depend on the identification of the unitors.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.UnitBraidedFusion

/-!
# Independence of the identification of the two unitors

Two identifications of the left and right unitor at the unit differ by an automorphism of the
right unitor, which is a scalar of the unit; scalars pass through the interchange, so the
interchange is the same for both.

## Main results

* `HigherFusion.UnitBraiding.endSwap_eq_endSwap`: `endSwap` does not depend on the choice.
-/

universe w v u

open CategoryTheory Bicategory

namespace HigherFusion.UnitBraiding

variable {M : Type u} [Bicategory.{w, v} M]

/-- A 2-endomorphism of one leg of an adjoint equivalence is a whiskered 2-endomorphism of an
identity. -/
theorem exists_whiskerLeft_eq {a b : M} (e : Bicategory.Equivalence a b) (z : e.inv ⟶ e.inv) :
    ∃ ζ : 𝟙 a ⟶ 𝟙 a, z = (ρ_ e.inv).inv ≫ e.inv ◁ ζ ≫ (ρ_ e.inv).hom := by
  refine ⟨e.unit.hom ≫ e.hom ◁ z ≫ e.unit.inv, ?_⟩
  symm
  have ht : (ρ_ e.inv).inv ≫ e.inv ◁ e.unit.hom =
      (λ_ e.inv).inv ≫ e.counit.inv ▷ e.inv ≫ (α_ _ _ _).hom := by
    have h := e.right_triangle_hom
    simp only [rightZigzag] at h
    calc _ = 𝟙 _ ⊗≫ e.inv ◁ e.unit.hom ⊗≫
          (e.counit.hom ≫ e.counit.inv) ▷ e.inv ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ (e.inv ◁ e.unit.hom ⊗≫ e.counit.hom ▷ e.inv) ⊗≫
          e.counit.inv ▷ e.inv ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [h]; bicategory
  have ht' : e.inv ◁ e.unit.inv ≫ (ρ_ e.inv).hom =
      (α_ _ _ _).inv ≫ e.counit.hom ▷ e.inv ≫ (λ_ e.inv).hom := by
    have h := congrArg (fun m => e.inv ◁ e.unit.inv ≫ (ρ_ e.inv).hom ≫ m) ht
    simp only [Iso.hom_inv_id_assoc, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id,
      Bicategory.whiskerLeft_id] at h
    rw [← cancel_mono (λ_ e.inv).inv, ← cancel_mono (e.counit.inv ▷ e.inv),
      ← cancel_mono (α_ e.inv e.hom e.inv).hom]
    simp only [Category.assoc]
    rw [← h]
    simp
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% ht, ht']
  calc _ = 𝟙 _ ⊗≫ e.counit.inv ▷ e.inv ⊗≫
        ((e.inv ≫ e.hom) ◁ z ≫ e.counit.hom ▷ e.inv) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (e.counit.inv ≫ e.counit.hom) ▷ e.inv ⊗≫ 𝟙 b ◁ z ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A scalar of the unit passes through a square. -/
theorem whiskerLeft_square {a b : M} {r : b ⟶ a} {x : b ⟶ b} {g : a ⟶ a} {ζ : 𝟙 a ⟶ 𝟙 a}
    (hζ : (ρ_ g).inv ≫ g ◁ ζ ≫ (ρ_ g).hom = (λ_ g).inv ≫ ζ ▷ g ≫ (λ_ g).hom)
    (L : x ≫ r ⟶ r ≫ g) :
    L ≫ ((ρ_ r).inv ≫ r ◁ ζ ≫ (ρ_ r).hom) ▷ g =
      x ◁ ((ρ_ r).inv ≫ r ◁ ζ ≫ (ρ_ r).hom) ≫ L := by
  calc _ = L ≫ r ◁ ((λ_ g).inv ≫ ζ ▷ g ≫ (λ_ g).hom) := by bicategory
    _ = 𝟙 _ ⊗≫ (L ▷ 𝟙 a ≫ (r ≫ g) ◁ ζ) ⊗≫ 𝟙 _ := by rw [← hζ]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

variable {S : TensorAssociator M} (U : TensorUnit S)

/-- The squares of the left unitor read on the right one do not depend on the identification. -/
theorem leftSquare_eq (θ θ' : U.lApp U.unit ≅ U.rApp U.unit) (g : U.unit ⟶ U.unit) :
    (leftSquare U θ' g).hom = (leftSquare U θ g).hom := by
  obtain ⟨ζ, hζ⟩ := exists_whiskerLeft_eq (unitEquivalence U) (θ.inv ≫ θ'.hom)
  have hscalar : (ρ_ g).inv ≫ g ◁ ζ ≫ (ρ_ g).hom = (λ_ g).inv ≫ ζ ▷ g ≫ (λ_ g).hom := by
    let _ := endSwapBraided U θ
    have hn : g ◁ ζ ≫ (U.endSwap θ g (𝟙 U.unit)).hom =
        (U.endSwap θ g (𝟙 U.unit)).hom ≫ ζ ▷ g :=
      BraidedCategory.braiding_naturality_right (C := EndMonoidal U.unit) g ζ
    have hu : (U.endSwap θ g (𝟙 U.unit)).hom = (ρ_ g).hom ≫ (λ_ g).inv :=
      braiding_tensorUnit_right (C := EndMonoidal U.unit) g
    rw [hu] at hn
    rw [Category.assoc] at hn
    have := (ρ_ g).inv ≫= hn =≫ (λ_ g).hom
    simpa using this
  have key := whiskerLeft_square hscalar (leftSquare U θ g).hom
  change _ ◁ θ'.inv ≫ _ ≫ θ'.hom ▷ g = _ ◁ θ.inv ≫ _ ≫ θ.hom ▷ g
  have h₁ : (ρ_ (unitEquivalence U).inv).inv ≫ (unitEquivalence U).inv ◁ ζ ≫ (ρ_ _).hom =
      θ.inv ≫ θ'.hom := hζ.symm
  erw [h₁] at key
  have key' : (S.tensorHom (𝟙 U.unit) g ◁ θ.inv ≫ (U.lNat g).hom ≫ θ.hom ▷ g) ≫
        (θ.inv ≫ θ'.hom) ▷ g =
      S.tensorHom (𝟙 U.unit) g ◁ (θ.inv ≫ θ'.hom) ≫
        (S.tensorHom (𝟙 U.unit) g ◁ θ.inv ≫ (U.lNat g).hom ≫ θ.hom ▷ g) := key
  change S.tensorHom (𝟙 U.unit) g ◁ θ'.inv ≫ (U.lNat g).hom ≫ θ'.hom ▷ g =
    S.tensorHom (𝟙 U.unit) g ◁ θ.inv ≫ (U.lNat g).hom ≫ θ.hom ▷ g
  rw [← cancel_epi (S.tensorHom (𝟙 U.unit) g ◁ (θ.inv ≫ θ'.hom)), ← key']
  simp

/-- **The interchange does not depend on the identification of the unitors.** -/
theorem endSwap_eq_endSwap (θ θ' : U.lApp U.unit ≅ U.rApp U.unit) (f g : EndMonoidal U.unit) :
    U.endSwap θ' f g = U.endSwap θ f g := by
  have h := leftSquare_eq U θ θ' g
  apply Iso.ext
  rw [endSwap_eq, endSwap_eq, endTensorRightFirst_inv U θ, endTensorRightFirst_inv U θ', h]
  congr 1
  refine congrArg (fun m => _ ≫ _ ≫ _ ≫ U.rInvApp U.unit ◁ m) ?_
  have hi : U.endTensorLeftFirst θ' f g = U.endTensorLeftFirst θ f g := by
    rw [← Iso.symm_eq_iff]
    apply Iso.ext
    simp only [Iso.symm_hom]
    rw [endTensorLeftFirst_inv U θ, endTensorLeftFirst_inv U θ', h]
  rw [hi]

end HigherFusion.UnitBraiding
