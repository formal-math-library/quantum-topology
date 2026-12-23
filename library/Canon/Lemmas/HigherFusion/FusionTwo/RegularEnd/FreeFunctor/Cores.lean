/-
The equations of a free module 2-functor over plain cells.
-/
import Canon.Lemmas.Bicategory.InverseSquare

/-!
# The equations of a free module 2-functor over plain cells

The associahedron and the unit equation of an action say that two pasted squares differ by
2-cells between their legs. Read backwards on the inverse squares, this is each of the two
equations of the free module 2-functor.

* `HigherFusion.core_associahedron_legsComm`, `HigherFusion.core_freeAssocAxiom`: associativity.
* `CategoryTheory.Bicategory.mapUnitIso_pasteUnit`: pseudofunctors preserve pasted units.
* `CategoryTheory.Bicategory.pasteUnit_map_pasteUnit`: the units of the triple edges agree.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {D : Type u₁} [Bicategory.{w₁, v₁} D]

/-- The image of a pasted unit is the pasting of the images. -/
theorem mapUnitIso_pasteUnit (T : D ⥤ᵖ B) {b c d : D} {z₂ : b ⟶ c} {w₂ : c ⟶ b} {z₃ : c ⟶ d}
    {w₃ : d ⟶ c} (η₂ : 𝟙 b ≅ z₂ ≫ w₂) (η₃ : 𝟙 c ≅ z₃ ≫ w₃) :
    (T.mapUnitIso (pasteUnit η₂ η₃)).hom ≫ (T.mapComp z₂ z₃).hom ▷ T.map (w₃ ≫ w₂) ≫
        (T.map z₂ ≫ T.map z₃) ◁ (T.mapComp w₃ w₂).hom =
      (pasteUnit (T.mapUnitIso η₂) (T.mapUnitIso η₃)).hom := by
  have hl : T.map₂ (λ_ w₂).inv ≫ (T.mapComp (𝟙 c) w₂).hom =
      (λ_ (T.map w₂)).inv ≫ (T.mapId c).inv ▷ T.map w₂ := by
    rw [← cancel_epi (T.map₂ (λ_ w₂).hom), ← Category.assoc, ← T.map₂_comp, Iso.hom_inv_id,
      T.map₂_id, Category.id_comp, T.map₂_left_unitor]
    simp
  have hα : ∀ {p q r o : D} (f : p ⟶ q) (g : q ⟶ r) (k : r ⟶ o),
      T.map₂ (α_ f g k).inv = (T.mapComp f (g ≫ k)).hom ≫ T.map f ◁ (T.mapComp g k).hom ≫
        (α_ _ _ _).inv ≫ (T.mapComp f g).inv ▷ T.map k ≫ (T.mapComp (f ≫ g) k).inv := by
    intro p q r o f g k
    rw [← cancel_mono (T.map₂ (α_ f g k).hom), ← T.map₂_comp, Iso.inv_hom_id, T.map₂_id,
      T.map₂_associator]
    simp
  simp only [pasteUnit, Pseudofunctor.mapUnitIso, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, whiskerLeftIso_hom, whiskerRightIso_hom,
    T.map₂_whisker_left, T.map₂_whisker_right, hα, T.map₂_associator, Category.assoc,
    Iso.inv_hom_id_assoc, Bicategory.whiskerLeft_comp, whiskerLeft_inv_hom_assoc]
  simp only [← Bicategory.whiskerLeft_comp_assoc, reassoc_of% hl]
  simp

/-- The image of a pasted unit pasted to a unit, against the units pasted from the left. -/
theorem pasteUnit_map_pasteUnit (T : D ⥤ᵖ B) {a : B} {b c d : D} {x : a ⟶ T.obj b}
    {y : T.obj b ⟶ a} {z₂ : b ⟶ c} {w₂ : c ⟶ b} {z₃ : c ⟶ d} {w₃ : d ⟶ c}
    (η₁ : 𝟙 a ≅ x ≫ y) (η₂ : 𝟙 b ≅ z₂ ≫ w₂) (η₃ : 𝟙 c ≅ z₃ ≫ w₃) :
    (pasteUnit η₁ (T.mapUnitIso (pasteUnit η₂ η₃))).hom ≫
        (whiskerLeftIso x (T.mapComp z₂ z₃) ≪≫ (α_ x (T.map z₂) (T.map z₃)).symm).hom ▷
          (T.map (w₃ ≫ w₂) ≫ y) ≫
        ((x ≫ T.map z₂) ≫ T.map z₃) ◁
          (whiskerRightIso (T.mapComp w₃ w₂) y ≪≫ α_ (T.map w₃) (T.map w₂) y).hom =
      (pasteUnit (pasteUnit η₁ (T.mapUnitIso η₂)) (T.mapUnitIso η₃)).hom := by
  have h := mapUnitIso_pasteUnit T η₂ η₃
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = η₁.hom ⊗≫ x ◁ ((T.mapUnitIso (pasteUnit η₂ η₃)).hom ≫
          (T.mapComp z₂ z₃).hom ▷ T.map (w₃ ≫ w₂) ≫
          (T.map z₂ ≫ T.map z₃) ◁ (T.mapComp w₃ w₂).hom) ▷ y ⊗≫ 𝟙 _ := by
      generalize T.mapUnitIso (pasteUnit η₂ η₃) = ζ
      simp only [pasteUnit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory
    _ = _ := by
      rw [h]
      simp only [pasteUnit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory

end CategoryTheory.Bicategory

namespace HigherFusion

variable {B : Type u} [Bicategory.{w, v} B]

/-- The associahedron as a commuting pair of 2-cells between the legs of two pasted squares. -/
theorem core_associahedron_legsComm {o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ p₁ p₂ p₃ p₄ p₅ : B}
    {u₁ : o₁ ⟶ o₂} {u₂ : o₂ ⟶ o₃} {u₀ : o₁ ⟶ o₄} {u₃ : o₄ ⟶ o₅} {u₄ : o₅ ⟶ o₃}
    {l : o₁ ⟶ p₁} {m₁ : o₂ ⟶ o₆} {m₂ : o₆ ⟶ p₂} {r₁ : o₃ ⟶ o₇} {r₂ : o₇ ⟶ o₈} {r₃ : o₈ ⟶ p₃}
    {R : o₇ ⟶ p₃} {v₁ : p₁ ⟶ p₂} {v₂ : p₂ ⟶ p₃} {j : o₆ ⟶ o₈} {k : o₄ ⟶ p₄} {v₀ : p₁ ⟶ p₄}
    {g₁ : o₅ ⟶ o₉} {g₂ : o₉ ⟶ p₅} {i : o₉ ⟶ o₇} {v₃ : p₄ ⟶ p₅} {v₄ : p₅ ⟶ p₃}
    (π₁ : u₁ ≫ m₁ ≫ m₂ ≅ l ≫ v₁) (π₂ : u₂ ≫ r₁ ≫ r₂ ≅ m₁ ≫ j) (N : j ≫ r₃ ≅ m₂ ≫ v₂)
    (π₃ : u₃ ≫ g₁ ≫ g₂ ≅ k ≫ v₃) (N₄ : u₄ ≫ r₁ ≅ g₁ ≫ i) (P : i ≫ R ≅ g₂ ≫ v₄)
    (e : R ≅ r₂ ≫ r₃) (n₀ : u₀ ≫ k ≅ l ≫ v₀)
    (σ : u₀ ≫ u₃ ≫ u₄ ⟶ u₁ ≫ u₂) (τ : v₀ ≫ v₃ ≫ v₄ ⟶ v₁ ≫ v₂)
    (h : σ ▷ (r₁ ≫ r₂ ≫ r₃) ⊗≫ u₁ ◁ π₂.hom ▷ r₃ ⊗≫ u₁ ◁ m₁ ◁ N.hom ⊗≫ π₁.hom ▷ v₂ =
      𝟙 _ ⊗≫ (u₀ ≫ u₃) ◁ N₄.hom ▷ (r₂ ≫ r₃) ⊗≫
        (u₀ ≫ u₃ ≫ g₁) ◁ (i ◁ e.inv ≫ P.hom) ⊗≫ u₀ ◁ π₃.hom ▷ v₄ ⊗≫
        n₀.hom ▷ (v₃ ≫ v₄) ⊗≫ l ◁ τ ⊗≫ 𝟙 _) :
    LegsComm
      (sqVPaste n₀ (sqVPaste π₃ (conjSquare (pasteNat N₄ P) (Iso.refl (g₁ ≫ g₂))
        (whiskerLeftIso r₁ e ≪≫ (α_ r₁ r₂ r₃).symm))))
      (sqVPaste π₁ (pasteNat π₂ N)) σ τ := by
  simp only [LegsComm, sqVPaste, pasteNat, conjSquare, Iso.trans_hom, Iso.symm_hom,
    Iso.symm_inv, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Iso.refl_hom, id_whiskerRight, Category.comp_id]
  calc
    _ = 𝟙 _ ⊗≫ (σ ▷ (r₁ ≫ r₂ ≫ r₃) ⊗≫ u₁ ◁ π₂.hom ▷ r₃ ⊗≫ u₁ ◁ m₁ ◁ N.hom ⊗≫
          π₁.hom ▷ v₂) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (u₀ ≫ u₃) ◁ (N₄.hom ▷ (r₂ ≫ r₃) ≫ (g₁ ≫ i) ◁ e.inv) ⊗≫
          (u₀ ≫ u₃ ≫ g₁) ◁ P.hom ⊗≫ u₀ ◁ π₃.hom ▷ v₄ ⊗≫ n₀.hom ▷ (v₃ ≫ v₄) ⊗≫ l ◁ τ ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The associativity equation of the free module 2-functor from the legs of the inverse
squares. -/
theorem core_freeAssocAxiom {o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ p₁ p₂ p₃ p₄ p₅ : B}
    {u₁ : o₁ ⟶ o₂} {u₂ : o₂ ⟶ o₃} {u₀ : o₁ ⟶ o₄} {u₃ : o₄ ⟶ o₅} {u₄ : o₅ ⟶ o₃}
    {v₁ : p₁ ⟶ p₂} {v₂ : p₂ ⟶ p₃} {v₀ v₀' : p₁ ⟶ p₄} {v₃ : p₄ ⟶ p₅} {v₄ : p₅ ⟶ p₃}
    {y : p₁ ⟶ o₁} {w₁ : p₂ ⟶ o₆} {w₂ : o₆ ⟶ o₂} {q₃ : p₃ ⟶ o₈} {q₂ : o₈ ⟶ o₇} {q₁ : o₇ ⟶ o₃}
    {k' : p₄ ⟶ o₄} {g₂' : p₅ ⟶ o₉} {g₁' : o₉ ⟶ o₅} {i : o₉ ⟶ o₇} {j : o₆ ⟶ o₈}
    {Q : p₃ ⟶ o₇}
    (Z₁ : v₁ ≫ w₁ ≫ w₂ ≅ y ≫ u₁) (Z₂ : j ≫ q₂ ≫ q₁ ≅ w₂ ≫ u₂) (N' : v₂ ≫ q₃ ≅ w₁ ≫ j)
    (Zχ₀ : v₀' ≫ k' ≅ y ≫ u₀) (ι₀ : v₀' ≅ v₀) (Z₃ : v₃ ≫ g₂' ≫ g₁' ≅ k' ≫ u₃)
    (Zχ₄ : i ≫ q₁ ≅ g₁' ≫ u₄) (P' : v₄ ≫ Q ≅ g₂' ≫ i) (f : Q ≅ q₃ ≫ q₂)
    (σ : u₀ ≫ u₃ ≫ u₄ ⟶ u₁ ≫ u₂) (τ : v₀ ≫ v₃ ≫ v₄ ⟶ v₁ ≫ v₂)
    (h : LegsComm
      (sqVPaste (whiskerRightIso ι₀.symm k' ≪≫ Zχ₀)
        (sqVPaste Z₃ (conjSquare (pasteNat P' Zχ₄) (Iso.refl (g₂' ≫ g₁'))
          (whiskerRightIso f q₁ ≪≫ α_ q₃ q₂ q₁))))
      (sqVPaste Z₁ (pasteNat N' Z₂)) τ σ) :
    𝟙 _ ⊗≫ (Zχ₀.inv ≫ ι₀.hom ▷ k') ▷ (u₃ ≫ u₄) ⊗≫ v₀ ◁ Z₃.inv ▷ u₄ ⊗≫
        (v₀ ≫ v₃ ≫ g₂') ◁ Zχ₄.inv ⊗≫ (v₀ ≫ v₃) ◁ (P'.inv ≫ v₄ ◁ f.hom) ▷ q₁ ⊗≫
        τ ▷ (q₃ ≫ q₂ ≫ q₁) ⊗≫ 𝟙 (v₁ ≫ v₂ ≫ q₃ ≫ q₂ ≫ q₁) =
      𝟙 (y ≫ u₀ ≫ u₃ ≫ u₄) ⊗≫ y ◁ σ ⊗≫ Z₁.inv ▷ u₂ ⊗≫ (v₁ ≫ w₁) ◁ Z₂.inv ⊗≫
        v₁ ◁ N'.inv ▷ (q₂ ≫ q₁) ⊗≫ 𝟙 _ := by
  let L := sqVPaste (whiskerRightIso ι₀.symm k' ≪≫ Zχ₀)
    (sqVPaste Z₃ (conjSquare (pasteNat P' Zχ₄) (Iso.refl (g₂' ≫ g₁'))
      (whiskerRightIso f q₁ ≪≫ α_ q₃ q₂ q₁)))
  let R := sqVPaste Z₁ (pasteNat N' Z₂)
  have e : L.inv ≫ τ ▷ (q₃ ≫ q₂ ≫ q₁) = y ◁ σ ≫ R.inv := by
    rw [← cancel_mono R.hom, Category.assoc]
    unfold LegsComm at h
    rw [h]
    simp [L, R]
  calc
    _ = 𝟙 _ ⊗≫ (L.inv ≫ τ ▷ (q₃ ≫ q₂ ≫ q₁)) ⊗≫ 𝟙 _ := by
      simp only [L, sqVPaste, pasteNat, conjSquare, Iso.trans_inv, Iso.symm_inv,
        whiskerRightIso_inv, whiskerLeftIso_inv, Iso.trans_hom, whiskerRightIso_hom,
        Iso.refl_inv, id_whiskerRight, Category.id_comp]
      bicategory
    _ = _ := by
      rw [e]
      simp only [R, sqVPaste, pasteNat, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv,
        whiskerLeftIso_inv]
      bicategory

end HigherFusion
