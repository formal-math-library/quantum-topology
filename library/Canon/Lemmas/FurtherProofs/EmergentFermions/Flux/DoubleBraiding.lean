/-
Endomorphisms of the unit passing the points of a braided category.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.PointPassing
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Passing by the double braiding

Let the points of an object `a` be a braided monoidal category, on which the endomorphisms of the
unit act by a braided functor.  Then the double braiding lets these endomorphisms pass `a`.

## Main result

* `FurtherProofs.EmergentFermions.exists_pointPassing`
-/

universe w v v₁ u u₁

open CategoryTheory

namespace FurtherProofs.EmergentFermions

section Double

open MonoidalCategory

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] [BraidedCategory P]

/-- The double braiding. -/
private def twist (x z : P) : x ⊗ z ≅ x ⊗ z := β_ x z ≪≫ β_ z x

/-- The braiding of the first two factors. -/
private def swap (x y z : P) : x ⊗ y ⊗ z ≅ y ⊗ x ⊗ z :=
  (α_ x y z).symm ≪≫ whiskerRightIso (β_ x y) z ≪≫ α_ y x z

private theorem twist_inv_naturality_left {x y : P} (f : x ⟶ y) (z : P) :
    f ▷ z ≫ (twist y z).inv = (twist x z).inv ≫ f ▷ z := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  simp [twist]

private theorem twist_inv_naturality_right (x : P) {y z : P} (f : y ⟶ z) :
    x ◁ f ≫ (twist x z).inv = (twist x y).inv ≫ x ◁ f := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  simp [twist]

private theorem twist_inv_tensor_right (x y z : P) : (twist x (y ⊗ z)).inv =
    (swap y x z).inv ≫ y ◁ (twist x z).inv ≫ (swap x y z).inv := by
  have h : twist x (y ⊗ z) = swap x y z ≪≫ whiskerLeftIso y (twist x z) ≪≫ swap y x z :=
    Iso.ext (by simp [twist, swap])
  simpa using congrArg Iso.inv h

private theorem twist_inv_tensor_left (x y z : P) :
    (α_ x y z).inv ≫ (twist (x ⊗ y) z).inv ≫ (α_ x y z).hom =
      x ◁ (twist y z).inv ≫ (swap y x z).inv ≫ y ◁ (twist x z).inv ≫ (swap y x z).hom := by
  have h := BraidedCategory.braiding_naturality_right y (twist x z).hom
  rw [BraidedCategory.braiding_tensor_right_hom] at h
  have h1 := congrArg (fun f => (α_ x y z).inv ≫ (β_ y x).inv ▷ z ≫ (α_ y x z).hom ≫ f ≫
    (α_ x z y).hom ≫ x ◁ (β_ z y).hom) h
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    inv_hom_whiskerRight_assoc] at h1
  have h2 : (α_ x y z).symm ≪≫ twist (x ⊗ y) z ≪≫ α_ x y z = (swap y x z).symm ≪≫
      whiskerLeftIso y (twist x z) ≪≫ swap y x z ≪≫ whiskerLeftIso x (twist y z) :=
    Iso.ext (by simpa [twist, swap] using h1.symm)
  simpa using congrArg Iso.inv h2

private theorem braiding_comp_braiding_eq_id {x : P} {f : x ⟶ x}
    (h : ∀ z, (twist x z).inv = f ▷ z) (z : P) : (β_ x z).hom ≫ (β_ z x).hom = 𝟙 _ := by
  have h1 : twist x (𝟙_ P) = Iso.refl _ := Iso.ext (by simp [twist])
  have h2 := h (𝟙_ P)
  rw [h1, Iso.refl_inv, whiskerRight_id, ← Iso.inv_comp_eq, Category.comp_id,
    Iso.eq_comp_inv, Iso.inv_hom_id] at h2
  have h3 := (twist x z).hom_inv_id
  rwa [h, ← h2, id_whiskerRight, Category.comp_id] at h3

end Double

section Points

open Bicategory MonoidalCategory
open Functor.LaxMonoidal

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {P : Type u₁}
  [Category.{v₁} P] [MonoidalCategory P] [BraidedCategory P]

/-- **Passing by the double braiding.**  Let the points of `a` be the braided monoidal category `P`,
on which the endomorphisms of the unit act by the braided functor `F`.  Then these pass `a`, and if
`p` passes all points by an automorphism of `p`, then `F p` is transparent. -/
theorem exists_pointPassing {θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅
      MC.tensorUnit.rApp MC.tensorUnit.unit} {a : M}
    (F : EndMonoidal MC.tensorUnit.unit ⥤ P) [F.Monoidal]
    (hF : ∀ p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit,
      μ F p q ≫ F.map (X := p ≫ q) (Y := q ≫ p) (MC.tensorUnit.endSwap θ p q).hom =
        (β_ (F.obj p) (F.obj q)).hom ≫ μ F q p)
    (Φ : (MC.tensorUnit.unit ⟶ a) ⥤ P) [Φ.IsEquivalence]
    (m : ∀ (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (g : MC.tensorUnit.unit ⟶ a),
      F.obj p ⊗ Φ.obj g ≅ Φ.obj (p ≫ g))
    (hl : ∀ {p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit} (η : p ⟶ q)
      (g : MC.tensorUnit.unit ⟶ a),
      F.map (X := p) (Y := q) η ▷ Φ.obj g ≫ (m q g).hom = (m p g).hom ≫ Φ.map (η ▷ g))
    (hr : ∀ (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) {g g' : MC.tensorUnit.unit ⟶ a}
      (ζ : g ⟶ g'), F.obj p ◁ Φ.map ζ ≫ (m p g').hom = (m p g).hom ≫ Φ.map (p ◁ ζ))
    (ha : ∀ (p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (g : MC.tensorUnit.unit ⟶ a),
      μ F p q ▷ Φ.obj g ≫ (m (p ≫ q) g).hom ≫ Φ.map (α_ p q g).hom =
        (MonoidalCategory.associator _ _ _).hom ≫ F.obj p ◁ (m q g).hom ≫ (m p (q ≫ g)).hom) :
    ∃ σ : PointPassing θ a, ∀ (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (τ : p ≅ p),
      (∀ g, (σ.pass p g).hom = τ.hom ▷ g) →
        ∀ z : P, (β_ (F.obj p) z).hom ≫ (β_ z (F.obj p)).hom = 𝟙 _ := by
  let S (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (g : MC.tensorUnit.unit ⟶ a) :
      p ≫ g ≅ p ≫ g := Φ.preimageIso ((m p g).symm ≪≫ (twist (F.obj p) (Φ.obj g)).symm ≪≫ m p g)
  have hS (p g) : (m p g).hom ≫ Φ.map (S p g).hom =
      (twist (F.obj p) (Φ.obj g)).inv ≫ (m p g).hom := by
    simp [S]
  -- the endomorphisms `p` and `q` at a point
  let n (p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (g : MC.tensorUnit.unit ⟶ a) :
      F.obj p ⊗ F.obj q ⊗ Φ.obj g ≅ Φ.obj (p ≫ q ≫ g) :=
    MonoidalCategory.whiskerLeftIso _ (m q g) ≪≫ m p (q ≫ g)
  have hn (p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (g : MC.tensorUnit.unit ⟶ a) :
      (n p q g).hom ≫ Φ.map (α_ p q g).inv =
        (MonoidalCategory.associator _ _ _).inv ≫ μ F p q ▷ Φ.obj g ≫ (m (p ≫ q) g).hom := by
    rw [Iso.eq_inv_comp]
    simp only [n, Iso.trans_hom, MonoidalCategory.whiskerLeftIso_hom, Category.assoc]
    rw [← reassoc_of% (ha p q g), ← Φ.map_comp, Iso.hom_inv_id, Φ.map_id, Category.comp_id]
  have hs (p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (g : MC.tensorUnit.unit ⟶ a) :
      (n p q g).hom ≫ Φ.map ((α_ p q g).inv ≫ (MC.tensorUnit.endSwap θ p q).hom ▷ g ≫
        (α_ q p g).hom) = (swap _ _ _).hom ≫ (n q p g).hom := by
    rw [Φ.map_comp, reassoc_of% (hn p q g), Φ.map_comp, ← reassoc_of% (hl _ g),
      ← MonoidalCategory.comp_whiskerRight_assoc, hF, MonoidalCategory.comp_whiskerRight_assoc, ha]
    simp [swap, n]
  have hs' (p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (g : MC.tensorUnit.unit ⟶ a) :
      (n q p g).hom ≫ Φ.map ((α_ q p g).inv ≫ (MC.tensorUnit.endSwap θ p q).inv ▷ g ≫
        (α_ p q g).hom) = (swap _ _ _).inv ≫ (n p q g).hom := by
    rw [Iso.eq_inv_comp, ← reassoc_of% (hs p q g), ← Φ.map_comp]
    simp
  have hm (p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (g : MC.tensorUnit.unit ⟶ a) :
      (n p q g).hom ≫ Φ.map (p ◁ (S q g).hom) =
        F.obj p ◁ (twist (F.obj q) (Φ.obj g)).inv ≫ (n p q g).hom := by
    simp only [n, Iso.trans_hom, MonoidalCategory.whiskerLeftIso_hom, Category.assoc]
    rw [← hr, ← MonoidalCategory.whiskerLeft_comp_assoc, hS,
      MonoidalCategory.whiskerLeft_comp_assoc]
  refine ⟨⟨S, fun {p q} η g => Φ.map_injective ?_, fun p g g' ζ => Φ.map_injective ?_,
    fun p q g => Φ.map_injective ?_, fun p q g => Φ.map_injective ?_⟩, fun p τ hτ z => ?_⟩
  · rw [← cancel_epi (m p g).hom, Φ.map_comp, Φ.map_comp, ← reassoc_of% (hl η g), hS,
      reassoc_of% (hS p g), ← hl, reassoc_of% (twist_inv_naturality_left _ (Φ.obj g))]
  · rw [← cancel_epi (m p g).hom, Φ.map_comp, Φ.map_comp, ← reassoc_of% (hr p ζ), hS,
      reassoc_of% (hS p g), ← hr, reassoc_of% (twist_inv_naturality_right (F.obj p) (Φ.map ζ))]
  · have h1 : (n p q g).hom ≫ Φ.map (S p (q ≫ g)).hom =
        (twist (F.obj p) (F.obj q ⊗ Φ.obj g)).inv ≫ (n p q g).hom := by
      simp only [n, Iso.trans_hom, MonoidalCategory.whiskerLeftIso_hom, Category.assoc]
      rw [hS, reassoc_of% (twist_inv_naturality_right (F.obj p) (m q g).hom)]
    have h2 := hs' q p g
    have h3 := hs' p q g
    simp only [Φ.map_comp] at h2 h3 ⊢
    rw [← cancel_epi (n p q g).hom, h1, reassoc_of% h2, reassoc_of% (hm q p g), h3,
      twist_inv_tensor_right]
    simp only [Category.assoc]
  · have h1 := hs' q p g
    have h2 := hs q p g
    simp only [Φ.map_comp] at h1 h2 ⊢
    rw [← cancel_epi (Φ.map (α_ p q g).inv), ← cancel_epi (n p q g).hom,
      ← cancel_mono (Φ.map (α_ p q g).hom)]
    simp only [Category.assoc, Iso.map_inv_hom_id_assoc]
    rw [reassoc_of% (hm p q g), reassoc_of% h1, reassoc_of% (hm q p g), h2, reassoc_of% (hn p q g),
      reassoc_of% (hS (p ≫ q) g),
      reassoc_of% (twist_inv_naturality_left (y := F.obj (p ≫ q)) (μ F p q) (Φ.obj g)), ha]
    have h3 := congrArg (fun f => f ≫ (n p q g).hom)
      (twist_inv_tensor_left (F.obj p) (F.obj q) (Φ.obj g))
    simpa only [n, Iso.trans_hom, MonoidalCategory.whiskerLeftIso_hom, Category.assoc] using h3
  · have h1 (g : MC.tensorUnit.unit ⟶ a) : (twist (F.obj p) (Φ.obj g)).inv =
        F.map (X := p) (Y := p) τ.hom ▷ Φ.obj g := by
      rw [← cancel_mono (m p g).hom, ← hS, hl, hτ]
    exact braiding_comp_braiding_eq_id (fun z => by
      rw [← cancel_epi (F.obj p ◁ (Φ.objObjPreimageIso z).hom), twist_inv_naturality_right, h1,
        MonoidalCategory.whisker_exchange]) z
end Points

end FurtherProofs.EmergentFermions
