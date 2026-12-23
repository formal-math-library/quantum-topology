import Canon.Lemmas.Checks.LocalIdempotentCompletion
import Canon.Lemmas.FoamCategories.Sl2.FoamationUpToIso

/-!
# The foamation before idempotents are split

A 2-functor on the idempotent completion of a 2-category is isomorphic to the extension of a
2-functor by images of idempotents if and only if its restriction is isomorphic to the 2-functor
that is extended. So the 2-representations of skew Howe type are the 2-functors on `U̇_Q(sl_m)`
whose restriction to `U_Q(sl_m)` is isomorphic to the foamation there.

## Main results

* `FoamCat.Sl2.iconIsomorphic_imageLift_iff`: the extension is determined by the restriction.
* `FoamCat.Sl2.isSkewHowe_iff_categorifiedSl_foamation`: the 2-representations of skew Howe type are
  the 2-functors that restrict to the foamation on `U_Q(sl_m)`, up to isomorphism.
-/

open CategoryTheory Bicategory Supplements.SkewHowe Bicategory.LocalIdempotentCompletion
open Checks.LocalIdempotentCompletion Idempotents

set_option backward.isDefEq.respectTransparency false

namespace FoamCat.Sl2

universe w₁ w₂ v₁ v₂ u₁ u₂

section Cells

variable {C : Type*} [Bicategory C] {a b c : C} {p p₁ p₂ : a ⟶ b} {q q₁ q₂ : b ⟶ c}

/-- The comparisons with composites are compatible with an isomorphism of 2-functors that is
followed by the inclusions of images. -/
theorem comp_cells {r r₁ r₂ u u₁ : a ⟶ c} {s : r ⟶ r₁} {i : r₁ ⟶ r₂} {ι : r ⟶ u} {ι' : r₁ ⟶ u₁}
    {t : u ⟶ u₁} {μ : u ⟶ p ≫ q} {μ₁ : u₁ ⟶ p₁ ≫ q₁} {μ₂ : r₂ ⟶ p₂ ≫ q₂} {x : p ⟶ p₁}
    {y : q ⟶ q₁} {x₁ : p₁ ⟶ p₂} {y₁ : q₁ ⟶ q₂} (h₁ : ι ≫ t = s ≫ ι')
    (h₂ : t ≫ μ₁ = μ ≫ x ▷ q ≫ p₁ ◁ y) (h₃ : i ≫ μ₂ = (ι' ≫ μ₁) ≫ p₁ ◁ y₁ ≫ x₁ ▷ q₂) :
    (s ≫ i) ≫ μ₂ = (ι ≫ μ) ≫ (x ≫ x₁) ▷ q ≫ p₂ ◁ (y ≫ y₁) := by
  rw [Category.assoc, h₃, Category.assoc, ← reassoc_of% h₁, reassoc_of% h₂]
  simp [whisker_exchange, whisker_exchange_assoc]

/-- The comparisons with composites are compatible with an isomorphism of 2-functors between the
inclusions of images and the projections to them. -/
theorem comp_cells_image {p₃ : a ⟶ b} {q₃ : b ⟶ c} {u u₁ u₂ u₃ : a ⟶ c} {i : u ⟶ u₁} {x : p ⟶ p₁}
    {y : q ⟶ q₁} {μ : u ⟶ p ≫ q} {μ₁ : u₁ ⟶ p₁ ≫ q₁} {t : u₁ ⟶ u₂} {x₁ : p₁ ⟶ p₂}
    {y₁ : q₁ ⟶ q₂} {μ₂ : u₂ ⟶ p₂ ≫ q₂} {e : u₂ ⟶ u₃} {x₂ : p₂ ⟶ p₃} {y₂ : q₂ ⟶ q₃}
    {μ₃ : u₃ ⟶ p₃ ≫ q₃} (h₁ : i ≫ μ₁ = μ ≫ x ▷ q ≫ p₁ ◁ y)
    (h₂ : t ≫ μ₂ = μ₁ ≫ x₁ ▷ q₁ ≫ p₂ ◁ y₁) (h₃ : e ≫ μ₃ = μ₂ ≫ x₂ ▷ q₂ ≫ p₃ ◁ y₂) :
    (i ≫ t ≫ e) ≫ μ₃ = μ ≫ (x ≫ x₁ ≫ x₂) ▷ q ≫ p₃ ◁ (y ≫ y₁ ≫ y₂) := by
  simp only [Category.assoc]
  rw [h₃, reassoc_of% h₂, reassoc_of% h₁]
  simp [whisker_exchange_assoc]

end Cells

section General

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- **A 2-functor on the idempotent completion is isomorphic to the extension of a 2-functor by
images of idempotents if and only if its restriction is isomorphic to that 2-functor.** -/
theorem iconIsomorphic_imageLift_iff (F : Pseudofunctor B D)
    (S : ∀ {a b : LocalIdempotentCompletion B} (P : a ⟶ b), IdempotentImage F P.p)
    {Φ : Pseudofunctor (LocalIdempotentCompletion B) D} :
    IconIsomorphic Φ (imageLift F S) ↔ IconIsomorphic ((inclusion B).comp Φ) F := by
  obtain ⟨⟨⟨⟨obj, map⟩, map₂⟩, h₁, h₂⟩, mapId, mapComp, h₃, h₄, h₅, h₆, h₇⟩ := Φ
  have map₂_id {a b : LocalIdempotentCompletion B} (P : a ⟶ b) : map₂ (𝟙 P) = 𝟙 (map P) := h₁ P
  have map₂_comp {a b : LocalIdempotentCompletion B} {P Q R : a ⟶ b} (φ : P ⟶ Q) (ψ : Q ⟶ R) :
      map₂ (φ ≫ ψ) = map₂ φ ≫ map₂ ψ := h₂ φ ψ
  have map₂_left {a b c : LocalIdempotentCompletion B} (P : a ⟶ b) {Q R : b ⟶ c} (φ : Q ⟶ R) :
      map₂ (P ◁ φ) = (mapComp P Q).hom ≫ map P ◁ map₂ φ ≫ (mapComp P R).inv := h₃ P φ
  have map₂_right {a b c : LocalIdempotentCompletion B} {P Q : a ⟶ b} (φ : P ⟶ Q) (R : b ⟶ c) :
      map₂ (φ ▷ R) = (mapComp P R).hom ≫ map₂ φ ▷ map R ≫ (mapComp Q R).inv := h₄ φ R
  constructor
  · rintro ⟨h, θ, hid, hcomp⟩
    obtain rfl : obj = (imageLift F S).obj := funext h
    let σ {a b : LocalIdempotentCompletion B} (P : a ⟶ b) : map P ≅ (S P).obj := (θ a b).app P
    have key {a b : LocalIdempotentCompletion B} {P Q : a ⟶ b} (η : P ⟶ Q) :
        map₂ η ≫ (σ Q).hom = (σ P).hom ≫ (S P).mapHom (S Q) η.f := (θ a b).hom.naturality η
    refine ⟨fun _ => rfl, fun a b => NatIso.ofComponents (fun f =>
      σ ((inclusion B).map f) ≪≫ inclIso F (S ((inclusion B).map f))) fun {f g} η => ?_,
      fun a => ?_, fun {a b c} f g => ?_⟩
    · change map₂ ((inclusion B).map₂ η) ≫ (σ _).hom ≫ (S ((inclusion B).map g)).incl =
        ((σ _).hom ≫ (S ((inclusion B).map f)).incl) ≫ F.map₂ η
      rw [reassoc_of% key ((inclusion B).map₂ η), Category.assoc]
      exact congrArg (_ ≫ ·) (mapHom_incl F (S ((inclusion B).map f)) (S ((inclusion B).map g)) η)
    · change ((σ _).hom ≫ (S ((inclusion B).map (𝟙 a))).incl) ≫ (F.mapId a).hom =
        map₂ (𝟙 _) ≫ (mapId ((inclusion B).obj a)).hom
      rw [map₂_id, Category.id_comp, Category.assoc]
      exact hid ((inclusion B).obj a)
    · exact comp_cells (key ((inclusion B).mapComp f g).hom)
        (hcomp ((inclusion B).map f) ((inclusion B).map g))
        (mapHom_compIso F (S ((inclusion B).map f)) (S ((inclusion B).map g))
          (S ((inclusion B).map f ≫ (inclusion B).map g)) (S ((inclusion B).map (f ≫ g))))
  · rintro ⟨h, θ, hid, hcomp⟩
    obtain rfl : obj = (imageLift F S).obj := funext fun a => h a.as
    let τ {a b : B} (f : a ⟶ b) : map ((inclusion B).map f) ≅ F.map f := (θ a b).app f
    have key {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
        map₂ ((inclusion B).map₂ η) ≫ (τ g).hom = (τ f).hom ≫ F.map₂ η := (θ a b).hom.naturality η
    refine ⟨fun _ => rfl, fun a b => NatIso.ofComponents (fun P =>
      { hom := map₂ (incl P) ≫ (τ P.X).hom ≫ (S P).proj
        inv := (S P).incl ≫ (τ P.X).inv ≫ map₂ (proj P)
        hom_inv_id := ?_
        inv_hom_id := ?_ }) fun {P Q} φ => ?_, fun a => ?_, fun {a b c} P Q => ?_⟩
    · simp only [Category.assoc]
      rw [reassoc_of% (S P).proj_incl, ← reassoc_of% key P.p, Iso.hom_inv_id_assoc, ← map₂_comp,
        ← map₂_comp, reassoc_of% incl_map₂ P, incl_proj, map₂_id]
      rfl
    · simp only [Category.assoc]
      rw [← reassoc_of% map₂_comp, proj_incl, reassoc_of% key P.p, Iso.inv_hom_id_assoc,
        (S P).map₂_proj, (S P).incl_proj]
      rfl
    · change map₂ φ ≫ map₂ (incl Q) ≫ (τ Q.X).hom ≫ (S Q).proj =
        (map₂ (incl P) ≫ (τ P.X).hom ≫ (S P).proj) ≫ (S P).incl ≫ F.map₂ φ.f ≫ (S Q).proj
      simp only [Category.assoc]
      rw [reassoc_of% (S P).proj_incl, ← F.map₂_comp_assoc, Karoubi.p_comp, ← reassoc_of% key φ.f,
        ← reassoc_of% map₂_comp, ← reassoc_of% map₂_comp, incl_naturality]
    · change (map₂ (incl (𝟙 a)) ≫ (τ (𝟙 a.as)).hom ≫ (S (𝟙 a)).proj) ≫ (S (𝟙 a)).unitIso.hom =
        (mapId a).hom
      have h : (S (𝟙 a)).proj ≫ (S (𝟙 a)).unitIso.hom = (F.mapId a.as).hom := by
        simp [IdempotentImage.unitIso, reassoc_of% (S (𝟙 a)).proj_incl]
      have h' : (τ (𝟙 a.as)).hom ≫ (F.mapId a.as).hom = map₂ (𝟙 _) ≫ (mapId a).hom := hid a.as
      rw [Category.assoc, Category.assoc, h, h', map₂_id, Category.id_comp]
      exact (congrArg (· ≫ _) (map₂_id (𝟙 a))).trans (Category.id_comp _)
    · refine comp_cells_image (μ₁ := map₂ ((inclusion B).mapComp P.X Q.X).hom ≫
        (mapComp ((inclusion B).map P.X) ((inclusion B).map Q.X)).hom) ?_ (hcomp P.X Q.X) ?_
      · rw [← reassoc_of% map₂_comp, incl_comp, map₂_comp, map₂_right, map₂_left]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
        rfl
      · change (S (P ≫ Q)).proj ≫ (S (P ≫ Q)).incl ≫ (F.mapComp P.X Q.X).hom ≫
          hcomp₂ (S P).proj (S Q).proj = (F.mapComp P.X Q.X).hom ≫ hcomp₂ (S P).proj (S Q).proj
        rw [reassoc_of% (S (P ≫ Q)).proj_incl]
        refine (congrArg (· ≫ _) (map₂_hcomp₂ F P.p Q.p)).trans ?_
        simp [hcomp₂_comp_hcomp₂]

end General

variable {m N : ℕ} {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)}

/-- **The 2-representations of skew Howe type are the 2-functors whose restriction to `U_Q(sl_m)` is
isomorphic to the foamation there.** -/
theorem isSkewHowe_iff_categorifiedSl_foamation : IsSkewHowe true N Φ ↔
    IconIsomorphic ((inclusion (CategorifiedSl ℤ m)).comp Φ) (CategorifiedSl.foamation N).1 :=
  isSkewHowe_iff_foamation.trans
    (iconIsomorphic_imageLift_iff (CategorifiedSl.foamation N).1 (splitting N))

end FoamCat.Sl2
