/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Bicategory/NaturalTransformation/Pseudo.lean
  Copyright (c) 2024 Calle Sönne. Authors: Calle Sönne
-/
/-
Identities between pasted squares, for composites of comparisons of homomorphisms.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism

/-!
# Pasting squares with images of squares

For homomorphisms `H : M → M′` and `K : M′ → M″` between bicategories with tensor products, the
composite of comparisons `χ_K` and `K(χ_H)` has as naturality squares the pastings `pasteNat` of
those of `χ_K` with the images `K.mapSquare` of those of `χ_H`. This file proves the laws of a
transformation for these squares, in both directions, the modification laws of the pasted units
and counits, and the triangle identity between them. `SymBicatComp.aux2_IsoNat` says that a 2-cell
is natural between two squares; the associators, the comparisons of pseudofunctors and the
naturality cells of transformations are.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace SymBicatComp

section Generic

variable {B : Type*} [Bicategory B] {C : Type*} [Bicategory C] {F G : B ⥤ᵖ C}

/-- The law `naturality_naturality` of a strong transformation, for given components and
naturality cells. -/
def NatNat (app : ∀ a, F.obj a ⟶ G.obj a)
    (nat : ∀ {a b : B} (f : a ⟶ b), F.map f ≫ app b ≅ app a ≫ G.map f) : Prop :=
  ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g),
    F.map₂ η ▷ app b ≫ (nat g).hom = (nat f).hom ≫ app a ◁ G.map₂ η

/-- The law `naturality_id` of a strong transformation, for given components and naturality
cells. -/
def NatId (app : ∀ a, F.obj a ⟶ G.obj a)
    (nat : ∀ {a b : B} (f : a ⟶ b), F.map f ≫ app b ≅ app a ≫ G.map f) : Prop :=
  ∀ a : B, (nat (𝟙 a)).hom ≫ app a ◁ (G.mapId a).hom =
    (F.mapId a).hom ▷ app a ≫ (λ_ (app a)).hom ≫ (ρ_ (app a)).inv

/-- The law `naturality_comp` of a strong transformation, for given components and naturality
cells. -/
def NatComp (app : ∀ a, F.obj a ⟶ G.obj a)
    (nat : ∀ {a b : B} (f : a ⟶ b), F.map f ≫ app b ≅ app a ≫ G.map f) : Prop :=
  ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
    (nat (f ≫ g)).hom ≫ app a ◁ (G.mapComp f g).hom =
      (F.mapComp f g).hom ▷ app c ≫ (α_ _ _ _).hom ≫ F.map f ◁ (nat g).hom ≫
        (α_ _ _ _).inv ≫ (nat f).hom ▷ G.map g ≫ (α_ _ _ _).hom

/-- The naturality condition of `StrongTrans.isoMk` for componentwise isomorphisms `e`. -/
def ModNat {η θ : F ⟶ G} (e : ∀ a, η.app a ≅ θ.app a) : Prop :=
  ∀ {a b : B} (f : a ⟶ b),
    F.map f ◁ (e b).hom ≫ (θ.naturality f).hom =
      (η.naturality f).hom ≫ (e a).hom ▷ G.map f

/-- Pasting is natural: two squares natural in their vertical 1-cells paste to a natural
square. -/
theorem core_pasteNat_natural {a b c a' b' c' : C} {u u' : a ⟶ a'} {v v' : b ⟶ b'}
    {w w' : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'}
    (p : u ⟶ u') (q : v ⟶ v') (r : w ⟶ w') {n₁ : u ≫ x₁' ≅ x₁ ≫ v}
    {n₁' : u' ≫ x₁' ≅ x₁ ≫ v'}
    {n₂ : v ≫ x₂' ≅ x₂ ≫ w} {n₂' : v' ≫ x₂' ≅ x₂ ≫ w'}
    (h₁ : p ▷ x₁' ≫ n₁'.hom = n₁.hom ≫ x₁ ◁ q) (h₂ : q ▷ x₂' ≫ n₂'.hom = n₂.hom ≫ x₂ ◁ r) :
    p ▷ (x₁' ≫ x₂') ≫ (pasteNat n₁' n₂').hom = (pasteNat n₁ n₂).hom ≫ (x₁ ≫ x₂) ◁ r := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h₁,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, h₂]
  simp

/-- `mapSquare` preserves naturality of squares in their vertical 1-cells. -/
theorem core_mapSquare_natural (K : B ⥤ᵖ C) {a b c d : B} {p p' : a ⟶ b}
    {x' : b ⟶ d} {x : a ⟶ c} {q q' : c ⟶ d} {n : p ≫ x' ≅ x ≫ q} {n' : p' ≫ x' ≅ x ≫ q'}
    (s : p ⟶ p') (t : q ⟶ q') (h : s ▷ x' ≫ n'.hom = n.hom ≫ x ◁ t) :
    K.map₂ s ▷ K.map x' ≫ (K.mapSquare n').hom =
      (K.mapSquare n).hom ≫ K.map x ◁ K.map₂ t := by
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom]
  have e₁ : K.map₂ s ▷ K.map x' ≫ (K.mapComp p' x').inv =
      (K.mapComp p x').inv ≫ K.map₂ (s ▷ x') := by
    simp [Pseudofunctor.map₂_whisker_right]
  have e₂ : K.map₂ (x ◁ t) ≫ (K.mapComp x q').hom =
      (K.mapComp x q).hom ≫ K.map x ◁ K.map₂ t := by
    simp [Pseudofunctor.map₂_whisker_left]
  simp only [PrelaxFunctor.map₂Iso, Functor.mapIso_hom, PrelaxFunctor.mapFunctor_map,
    Category.assoc]
  rw [reassoc_of% e₁, ← K.map₂_comp_assoc, h, K.map₂_comp_assoc, e₂]

/-- The image of an inverse associator under a pseudofunctor. -/
theorem core_map₂_associator_inv (T : B ⥤ᵖ C)
    {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    T.map₂ (α_ f g h).inv = (T.mapComp f (g ≫ h)).hom ≫ T.map f ◁ (T.mapComp g h).hom ≫
      (α_ _ _ _).inv ≫ (T.mapComp f g).inv ▷ T.map h ≫ (T.mapComp (f ≫ g) h).inv := by
  rw [← cancel_mono (T.map₂ (α_ f g h).hom), ← T.map₂_comp, Iso.inv_hom_id, T.map₂_id,
    T.map₂_associator]
  simp

/-- A pseudofunctor carries an identity between pastings of squares to the identity between the
pastings of their `mapSquare`s. -/
theorem core_mapSquare_law (K : B ⥤ᵖ C) {a b a' b' d e d' e' : B}
    {u : a ⟶ d} {x₁ : a ⟶ b} {x₁' : d ⟶ e} {v : b ⟶ e}
    {u' : a' ⟶ d'} {y₁ : a' ⟶ b'} {y₁' : d' ⟶ e'} {v' : b' ⟶ e'}
    {X : a ⟶ a'} {W : b ⟶ b'} {Z : d ⟶ d'} {Z₁ : e ⟶ e'}
    {P : u ≫ x₁' ≅ x₁ ≫ v} {P' : u' ≫ y₁' ≅ y₁ ≫ v'} {Bn : X ≫ u' ≅ u ≫ Z}
    {No : Z ≫ y₁' ≅ x₁' ≫ Z₁} {N : X ≫ y₁ ≅ x₁ ≫ W} {M : W ≫ v' ≅ v ≫ Z₁}
    (h : X ◁ P'.hom ≫ (pasteNat N M).hom = (pasteNat Bn No).hom ≫ P.hom ▷ Z₁) :
    K.map X ◁ (K.mapSquare P').hom ≫ (pasteNat (K.mapSquare N) (K.mapSquare M)).hom =
      (pasteNat (K.mapSquare Bn) (K.mapSquare No)).hom ≫ (K.mapSquare P).hom ▷ K.map Z₁ := by
  have e₁ : K.map X ◁ (K.mapSquare P').hom ≫ (pasteNat (K.mapSquare N) (K.mapSquare M)).hom =
      (K.map X ◁ (K.mapComp u' y₁').inv ≫ (K.mapComp X (u' ≫ y₁')).inv) ≫
        K.map₂ (X ◁ P'.hom ≫ (pasteNat N M).hom) ≫
        ((K.mapComp (x₁ ≫ v) Z₁).hom ≫ (K.mapComp x₁ v).hom ▷ K.map Z₁) := by
    simp [pasteNat, Pseudofunctor.mapSquare, core_map₂_associator_inv]
  have e₂ : (pasteNat (K.mapSquare Bn) (K.mapSquare No)).hom ≫ (K.mapSquare P).hom ▷ K.map Z₁ =
      (K.map X ◁ (K.mapComp u' y₁').inv ≫ (K.mapComp X (u' ≫ y₁')).inv) ≫
        K.map₂ ((pasteNat Bn No).hom ≫ P.hom ▷ Z₁) ≫
        ((K.mapComp (x₁ ≫ v) Z₁).hom ≫ (K.mapComp x₁ v).hom ▷ K.map Z₁) := by
    simp [pasteNat, Pseudofunctor.mapSquare, core_map₂_associator_inv]
  rw [e₁, e₂, h]

/-- `mapSquare` of a composite homomorphism is the iterate of `mapSquare`. -/
theorem comp_mapSquare {D : Type*} [Bicategory D] (H : B ⥤ᵖ C) (K : C ⥤ᵖ D) {a b c d : B}
    {p : a ⟶ b} {x' : b ⟶ d} {x : a ⟶ c} {q : c ⟶ d} (n : p ≫ x' ≅ x ≫ q) :
    (H.comp K).mapSquare n = K.mapSquare (H.mapSquare n) := by
  apply Iso.ext
  change ((H.comp K).mapComp p x').inv ≫ (H.comp K).map₂ n.hom ≫ ((H.comp K).mapComp x q).hom =
    (K.mapComp _ _).inv ≫ K.map₂ ((H.mapComp p x').inv ≫ H.map₂ n.hom ≫ (H.mapComp x q).hom) ≫
      (K.mapComp _ _).hom
  change ((K.mapComp _ _).inv ≫ K.map₂ (H.mapComp p x').inv) ≫ K.map₂ (H.map₂ n.hom) ≫
    (K.map₂ (H.mapComp x q).hom ≫ (K.mapComp _ _).hom) = _
  simp

/-- Two pasting identities (rows) combine into the identity for the horizontally pasted
squares: the interchange behind the modification law of a composite of braid cells. -/
theorem core_grid {a b c a' b' c' d e g d' e' g' : C}
    {u : a ⟶ d} {v : b ⟶ e} {w : c ⟶ g} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₁' : d ⟶ e} {x₂' : e ⟶ g}
    {u' : a' ⟶ d'} {v' : b' ⟶ e'} {w' : c' ⟶ g'} {y₁ : a' ⟶ b'} {y₂ : b' ⟶ c'}
    {y₁' : d' ⟶ e'} {y₂' : e' ⟶ g'}
    {X : a ⟶ a'} {W₁ : b ⟶ b'} {W₂ : c ⟶ c'} {Z : d ⟶ d'} {Z₁ : e ⟶ e'} {Z₂ : g ⟶ g'}
    {P : u ≫ x₁' ≅ x₁ ≫ v} {Q : v ≫ x₂' ≅ x₂ ≫ w} {P' : u' ≫ y₁' ≅ y₁ ≫ v'}
    {Q' : v' ≫ y₂' ≅ y₂ ≫ w'} {B : X ≫ u' ≅ u ≫ Z} {N₁o : Z ≫ y₁' ≅ x₁' ≫ Z₁}
    {N₂o : Z₁ ≫ y₂' ≅ x₂' ≫ Z₂} {N₁ : X ≫ y₁ ≅ x₁ ≫ W₁} {M₁ : W₁ ≫ v' ≅ v ≫ Z₁}
    {N₂ : W₁ ≫ y₂ ≅ x₂ ≫ W₂} {M : W₂ ≫ w' ≅ w ≫ Z₂}
    (hK : X ◁ P'.hom ≫ (pasteNat N₁ M₁).hom = (pasteNat B N₁o).hom ≫ P.hom ▷ Z₁)
    (hH : W₁ ◁ Q'.hom ≫ (pasteNat N₂ M).hom = (pasteNat M₁ N₂o).hom ≫ Q.hom ▷ Z₂) :
    X ◁ (pasteNat P' Q').hom ≫ (pasteNat (pasteNat N₁ N₂) M).hom =
      (pasteNat B (pasteNat N₁o N₂o)).hom ≫ (pasteNat P Q).hom ▷ Z₂ := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at hK hH ⊢
  refine Eq.trans (b := 𝟙 (X ≫ u' ≫ y₁' ≫ y₂') ⊗≫ X ◁ P'.hom ▷ y₂' ⊗≫
      ((X ≫ y₁) ◁ Q'.hom ≫ N₁.hom ▷ (y₂ ≫ w')) ⊗≫ x₁ ◁ N₂.hom ▷ w' ⊗≫
      (x₁ ≫ x₂) ◁ M.hom ⊗≫ 𝟙 (((x₁ ≫ x₂) ≫ w) ≫ Z₂)) ?_ ?_
  · bicategory
  refine Eq.trans (b := 𝟙 (X ≫ u' ≫ y₁' ≫ y₂') ⊗≫ X ◁ P'.hom ▷ y₂' ⊗≫
      (N₁.hom ▷ (v' ≫ y₂') ≫ (x₁ ≫ W₁) ◁ Q'.hom) ⊗≫ x₁ ◁ N₂.hom ▷ w' ⊗≫
      (x₁ ≫ x₂) ◁ M.hom ⊗≫ 𝟙 (((x₁ ≫ x₂) ≫ w) ≫ Z₂)) ?_ ?_
  · rw [whisker_exchange N₁.hom Q'.hom]
  refine Eq.trans (b := 𝟙 (X ≫ u' ≫ y₁' ≫ y₂') ⊗≫
      (X ◁ P'.hom ≫ (α_ _ _ _).inv ≫ N₁.hom ▷ v' ≫ (α_ _ _ _).hom) ▷ y₂' ⊗≫
      x₁ ◁ (W₁ ◁ Q'.hom ≫ (α_ _ _ _).inv ≫ N₂.hom ▷ w' ≫ (α_ _ _ _).hom ≫ x₂ ◁ M.hom ≫
        (α_ _ _ _).inv) ⊗≫ 𝟙 (((x₁ ≫ x₂) ≫ w) ≫ Z₂)) ?_ ?_
  · bicategory
  refine Eq.trans (b := 𝟙 (X ≫ u' ≫ y₁' ≫ y₂') ⊗≫
      (X ◁ P'.hom ≫ (α_ _ _ _).inv ≫ N₁.hom ▷ v' ≫ (α_ _ _ _).hom) ▷ y₂' ⊗≫
      x₁ ◁ ((α_ _ _ _).inv ≫ M₁.hom ▷ y₂' ≫ (α_ _ _ _).hom ≫ v ◁ N₂o.hom ≫ (α_ _ _ _).inv ≫
        Q.hom ▷ Z₂) ⊗≫ 𝟙 (((x₁ ≫ x₂) ≫ w) ≫ Z₂)) ?_ ?_
  · rw [hH]
  refine Eq.trans (b := 𝟙 (X ≫ u' ≫ y₁' ≫ y₂') ⊗≫
      (X ◁ P'.hom ≫ (α_ _ _ _).inv ≫ N₁.hom ▷ v' ≫ (α_ _ _ _).hom ≫ x₁ ◁ M₁.hom ≫
        (α_ _ _ _).inv) ▷ y₂' ⊗≫ (x₁ ≫ v) ◁ N₂o.hom ⊗≫ x₁ ◁ Q.hom ▷ Z₂ ⊗≫
      𝟙 (((x₁ ≫ x₂) ≫ w) ≫ Z₂)) ?_ ?_
  · bicategory
  refine Eq.trans (b := 𝟙 (X ≫ u' ≫ y₁' ≫ y₂') ⊗≫
      ((α_ _ _ _).inv ≫ B.hom ▷ y₁' ≫ (α_ _ _ _).hom ≫ u ◁ N₁o.hom ≫ (α_ _ _ _).inv) ▷ y₂' ⊗≫
      (P.hom ▷ (Z₁ ≫ y₂') ≫ (x₁ ≫ v) ◁ N₂o.hom) ⊗≫ x₁ ◁ Q.hom ▷ Z₂ ⊗≫
      𝟙 (((x₁ ≫ x₂) ≫ w) ≫ Z₂)) ?_ ?_
  · rw [hK]; bicategory
  refine Eq.trans (b := 𝟙 (X ≫ u' ≫ y₁' ≫ y₂') ⊗≫
      ((α_ _ _ _).inv ≫ B.hom ▷ y₁' ≫ (α_ _ _ _).hom ≫ u ◁ N₁o.hom ≫ (α_ _ _ _).inv) ▷ y₂' ⊗≫
      ((u ≫ x₁') ◁ N₂o.hom ≫ P.hom ▷ (x₂' ≫ Z₂)) ⊗≫ x₁ ◁ Q.hom ▷ Z₂ ⊗≫
      𝟙 (((x₁ ≫ x₂) ≫ w) ≫ Z₂)) ?_ ?_
  · rw [← whisker_exchange P.hom N₂o.hom]
  bicategory

/-- The pasting identity behind `naturality_id` of a composite `χ_K ≫ K(χ_H)`, for plain cells:
the two unity laws, the naturality of `χ_K` at the unit comparisons of `H`, and the splitting
of the composite unit comparisons. -/
theorem core_natId {D : Type*} [Bicategory D] (K : C ⥤ᵖ D) {s : D} {p q : C}
    {κ : s ⟶ K.obj p} {h : p ⟶ q}
    {i i₀ : s ⟶ s} {j j₀ : p ⟶ p} {l : q ⟶ q}
    {N1 : i ≫ κ ≅ κ ≫ K.map j} {N1₀ : i₀ ≫ κ ≅ κ ≫ K.map j₀} {N2 : j ≫ h ≅ h ≫ l}
    {a : i ⟶ i₀} {c : j₀ ⟶ j} {φ : i₀ ⟶ 𝟙 s} {ψ : K.map j₀ ≅ 𝟙 (K.obj p)} {φ' : j ⟶ 𝟙 p}
    {ψ' : l ≅ 𝟙 q} {τ' : 𝟙 p ⟶ j₀} {Fid : i ⟶ 𝟙 s} {Gid : K.map l ⟶ 𝟙 (K.obj q)}
    (h1 : N1.hom = a ▷ κ ≫ N1₀.hom ≫ κ ◁ K.map₂ c)
    (h2 : N1₀.hom = φ ▷ κ ≫ (λ_ κ).hom ≫ (ρ_ κ).inv ≫ κ ◁ ψ.inv)
    (h3 : N2.hom = φ' ▷ h ≫ (λ_ h).hom ≫ (ρ_ h).inv ≫ h ◁ ψ'.inv)
    (hψ : ψ.inv = (K.mapId p).inv ≫ K.map₂ τ') (hτ : τ' ≫ c ≫ φ' = 𝟙 (𝟙 p))
    (hF : Fid = a ≫ φ) (hG : Gid = K.map₂ ψ'.hom ≫ (K.mapId q).hom) :
    (pasteNat N1 (K.mapSquare N2)).hom ≫ (κ ≫ K.map h) ◁ Gid =
      Fid ▷ (κ ≫ K.map h) ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  have e : K.map₂ τ' ▷ K.map h ≫ K.map₂ c ▷ K.map h ≫ (K.mapComp j h).inv ≫
      K.map₂ (φ' ▷ h) = (K.mapComp (𝟙 p) h).inv := by
    rw [Pseudofunctor.map₂_whisker_right]
    simp only [Iso.inv_hom_id_assoc]
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← K.map₂_comp, ← K.map₂_comp,
      Category.assoc, hτ, K.map₂_id, id_whiskerRight, Category.id_comp]
  have e' : K.map₂ (h ◁ ψ'.inv) ≫ (K.mapComp h l).hom ≫ K.map h ◁ K.map₂ ψ'.hom =
      (K.mapComp h (𝟙 q)).hom := by
    rw [Pseudofunctor.map₂_whisker_left]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← whiskerLeft_comp, ← K.map₂_comp, Iso.inv_hom_id, K.map₂_id, whiskerLeft_id,
      Category.comp_id]
  have e'' : (K.mapId p).inv ▷ K.map h ≫ (K.mapComp (𝟙 p) h).inv ≫ K.map₂ (λ_ h).hom ≫
      K.map₂ (ρ_ h).inv ≫ (K.mapComp h (𝟙 q)).hom ≫ K.map h ◁ (K.mapId q).hom =
      (λ_ (K.map h)).hom ≫ (ρ_ (K.map h)).inv := by
    have hρ : K.map₂ (ρ_ h).inv =
        (ρ_ (K.map h)).inv ≫ K.map h ◁ (K.mapId q).inv ≫ (K.mapComp h (𝟙 q)).inv := by
      rw [← cancel_epi (K.map₂ (ρ_ h).hom), ← K.map₂_comp]
      simp [Pseudofunctor.map₂_right_unitor]
    simp [Pseudofunctor.map₂_left_unitor, hρ]
  have hm : (K.mapSquare N2).hom = (K.mapComp j h).inv ≫ K.map₂ (φ' ▷ h) ≫
      K.map₂ (λ_ h).hom ≫ K.map₂ (ρ_ h).inv ≫ K.map₂ (h ◁ ψ'.inv) ≫ (K.mapComp h l).hom := by
    simp [Pseudofunctor.mapSquare, h3]
  subst hF hG
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, hm,
    h1, h2, hψ]
  refine Eq.trans (b := 𝟙 _ ⊗≫ (a ▷ κ ≫ φ ▷ κ) ▷ K.map h ⊗≫ κ ◁ ((K.mapId p).inv ▷ K.map h ≫
      (K.map₂ τ' ▷ K.map h ≫ K.map₂ c ▷ K.map h ≫ (K.mapComp j h).inv ≫ K.map₂ (φ' ▷ h)) ≫
      K.map₂ (λ_ h).hom ≫ K.map₂ (ρ_ h).inv ≫ (K.map₂ (h ◁ ψ'.inv) ≫ (K.mapComp h l).hom ≫
      K.map h ◁ K.map₂ ψ'.hom) ≫ K.map h ◁ (K.mapId q).hom) ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [e, e', ← Category.assoc (K.mapComp (𝟙 p) h).inv]
  simp only [Category.assoc]
  rw [e'']
  bicategory

/-- The pasting identity behind `naturality_id` of a composite `K(χ•_H) ≫ χ•_K`, for plain
cells: the mirror image of `core_natId`. -/
theorem core_natId' {D : Type*} [Bicategory D] (K : C ⥤ᵖ D) {s : D} {p q : C}
    {h : p ⟶ q} {κ : K.obj q ⟶ s} {j : p ⟶ p} {l l₀ : q ⟶ q} {i i₀ : s ⟶ s}
    {N2 : j ≫ h ≅ h ≫ l} {N1 : K.map l ≫ κ ≅ κ ≫ i} {N1₀ : K.map l₀ ≫ κ ≅ κ ≫ i₀}
    {c : l ⟶ l₀} {a : i₀ ⟶ i} {φ : i₀ ≅ 𝟙 s} {ψ : K.map l₀ ≅ 𝟙 (K.obj q)} {φ' : j ≅ 𝟙 p}
    {ψ' : l ≅ 𝟙 q} {τ : l₀ ⟶ 𝟙 q} {Fid : K.map j ⟶ 𝟙 (K.obj p)} {Gid : i ⟶ 𝟙 s}
    (h1 : N1.hom = K.map₂ c ▷ κ ≫ N1₀.hom ≫ κ ◁ a)
    (h2 : N1₀.hom = ψ.hom ▷ κ ≫ (λ_ κ).hom ≫ (ρ_ κ).inv ≫ κ ◁ φ.inv)
    (h3 : N2.hom = φ'.hom ▷ h ≫ (λ_ h).hom ≫ (ρ_ h).inv ≫ h ◁ ψ'.inv)
    (hψ : ψ.hom = K.map₂ τ ≫ (K.mapId q).hom) (hψ' : c ≫ τ = ψ'.hom)
    (hF : Fid = K.map₂ φ'.hom ≫ (K.mapId p).hom) (hG : a ≫ Gid = φ.hom) :
    (pasteNat (K.mapSquare N2) N1).hom ≫ (K.map h ≫ κ) ◁ Gid =
      Fid ▷ (K.map h ≫ κ) ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  have eR : K.map₂ (h ◁ ψ'.inv) ≫ (K.mapComp h l).hom ≫ K.map h ◁ (K.map₂ c ≫ ψ.hom) =
      (K.mapComp h (𝟙 q)).hom ≫ K.map h ◁ (K.mapId q).hom := by
    rw [hψ, Pseudofunctor.map₂_whisker_left]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← whiskerLeft_comp, ← K.map₂_comp_assoc, ← K.map₂_comp_assoc, Category.assoc, hψ',
      Iso.inv_hom_id, K.map₂_id, Category.id_comp]
  have eL : (K.mapComp j h).inv ≫ K.map₂ (φ'.hom ▷ h) ≫ K.map₂ (λ_ h).hom =
      (K.map₂ φ'.hom ≫ (K.mapId p).hom) ▷ K.map h ≫ (λ_ _).hom := by
    simp [Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_left_unitor]
  have eρ : K.map₂ (ρ_ h).inv ≫ (K.mapComp h (𝟙 q)).hom ≫ K.map h ◁ (K.mapId q).hom =
      (ρ_ (K.map h)).inv := by
    have hρ : K.map₂ (ρ_ h).inv =
        (ρ_ (K.map h)).inv ≫ K.map h ◁ (K.mapId q).inv ≫ (K.mapComp h (𝟙 q)).inv := by
      rw [← cancel_epi (K.map₂ (ρ_ h).hom), ← K.map₂_comp]
      simp [Pseudofunctor.map₂_right_unitor]
    simp [hρ]
  have eG : φ.inv ≫ a ≫ Gid = 𝟙 _ := by rw [hG, Iso.inv_hom_id]
  have hm : (K.mapSquare N2).hom = (K.mapComp j h).inv ≫ K.map₂ (φ'.hom ▷ h) ≫
      K.map₂ (λ_ h).hom ≫ K.map₂ (ρ_ h).inv ≫ K.map₂ (h ◁ ψ'.inv) ≫ (K.mapComp h l).hom := by
    simp [Pseudofunctor.mapSquare, h3]
  subst hF
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, hm,
    h1, h2]
  refine Eq.trans (b := 𝟙 _ ⊗≫
      ((K.mapComp j h).inv ≫ K.map₂ (φ'.hom ▷ h) ≫ K.map₂ (λ_ h).hom) ▷ κ ⊗≫
      (K.map₂ (ρ_ h).inv ≫ (K.map₂ (h ◁ ψ'.inv) ≫ (K.mapComp h l).hom ≫
        K.map h ◁ (K.map₂ c ≫ ψ.hom))) ▷ κ ⊗≫
      K.map h ◁ ((λ_ κ).hom ≫ (ρ_ κ).inv ≫ κ ◁ (φ.inv ≫ a ≫ Gid)) ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [eR, eL, eρ, eG]
  bicategory

/-- The pasting identity behind `naturality_comp` of a composite `χ_K ≫ K(χ_H)`, for plain
cells: the two composition laws, the naturality of `χ_K` at the composition comparisons of `H`,
and the splitting of the composite composition comparisons. -/
theorem core_natComp {D : Type*} [Bicategory D] (K : C ⥤ᵖ D) {s₁ s₂ s₃ : D}
    {p₁ p₂ p₃ q₁ q₂ q₃ : C}
    {κ₁ : s₁ ⟶ K.obj p₁} {κ₂ : s₂ ⟶ K.obj p₂} {κ₃ : s₃ ⟶ K.obj p₃}
    {h₁ : p₁ ⟶ q₁} {h₂ : p₂ ⟶ q₂} {h₃ : p₃ ⟶ q₃}
    {i_f : s₁ ⟶ s₂} {i_g : s₂ ⟶ s₃} {i_c i_fg : s₁ ⟶ s₃}
    {j_f : p₁ ⟶ p₂} {j_g : p₂ ⟶ p₃} {j_c j_fg : p₁ ⟶ p₃}
    {l_f : q₁ ⟶ q₂} {l_g : q₂ ⟶ q₃} {l_fg : q₁ ⟶ q₃}
    {N1f : i_f ≫ κ₂ ≅ κ₁ ≫ K.map j_f} {N1g : i_g ≫ κ₃ ≅ κ₂ ≫ K.map j_g}
    {N1c : i_c ≫ κ₃ ≅ κ₁ ≫ K.map j_c} {N1fg : i_fg ≫ κ₃ ≅ κ₁ ≫ K.map j_fg}
    {N2f : j_f ≫ h₂ ≅ h₁ ≫ l_f} {N2g : j_g ≫ h₃ ≅ h₂ ≫ l_g} {N2fg : j_fg ≫ h₃ ≅ h₁ ≫ l_fg}
    {a : i_fg ⟶ i_c} {c : j_c ⟶ j_fg} {φ : i_c ⟶ i_f ≫ i_g}
    {ψ : K.map j_c ≅ K.map j_f ≫ K.map j_g}
    {φ' : j_fg ⟶ j_f ≫ j_g} {ψ' : l_fg ≅ l_f ≫ l_g} {τ' : j_f ≫ j_g ⟶ j_c}
    {Fmc : i_fg ⟶ i_f ≫ i_g} {Gmc : K.map l_fg ⟶ K.map l_f ≫ K.map l_g}
    (h1 : N1fg.hom = a ▷ κ₃ ≫ N1c.hom ≫ κ₁ ◁ K.map₂ c)
    (h2 : N1c.hom = φ ▷ κ₃ ≫ (α_ _ _ _).hom ≫ i_f ◁ N1g.hom ≫ (α_ _ _ _).inv ≫
      N1f.hom ▷ K.map j_g ≫ (α_ _ _ _).hom ≫ κ₁ ◁ ψ.inv)
    (h3 : N2fg.hom = φ' ▷ h₃ ≫ (α_ _ _ _).hom ≫ j_f ◁ N2g.hom ≫ (α_ _ _ _).inv ≫
      N2f.hom ▷ l_g ≫ (α_ _ _ _).hom ≫ h₁ ◁ ψ'.inv)
    (hψ : ψ.inv = (K.mapComp j_f j_g).inv ≫ K.map₂ τ') (hτ : τ' ≫ c ≫ φ' = 𝟙 _)
    (hF : Fmc = a ≫ φ) (hG : Gmc = K.map₂ ψ'.hom ≫ (K.mapComp l_f l_g).hom) :
    (pasteNat N1fg (K.mapSquare N2fg)).hom ≫ (κ₁ ≫ K.map h₁) ◁ Gmc =
      Fmc ▷ (κ₃ ≫ K.map h₃) ≫ (α_ _ _ _).hom ≫
        i_f ◁ (pasteNat N1g (K.mapSquare N2g)).hom ≫ (α_ _ _ _).inv ≫
        (pasteNat N1f (K.mapSquare N2f)).hom ▷ K.map l_g ≫ (α_ _ _ _).hom := by
  have hm : ∀ {x y z w} {p : x ⟶ y} {x' : y ⟶ w} {x'' : x ⟶ z} {q : z ⟶ w}
      (n : p ≫ x' ≅ x'' ≫ q), (K.mapSquare n).hom =
        (K.mapComp p x').inv ≫ K.map₂ n.hom ≫ (K.mapComp x'' q).hom := fun n => by
    simp [Pseudofunctor.mapSquare]
  have eA : K.map₂ τ' ≫ K.map₂ c ≫ K.map₂ φ' = 𝟙 _ := by
    rw [← K.map₂_comp, ← K.map₂_comp, hτ, K.map₂_id]
  have eB : K.map₂ ψ'.inv ≫ K.map₂ ψ'.hom = 𝟙 _ := by
    rw [← K.map₂_comp, Iso.inv_hom_id, K.map₂_id]
  subst hF hG
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, hm,
    h1, h2, h3, hψ, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator, core_map₂_associator_inv,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_inv_hom_assoc]
  refine Eq.trans (b := 𝟙 _ ⊗≫ (a ▷ κ₃ ≫ φ ▷ κ₃) ▷ K.map h₃ ⊗≫ (i_f ◁ N1g.hom) ▷ K.map h₃ ⊗≫
      N1f.hom ▷ K.map j_g ▷ K.map h₃ ⊗≫
      κ₁ ◁ ((K.mapComp j_f j_g).inv ≫ (K.map₂ τ' ≫ K.map₂ c ≫ K.map₂ φ') ≫
        (K.mapComp j_f j_g).hom) ▷ K.map h₃ ⊗≫
      κ₁ ◁ K.map j_f ◁ ((K.mapComp j_g h₃).inv ≫ K.map₂ N2g.hom ≫ (K.mapComp h₂ l_g).hom) ⊗≫
      κ₁ ◁ ((K.mapComp j_f h₂).inv ≫ K.map₂ N2f.hom ≫ (K.mapComp h₁ l_f).hom) ▷ K.map l_g ⊗≫
      κ₁ ◁ K.map h₁ ◁ ((K.mapComp l_f l_g).inv ≫ (K.map₂ ψ'.inv ≫ K.map₂ ψ'.hom) ≫
        (K.mapComp l_f l_g).hom) ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [eA, eB, Category.id_comp, Category.id_comp, Iso.inv_hom_id, Iso.inv_hom_id]
  refine Eq.trans (b := 𝟙 _ ⊗≫ (a ▷ κ₃ ≫ φ ▷ κ₃) ▷ K.map h₃ ⊗≫ (i_f ◁ N1g.hom) ▷ K.map h₃ ⊗≫
      (N1f.hom ▷ (K.map j_g ≫ K.map h₃) ≫
        (κ₁ ≫ K.map j_f) ◁
          ((K.mapComp j_g h₃).inv ≫ K.map₂ N2g.hom ≫ (K.mapComp h₂ l_g).hom)) ⊗≫
      κ₁ ◁ ((K.mapComp j_f h₂).inv ≫ K.map₂ N2f.hom ≫ (K.mapComp h₁ l_f).hom) ▷ K.map l_g ⊗≫
      𝟙 _) ?_ ?_
  · bicategory
  rw [← whisker_exchange]
  bicategory

end Generic

/-- A 2-cell `e : P ⟶ Q` (with `e'` on the lower row) is natural between the squares `n`, `m`
with the same vertical sides: whiskering it commutes with the squares. -/
def aux2_IsoNat {E : Type*} [Bicategory E] {a b a' b' : E} {u : a ⟶ a'} {v : b ⟶ b'}
    {P Q : a ⟶ b} {P' Q' : a' ⟶ b'} (n : u ≫ P' ≅ P ≫ v) (m : u ≫ Q' ≅ Q ≫ v) (e : P ⟶ Q)
    (e' : P' ⟶ Q') : Prop :=
  u ◁ e' ≫ m.hom = n.hom ≫ e ▷ v

/-- Natural 2-cells compose. -/
theorem aux2_comp {E : Type*} [Bicategory E] {a b a' b' : E} {u : a ⟶ a'} {v : b ⟶ b'}
    {P Q R : a ⟶ b} {P' Q' R' : a' ⟶ b'} {n : u ≫ P' ≅ P ≫ v} {m : u ≫ Q' ≅ Q ≫ v}
    {k : u ≫ R' ≅ R ≫ v} {e : P ⟶ Q} {e' : P' ⟶ Q'} {d : Q ⟶ R} {d' : Q' ⟶ R'}
    (h₁ : aux2_IsoNat n m e e') (h₂ : aux2_IsoNat m k d d') :
    aux2_IsoNat n k (e ≫ d) (e' ≫ d') := by
  unfold aux2_IsoNat at *
  rw [whiskerLeft_comp, Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc,
    comp_whiskerRight]

/-- The inverse of a natural invertible 2-cell is natural. -/
theorem aux2_inv {E : Type*} [Bicategory E] {a b a' b' : E} {u : a ⟶ a'} {v : b ⟶ b'}
    {P Q : a ⟶ b} {P' Q' : a' ⟶ b'} {n : u ≫ P' ≅ P ≫ v} {m : u ≫ Q' ≅ Q ≫ v} {e : P ≅ Q}
    {e' : P' ≅ Q'} (h : aux2_IsoNat n m e.hom e'.hom) : aux2_IsoNat m n e.inv e'.inv := by
  unfold aux2_IsoNat at *
  rw [← cancel_epi (u ◁ e'.hom), ← Category.assoc, ← whiskerLeft_comp, e'.hom_inv_id,
    whiskerLeft_id, Category.id_comp, reassoc_of% h, ← comp_whiskerRight, e.hom_inv_id,
    id_whiskerRight, Category.comp_id]

/-- Identity 2-cells are natural between equal squares. -/
theorem aux2_id {E : Type*} [Bicategory E] {a b a' b' : E} {u : a ⟶ a'} {v : b ⟶ b'}
    {P : a ⟶ b} {P' : a' ⟶ b'} (n : u ≫ P' ≅ P ≫ v) : aux2_IsoNat n n (𝟙 P) (𝟙 P') := by
  simp [aux2_IsoNat]

/-- Whiskering a natural 2-cell on the right by a square. -/
theorem aux2_whiskerRight {E : Type*} [Bicategory E] {a b c a' b' c' : E} {u : a ⟶ a'}
    {v : b ⟶ b'} {w : c ⟶ c'} {P Q : a ⟶ b} {P' Q' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'}
    {n : u ≫ P' ≅ P ≫ v} {m : u ≫ Q' ≅ Q ≫ v} {e : P ⟶ Q} {e' : P' ⟶ Q'}
    (q : v ≫ x₂' ≅ x₂ ≫ w) (h : aux2_IsoNat n m e e') :
    aux2_IsoNat (pasteNat n q) (pasteNat m q) (e ▷ x₂) (e' ▷ x₂') := by
  unfold aux2_IsoNat at *
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  refine Eq.trans (b := 𝟙 _ ⊗≫ (u ◁ e' ≫ m.hom) ▷ x₂' ⊗≫ Q ◁ q.hom ⊗≫ 𝟙 _) (by bicategory) ?_
  rw [h]
  refine Eq.trans (b := 𝟙 _ ⊗≫ n.hom ▷ x₂' ⊗≫ (e ▷ (v ≫ x₂') ≫ Q ◁ q.hom) ⊗≫ 𝟙 _)
    (by bicategory) ?_
  rw [← whisker_exchange]
  bicategory

/-- Whiskering a natural 2-cell on the left by a square. -/
theorem aux2_whiskerLeft {E : Type*} [Bicategory E] {a b c a' b' c' : E} {u : a ⟶ a'}
    {v : b ⟶ b'} {w : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {P Q : b ⟶ c} {P' Q' : b' ⟶ c'}
    {n : v ≫ P' ≅ P ≫ w} {m : v ≫ Q' ≅ Q ≫ w} {e : P ⟶ Q} {e' : P' ⟶ Q'}
    (q : u ≫ x₁' ≅ x₁ ≫ v) (h : aux2_IsoNat n m e e') :
    aux2_IsoNat (pasteNat q n) (pasteNat q m) (x₁ ◁ e) (x₁' ◁ e') := by
  unfold aux2_IsoNat at *
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  refine Eq.trans (b := 𝟙 _ ⊗≫ (q.hom ▷ P' ≫ (x₁ ≫ v) ◁ e') ⊗≫ x₁ ◁ m.hom ⊗≫ 𝟙 _)
    (by rw [← whisker_exchange]; bicategory) ?_
  refine Eq.trans (b := 𝟙 _ ⊗≫ q.hom ▷ P' ⊗≫ x₁ ◁ (v ◁ e' ≫ m.hom) ⊗≫ 𝟙 _) (by bicategory) ?_
  rw [h]
  bicategory

/-- Associators are natural between the two bracketings of a pasting of three squares. -/
theorem aux2_assoc {E : Type*} [Bicategory E] {a b c d a' b' c' d' : E} {u : a ⟶ a'}
    {v : b ⟶ b'} {w : c ⟶ c'} {z : d ⟶ d'} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d}
    {x₁' : a' ⟶ b'} {x₂' : b' ⟶ c'} {x₃' : c' ⟶ d'} (n₁ : u ≫ x₁' ≅ x₁ ≫ v)
    (n₂ : v ≫ x₂' ≅ x₂ ≫ w) (n₃ : w ≫ x₃' ≅ x₃ ≫ z) :
    aux2_IsoNat (pasteNat (pasteNat n₁ n₂) n₃) (pasteNat n₁ (pasteNat n₂ n₃))
      (α_ x₁ x₂ x₃).hom (α_ x₁' x₂' x₃').hom := by
  unfold aux2_IsoNat
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

/-- A pseudofunctor carries natural 2-cells to natural 2-cells. -/
theorem aux2_map₂ {E : Type*} [Bicategory E] {E' : Type*} [Bicategory E'] (K : E ⥤ᵖ E')
    {a b a' b' : E} {u : a ⟶ a'} {v : b ⟶ b'} {P Q : a ⟶ b} {P' Q' : a' ⟶ b'}
    {n : u ≫ P' ≅ P ≫ v} {m : u ≫ Q' ≅ Q ≫ v} {e : P ⟶ Q} {e' : P' ⟶ Q'}
    (h : aux2_IsoNat n m e e') :
    aux2_IsoNat (K.mapSquare n) (K.mapSquare m) (K.map₂ e) (K.map₂ e') := by
  unfold aux2_IsoNat at *
  have e₁ : K.map u ◁ K.map₂ e' ≫ (K.mapSquare m).hom =
      (K.mapComp u P').inv ≫ K.map₂ (u ◁ e' ≫ m.hom) ≫ (K.mapComp Q v).hom := by
    simp [Pseudofunctor.mapSquare, Pseudofunctor.map₂_whisker_left]
  have e₂ : (K.mapSquare n).hom ≫ K.map₂ e ▷ K.map v =
      (K.mapComp u P').inv ≫ K.map₂ (n.hom ≫ e ▷ v) ≫ (K.mapComp Q v).hom := by
    simp [Pseudofunctor.mapSquare, Pseudofunctor.map₂_whisker_right]
  rw [e₁, e₂, h]

/-- The composition comparison of a pseudofunctor is natural between the image of a pasting
and the pasting of the images. -/
theorem aux2_mapComp {E : Type*} [Bicategory E] {E' : Type*} [Bicategory E'] (K : E ⥤ᵖ E')
    {a b c a' b' c' : E} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} {x₁ : a ⟶ b}
    {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} (n₁ : u ≫ x₁' ≅ x₁ ≫ v)
    (n₂ : v ≫ x₂' ≅ x₂ ≫ w) :
    aux2_IsoNat (K.mapSquare (pasteNat n₁ n₂)) (pasteNat (K.mapSquare n₁) (K.mapSquare n₂))
      (K.mapComp x₁ x₂).hom (K.mapComp x₁' x₂').hom := by
  unfold aux2_IsoNat
  have hm : ∀ {x y z w} {p : x ⟶ y} {x' : y ⟶ w} {x'' : x ⟶ z} {q : z ⟶ w}
      (n : p ≫ x' ≅ x'' ≫ q), (K.mapSquare n).hom =
        (K.mapComp p x').inv ≫ K.map₂ n.hom ≫ (K.mapComp x'' q).hom := fun n => by
    simp [Pseudofunctor.mapSquare]
  simp only [hm, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator, core_map₂_associator_inv,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc,
    inv_hom_whiskerRight]
  bicategory

/-- The unit comparison of a pseudofunctor is natural between identity squares. -/
theorem aux2_mapId {E : Type*} [Bicategory E] {E' : Type*} [Bicategory E'] (K : E ⥤ᵖ E')
    {a b : E} (y : a ⟶ b) :
    aux2_IsoNat (idNat (K.map y)) (K.mapSquare (idNat y)) (K.mapId a).inv (K.mapId b).inv := by
  unfold aux2_IsoNat
  have hρ : K.map₂ (ρ_ y).hom =
      (K.mapComp y (𝟙 b)).hom ≫ K.map y ◁ (K.mapId b).hom ≫ (ρ_ (K.map y)).hom := by
    simp [Pseudofunctor.map₂_right_unitor]
  have hm : (K.mapSquare (idNat y)).hom =
      (K.mapComp y (𝟙 b)).inv ≫ K.map₂ (idNat y).hom ≫ (K.mapComp (𝟙 a) y).hom := by
    simp [Pseudofunctor.mapSquare]
  have hl : K.map₂ (λ_ y).inv =
      (λ_ (K.map y)).inv ≫ (K.mapId a).inv ▷ K.map y ≫ (K.mapComp (𝟙 a) y).inv := by
    rw [← cancel_epi (K.map₂ (λ_ y).hom), ← K.map₂_comp]
    simp [Pseudofunctor.map₂_left_unitor]
  rw [hm]
  simp [idNat, hρ, hl]

/-- The naturality cells of a strong transformation are natural between the two pastings of a
square with the naturality cells. -/
theorem aux2_strongNat {E : Type*} [Bicategory E] {E' : Type*} [Bicategory E'] {F G : E ⥤ᵖ E'}
    (θ : F ⟶ G) {a a' c c' : E} {p : a ⟶ a'} {x' : a' ⟶ c'} {x : a ⟶ c} {q : c ⟶ c'}
    (n : p ≫ x' ≅ x ≫ q) :
    aux2_IsoNat (pasteNat (F.mapSquare n) (θ.naturality q))
      (pasteNat (θ.naturality p) (G.mapSquare n)) (θ.naturality x).hom
      (θ.naturality x').hom := by
  unfold aux2_IsoNat
  have c₁ := θ.naturality_comp p x'
  have c₂ := θ.naturality_comp x q
  have nn := θ.naturality_naturality n.hom
  have hF : (F.mapSquare n).hom = (F.mapComp p x').inv ≫ F.map₂ n.hom ≫ (F.mapComp x q).hom := by
    simp [Pseudofunctor.mapSquare]
  have hG : (G.mapSquare n).hom = (G.mapComp p x').inv ≫ G.map₂ n.hom ≫ (G.mapComp x q).hom := by
    simp [Pseudofunctor.mapSquare]
  rw [← cancel_epi ((F.mapComp p x').hom ▷ θ.app c' ≫ (α_ _ _ _).hom)]
  simp only [pasteNat, hF, hG, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  refine Eq.trans (b := ((F.mapComp p x').hom ▷ θ.app c' ≫ (α_ _ _ _).hom ≫
      F.map p ◁ (θ.naturality x').hom ≫ (α_ _ _ _).inv ≫ (θ.naturality p).hom ▷ G.map x' ≫
      (α_ _ _ _).hom) ≫ θ.app a ◁ ((G.mapComp p x').inv ≫ G.map₂ n.hom ≫
      (G.mapComp x q).hom) ≫ (α_ _ _ _).inv) (by bicategory) ?_
  rw [← c₁]
  simp only [whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc]
  rw [← reassoc_of% nn]
  refine Eq.trans (b := F.map₂ n.hom ▷ θ.app c' ≫ ((θ.naturality (x ≫ q)).hom ≫
      θ.app a ◁ (G.mapComp x q).hom) ≫ (α_ _ _ _).inv) (by simp) ?_
  rw [c₂]
  simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc,
    hom_inv_whiskerRight_assoc]
  bicategory

/-- Natural 2-cells may be transported along equalities of the squares. -/
theorem aux2_congr {E : Type*} [Bicategory E] {a b a' b' : E} {u : a ⟶ a'} {v : b ⟶ b'}
    {P Q : a ⟶ b} {P' Q' : a' ⟶ b'} {n n₀ : u ≫ P' ≅ P ≫ v} {m m₀ : u ≫ Q' ≅ Q ≫ v}
    {e : P ⟶ Q} {e' : P' ⟶ Q'} (hn : n₀.hom = n.hom) (hm : m₀.hom = m.hom)
    (h : aux2_IsoNat n₀ m₀ e e') : aux2_IsoNat n m e e' := by
  unfold aux2_IsoNat at *
  rw [← hn, ← hm, h]

/-- The left unitor of an identity is natural between an identity square and its pasting with
itself. -/
theorem aux2_unitor {E : Type*} [Bicategory E] {a b : E} (y : a ⟶ b) :
    aux2_IsoNat (idNat y) (pasteNat (idNat y) (idNat y)) (λ_ (𝟙 a)).inv (λ_ (𝟙 b)).inv := by
  unfold aux2_IsoNat
  simp only [idNat, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  bicategory

/-- The tensor of two natural 2-cells is natural between the tensored squares. -/
theorem aux2_tensorHom {E : Type*} [Bicategory E] (T : TensorAssociator E)
    {a b a' b' c d c' d' : E} {u : a ⟶ a'} {v : b ⟶ b'} {P Q : a ⟶ b} {P' Q' : a' ⟶ b'}
    {u₂ : c ⟶ c'} {v₂ : d ⟶ d'} {R W : c ⟶ d} {R' W' : c' ⟶ d'}
    {n₁ : u ≫ P' ≅ P ≫ v} {m₁ : u ≫ Q' ≅ Q ≫ v} {e₁ : P ⟶ Q} {e₁' : P' ⟶ Q'}
    {n₂ : u₂ ≫ R' ≅ R ≫ v₂} {m₂ : u₂ ≫ W' ≅ W ≫ v₂} {e₂ : R ⟶ W} {e₂' : R' ⟶ W'}
    (h₁ : aux2_IsoNat n₁ m₁ e₁ e₁') (h₂ : aux2_IsoNat n₂ m₂ e₂ e₂') :
    aux2_IsoNat (T.tensorNat n₁ n₂) (T.tensorNat m₁ m₂) (T.tensor.map₂ (e₁ ×ₘ e₂))
      (T.tensor.map₂ (e₁' ×ₘ e₂')) := by
  have h : aux2_IsoNat (u := u ×ₘ u₂) (v := v ×ₘ v₂) (Iso.prod n₁ n₂) (Iso.prod m₁ m₂)
      (e₁ ×ₘ e₂) (e₁' ×ₘ e₂') := Prod.ext h₁ h₂
  exact aux2_map₂ T.tensor h

/-- The tensorator is natural between the tensor of pastings and the pasting of tensors. -/
theorem aux2_tensorator {E : Type*} [Bicategory E] (T : TensorAssociator E)
    {a b c a' b' c' d e g d' e' g' : E} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'}
    {u₂ : d ⟶ d'} {v₂ : e ⟶ e'} {w₂ : g ⟶ g'}
    {y₁ : d ⟶ e} {y₁' : d' ⟶ e'} {y₂ : e ⟶ g} {y₂' : e' ⟶ g'}
    (σ₁ : u ≫ x₁' ≅ x₁ ≫ v) (σ₂ : v ≫ x₂' ≅ x₂ ≫ w)
    (τ₁ : u₂ ≫ y₁' ≅ y₁ ≫ v₂) (τ₂ : v₂ ≫ y₂' ≅ y₂ ≫ w₂) :
    aux2_IsoNat (T.tensorNat (pasteNat σ₁ σ₂) (pasteNat τ₁ τ₂))
      (pasteNat (T.tensorNat σ₁ τ₁) (T.tensorNat σ₂ τ₂))
      (T.tensor.mapComp (x₁ ×ₘ y₁) (x₂ ×ₘ y₂)).hom
      (T.tensor.mapComp (x₁' ×ₘ y₁') (x₂' ×ₘ y₂')).hom := by
  have h := aux2_mapComp T.tensor (u := u ×ₘ u₂) (v := v ×ₘ v₂) (w := w ×ₘ w₂)
    (x₁ := x₁ ×ₘ y₁) (x₁' := x₁' ×ₘ y₁') (x₂ := x₂ ×ₘ y₂) (x₂' := x₂' ×ₘ y₂')
    (Iso.prod σ₁ τ₁) (Iso.prod σ₂ τ₂)
  unfold aux2_IsoNat at h ⊢
  exact h

/-- The pasting identity behind `naturality_comp` of a composite `K(χ•_H) ≫ χ•_K`, for plain
cells: the mirror image of `core_natComp`. -/
theorem aux1_core_natComp' {C : Type*} [Bicategory C] {D : Type*} [Bicategory D]
    (K : C ⥤ᵖ D) {s₁ s₂ s₃ : D}
    {p₁ p₂ p₃ q₁ q₂ q₃ : C} {h₁ : p₁ ⟶ q₁} {h₂ : p₂ ⟶ q₂} {h₃ : p₃ ⟶ q₃}
    {κ₁ : K.obj q₁ ⟶ s₁} {κ₂ : K.obj q₂ ⟶ s₂} {κ₃ : K.obj q₃ ⟶ s₃}
    {j_f : p₁ ⟶ p₂} {j_g : p₂ ⟶ p₃} {j_fg : p₁ ⟶ p₃}
    {l_f : q₁ ⟶ q₂} {l_g : q₂ ⟶ q₃} {l_c l_fg : q₁ ⟶ q₃}
    {i_f : s₁ ⟶ s₂} {i_g : s₂ ⟶ s₃} {i_c i_fg : s₁ ⟶ s₃}
    {N2f : j_f ≫ h₂ ≅ h₁ ≫ l_f} {N2g : j_g ≫ h₃ ≅ h₂ ≫ l_g} {N2fg : j_fg ≫ h₃ ≅ h₁ ≫ l_fg}
    {N1f : K.map l_f ≫ κ₂ ≅ κ₁ ≫ i_f} {N1g : K.map l_g ≫ κ₃ ≅ κ₂ ≫ i_g}
    {N1c : K.map l_c ≫ κ₃ ≅ κ₁ ≫ i_c} {N1fg : K.map l_fg ≫ κ₃ ≅ κ₁ ≫ i_fg}
    {c : l_fg ⟶ l_c} {a : i_c ⟶ i_fg} {φ : i_c ≅ i_f ≫ i_g}
    {ψ : K.map l_c ≅ K.map l_f ≫ K.map l_g} {φ' : j_fg ⟶ j_f ≫ j_g} {ψ' : l_fg ≅ l_f ≫ l_g}
    {τ : l_c ⟶ l_f ≫ l_g} {Fmc : K.map j_fg ⟶ K.map j_f ≫ K.map j_g} {Gmc : i_fg ⟶ i_f ≫ i_g}
    (h1 : N1fg.hom = K.map₂ c ▷ κ₃ ≫ N1c.hom ≫ κ₁ ◁ a)
    (h2 : N1c.hom = ψ.hom ▷ κ₃ ≫ (α_ _ _ _).hom ≫ K.map l_f ◁ N1g.hom ≫ (α_ _ _ _).inv ≫
      N1f.hom ▷ i_g ≫ (α_ _ _ _).hom ≫ κ₁ ◁ φ.inv)
    (h3 : N2fg.hom = φ' ▷ h₃ ≫ (α_ _ _ _).hom ≫ j_f ◁ N2g.hom ≫ (α_ _ _ _).inv ≫
      N2f.hom ▷ l_g ≫ (α_ _ _ _).hom ≫ h₁ ◁ ψ'.inv)
    (hψ : ψ.hom = K.map₂ τ ≫ (K.mapComp l_f l_g).hom) (hψ' : c ≫ τ = ψ'.hom)
    (hF : Fmc = K.map₂ φ' ≫ (K.mapComp j_f j_g).hom) (hG : a ≫ Gmc = φ.hom) :
    (pasteNat (K.mapSquare N2fg) N1fg).hom ≫ (K.map h₁ ≫ κ₁) ◁ Gmc =
      Fmc ▷ (K.map h₃ ≫ κ₃) ≫ (α_ _ _ _).hom ≫
        K.map j_f ◁ (pasteNat (K.mapSquare N2g) N1g).hom ≫ (α_ _ _ _).inv ≫
        (pasteNat (K.mapSquare N2f) N1f).hom ▷ i_g ≫ (α_ _ _ _).hom := by
  have hm : ∀ {x y z w} {p : x ⟶ y} {x' : y ⟶ w} {x'' : x ⟶ z} {q : z ⟶ w}
      (n : p ≫ x' ≅ x'' ≫ q), (K.mapSquare n).hom =
        (K.mapComp p x').inv ≫ K.map₂ n.hom ≫ (K.mapComp x'' q).hom := fun n => by
    simp [Pseudofunctor.mapSquare]
  have eA : K.map₂ ψ'.inv ≫ K.map₂ c ≫ K.map₂ τ = 𝟙 _ := by
    rw [← K.map₂_comp, ← K.map₂_comp, hψ', Iso.inv_hom_id, K.map₂_id]
  have eG : φ.inv ≫ a ≫ Gmc = 𝟙 _ := by rw [hG, Iso.inv_hom_id]
  subst hF
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, hm,
    h1, h2, h3, hψ, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator, core_map₂_associator_inv,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc,
    inv_hom_whiskerRight_assoc]
  refine Eq.trans (b := 𝟙 _ ⊗≫ K.map₂ φ' ▷ K.map h₃ ▷ κ₃ ⊗≫
      (K.mapComp j_f j_g).hom ▷ K.map h₃ ▷ κ₃ ⊗≫
      (K.map j_f ◁ ((K.mapComp j_g h₃).inv ≫ K.map₂ N2g.hom ≫ (K.mapComp h₂ l_g).hom)) ▷ κ₃ ⊗≫
      ((K.mapComp j_f h₂).inv ≫ K.map₂ N2f.hom ≫ (K.mapComp h₁ l_f).hom) ▷ K.map l_g ▷ κ₃ ⊗≫
      K.map h₁ ◁ ((K.mapComp l_f l_g).inv ≫ (K.map₂ ψ'.inv ≫ K.map₂ c ≫ K.map₂ τ) ≫
        (K.mapComp l_f l_g).hom) ▷ κ₃ ⊗≫
      K.map h₁ ◁ K.map l_f ◁ N1g.hom ⊗≫ K.map h₁ ◁ N1f.hom ▷ i_g ⊗≫
      K.map h₁ ◁ κ₁ ◁ (φ.inv ≫ a ≫ Gmc) ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [eA, eG, Category.id_comp, Iso.inv_hom_id]
  refine Eq.trans (b := 𝟙 _ ⊗≫ K.map₂ φ' ▷ K.map h₃ ▷ κ₃ ⊗≫
      (K.mapComp j_f j_g).hom ▷ K.map h₃ ▷ κ₃ ⊗≫
      (K.map j_f ◁ ((K.mapComp j_g h₃).inv ≫ K.map₂ N2g.hom ≫ (K.mapComp h₂ l_g).hom)) ▷ κ₃ ⊗≫
      (((K.mapComp j_f h₂).inv ≫ K.map₂ N2f.hom ≫ (K.mapComp h₁ l_f).hom) ▷
        (K.map l_g ≫ κ₃) ≫ (K.map h₁ ≫ K.map l_f) ◁ N1g.hom) ⊗≫
      K.map h₁ ◁ N1f.hom ▷ i_g ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [← whisker_exchange]
  bicategory

/-- The image under `K` of the modification law of a unit `1 ⟶ h ≫ h'`, conjugated by the
composition and unit comparisons of `K`. -/
theorem aux1_unitNat_mid {C : Type*} [Bicategory C] {D : Type*} [Bicategory D]
    (K : C ⥤ᵖ D) {Ya Yb Za Zb : C} {y : Ya ⟶ Yb} {z : Za ⟶ Zb} {ha : Ya ⟶ Za} {hb : Yb ⟶ Zb}
    {h'a : Za ⟶ Ya} {h'b : Zb ⟶ Yb} {NH : y ≫ hb ≅ ha ≫ z} {NH' : z ≫ h'b ≅ h'a ≫ y}
    {uHa : 𝟙 Ya ⟶ ha ≫ h'a} {uHb : 𝟙 Yb ⟶ hb ≫ h'b}
    (hH : y ◁ uHb ≫ (α_ _ _ _).inv ≫ NH.hom ▷ h'b ≫ (α_ _ _ _).hom ≫ ha ◁ NH'.hom ≫
      (α_ _ _ _).inv = (ρ_ y).hom ≫ (λ_ y).inv ≫ uHa ▷ y) :
    K.map y ◁ ((K.mapId Yb).inv ≫ K.map₂ uHb ≫ (K.mapComp hb h'b).hom) ≫ (α_ _ _ _).inv ≫
        (K.mapSquare NH).hom ▷ K.map h'b ≫ (α_ _ _ _).hom ≫
        K.map ha ◁ (K.mapSquare NH').hom ≫ (α_ _ _ _).inv =
      (ρ_ _).hom ≫ (λ_ _).inv ≫
        ((K.mapId Ya).inv ≫ K.map₂ uHa ≫ (K.mapComp ha h'a).hom) ▷ K.map y := by
  have e₁ : K.map y ◁ ((K.mapId Yb).inv ≫ K.map₂ uHb ≫ (K.mapComp hb h'b).hom) ≫
        (α_ _ _ _).inv ≫ (K.mapSquare NH).hom ▷ K.map h'b ≫ (α_ _ _ _).hom ≫
        K.map ha ◁ (K.mapSquare NH').hom ≫ (α_ _ _ _).inv =
      (K.map y ◁ (K.mapId Yb).inv ≫ (K.mapComp y (𝟙 Yb)).inv) ≫
        K.map₂ (y ◁ uHb ≫ (α_ _ _ _).inv ≫ NH.hom ▷ h'b ≫ (α_ _ _ _).hom ≫ ha ◁ NH'.hom ≫
          (α_ _ _ _).inv) ≫
        ((K.mapComp (ha ≫ h'a) y).hom ≫ (K.mapComp ha h'a).hom ▷ K.map y) := by
    simp [Pseudofunctor.mapSquare, core_map₂_associator_inv, Pseudofunctor.map₂_whisker_left,
      Pseudofunctor.map₂_whisker_right]
  have e₂ : (ρ_ _).hom ≫ (λ_ _).inv ≫
        ((K.mapId Ya).inv ≫ K.map₂ uHa ≫ (K.mapComp ha h'a).hom) ▷ K.map y =
      (K.map y ◁ (K.mapId Yb).inv ≫ (K.mapComp y (𝟙 Yb)).inv) ≫
        K.map₂ ((ρ_ y).hom ≫ (λ_ y).inv ≫ uHa ▷ y) ≫
        ((K.mapComp (ha ≫ h'a) y).hom ≫ (K.mapComp ha h'a).hom ▷ K.map y) := by
    have hl : K.map₂ (λ_ y).inv =
        (λ_ (K.map y)).inv ≫ (K.mapId Ya).inv ▷ K.map y ≫ (K.mapComp (𝟙 Ya) y).inv := by
      rw [← cancel_epi (K.map₂ (λ_ y).hom), ← K.map₂_comp]
      simp [Pseudofunctor.map₂_left_unitor]
    simp [Pseudofunctor.map₂_right_unitor, Pseudofunctor.map₂_whisker_right, hl]
  rw [e₁, e₂, hH]

/-- The pasting identity behind the modification law of the unit of a composite
`χ_K ≫ K(χ_H)`, for plain cells. -/
theorem aux1_unitNat {C : Type*} [Bicategory C] {D : Type*} [Bicategory D]
    (K : C ⥤ᵖ D) {Xa Xb : D} {Ya Yb Za Zb : C} {x : Xa ⟶ Xb} {y : Ya ⟶ Yb} {z : Za ⟶ Zb}
    {κa : Xa ⟶ K.obj Ya} {κb : Xb ⟶ K.obj Yb} {κ'a : K.obj Ya ⟶ Xa} {κ'b : K.obj Yb ⟶ Xb}
    {ha : Ya ⟶ Za} {hb : Yb ⟶ Zb} {h'a : Za ⟶ Ya} {h'b : Zb ⟶ Yb}
    {NK : x ≫ κb ≅ κa ≫ K.map y} {NK' : K.map y ≫ κ'b ≅ κ'a ≫ x}
    {NH : y ≫ hb ≅ ha ≫ z} {NH' : z ≫ h'b ≅ h'a ≫ y}
    {uKa : 𝟙 Xa ⟶ κa ≫ κ'a} {uKb : 𝟙 Xb ⟶ κb ≫ κ'b}
    {uHa : 𝟙 Ya ⟶ ha ≫ h'a} {uHb : 𝟙 Yb ⟶ hb ≫ h'b}
    {ea : 𝟙 Xa ⟶ (κa ≫ K.map ha) ≫ (K.map h'a ≫ κ'a)}
    {eb : 𝟙 Xb ⟶ (κb ≫ K.map hb) ≫ (K.map h'b ≫ κ'b)}
    (hK : x ◁ uKb ≫ (α_ _ _ _).inv ≫ NK.hom ▷ κ'b ≫ (α_ _ _ _).hom ≫ κa ◁ NK'.hom ≫
      (α_ _ _ _).inv = ((ρ_ x).hom ≫ (λ_ x).inv) ≫ uKa ▷ x)
    (hH : y ◁ uHb ≫ (α_ _ _ _).inv ≫ NH.hom ▷ h'b ≫ (α_ _ _ _).hom ≫ ha ◁ NH'.hom ≫
      (α_ _ _ _).inv = ((ρ_ y).hom ≫ (λ_ y).inv) ≫ uHa ▷ y)
    (hea : ea = uKa ≫ κa ◁ ((λ_ κ'a).inv ≫
      ((K.mapId Ya).inv ≫ K.map₂ uHa ≫ (K.mapComp ha h'a).hom) ▷ κ'a) ≫
      κa ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv)
    (heb : eb = uKb ≫ κb ◁ ((λ_ κ'b).inv ≫
      ((K.mapId Yb).inv ≫ K.map₂ uHb ≫ (K.mapComp hb h'b).hom) ▷ κ'b) ≫
      κb ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv) :
    x ◁ eb ≫ (α_ _ _ _).inv ≫ (pasteNat NK (K.mapSquare NH)).hom ▷ (K.map h'b ≫ κ'b) ≫
        (α_ _ _ _).hom ≫ (κa ≫ K.map ha) ◁ (pasteNat (K.mapSquare NH') NK').hom ≫
        (α_ _ _ _).inv =
      ((ρ_ x).hom ≫ (λ_ x).inv) ≫ ea ▷ x := by
  simp only [Category.assoc] at hK hH ⊢
  have hm := aux1_unitNat_mid K hH
  subst hea heb
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  refine Eq.trans (b := 𝟙 _ ⊗≫ x ◁ uKb ⊗≫
      ((x ≫ κb) ◁ ((K.mapId Yb).inv ≫ K.map₂ uHb ≫ (K.mapComp hb h'b).hom) ≫
        NK.hom ▷ (K.map hb ≫ K.map h'b)) ▷ κ'b ⊗≫
      κa ◁ (K.mapSquare NH).hom ▷ K.map h'b ▷ κ'b ⊗≫
      κa ◁ K.map ha ◁ (K.mapSquare NH').hom ▷ κ'b ⊗≫
      κa ◁ K.map ha ◁ K.map h'a ◁ NK'.hom ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [whisker_exchange]
  refine Eq.trans (b := 𝟙 _ ⊗≫ x ◁ uKb ⊗≫ NK.hom ▷ κ'b ⊗≫
      κa ◁ (K.map y ◁ ((K.mapId Yb).inv ≫ K.map₂ uHb ≫ (K.mapComp hb h'b).hom) ≫
        (α_ _ _ _).inv ≫ (K.mapSquare NH).hom ▷ K.map h'b ≫ (α_ _ _ _).hom ≫
        K.map ha ◁ (K.mapSquare NH').hom ≫ (α_ _ _ _).inv) ▷ κ'b ⊗≫
      κa ◁ (K.map ha ≫ K.map h'a) ◁ NK'.hom ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [hm]
  refine Eq.trans (b := 𝟙 _ ⊗≫ x ◁ uKb ⊗≫ NK.hom ▷ κ'b ⊗≫
      κa ◁ (((K.mapId Ya).inv ≫ K.map₂ uHa ≫ (K.mapComp ha h'a).hom) ▷ (K.map y ≫ κ'b) ≫
        (K.map ha ≫ K.map h'a) ◁ NK'.hom) ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [← whisker_exchange]
  refine Eq.trans (b := 𝟙 _ ⊗≫ (x ◁ uKb ≫ (α_ _ _ _).inv ≫ NK.hom ▷ κ'b ≫ (α_ _ _ _).hom ≫
      κa ◁ NK'.hom ≫ (α_ _ _ _).inv) ⊗≫
      κa ◁ ((K.mapId Ya).inv ≫ K.map₂ uHa ≫ (K.mapComp ha h'a).hom) ▷ κ'a ▷ x ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [hK]
  bicategory

/-- The image under `K` of the modification law of a counit `h' ≫ h ⟶ 1`, conjugated by the
composition and unit comparisons of `K`. -/
theorem aux1_counitNat_mid {C : Type*} [Bicategory C] {D : Type*} [Bicategory D]
    (K : C ⥤ᵖ D) {Ya Yb Za Zb : C} {y : Ya ⟶ Yb} {z : Za ⟶ Zb} {ha : Ya ⟶ Za} {hb : Yb ⟶ Zb}
    {h'a : Za ⟶ Ya} {h'b : Zb ⟶ Yb} {NH : y ≫ hb ≅ ha ≫ z} {NH' : z ≫ h'b ≅ h'a ≫ y}
    {cHa : h'a ≫ ha ⟶ 𝟙 Za} {cHb : h'b ≫ hb ⟶ 𝟙 Zb}
    (hH : z ◁ cHb ≫ (ρ_ z).hom ≫ (λ_ z).inv = (α_ _ _ _).inv ≫ NH'.hom ▷ hb ≫
      (α_ _ _ _).hom ≫ h'a ◁ NH.hom ≫ (α_ _ _ _).inv ≫ cHa ▷ z) :
    (α_ _ _ _).inv ≫ (K.mapSquare NH').hom ▷ K.map hb ≫ (α_ _ _ _).hom ≫
        K.map h'a ◁ (K.mapSquare NH).hom ≫ (α_ _ _ _).inv ≫
        ((K.mapComp h'a ha).inv ≫ K.map₂ cHa ≫ (K.mapId Za).hom) ▷ K.map z =
      K.map z ◁ ((K.mapComp h'b hb).inv ≫ K.map₂ cHb ≫ (K.mapId Zb).hom) ≫
        (ρ_ _).hom ≫ (λ_ _).inv := by
  have e₁ : (α_ _ _ _).inv ≫ (K.mapSquare NH').hom ▷ K.map hb ≫ (α_ _ _ _).hom ≫
        K.map h'a ◁ (K.mapSquare NH).hom ≫ (α_ _ _ _).inv ≫
        ((K.mapComp h'a ha).inv ≫ K.map₂ cHa ≫ (K.mapId Za).hom) ▷ K.map z =
      (K.map z ◁ (K.mapComp h'b hb).inv ≫ (K.mapComp z (h'b ≫ hb)).inv) ≫
        K.map₂ ((α_ _ _ _).inv ≫ NH'.hom ▷ hb ≫ (α_ _ _ _).hom ≫ h'a ◁ NH.hom ≫
          (α_ _ _ _).inv ≫ cHa ▷ z) ≫
        ((K.mapComp (𝟙 Za) z).hom ≫ (K.mapId Za).hom ▷ K.map z) := by
    simp [Pseudofunctor.mapSquare, core_map₂_associator_inv, Pseudofunctor.map₂_whisker_left,
      Pseudofunctor.map₂_whisker_right]
  have e₂ : K.map z ◁ ((K.mapComp h'b hb).inv ≫ K.map₂ cHb ≫ (K.mapId Zb).hom) ≫
        (ρ_ _).hom ≫ (λ_ _).inv =
      (K.map z ◁ (K.mapComp h'b hb).inv ≫ (K.mapComp z (h'b ≫ hb)).inv) ≫
        K.map₂ (z ◁ cHb ≫ (ρ_ z).hom ≫ (λ_ z).inv) ≫
        ((K.mapComp (𝟙 Za) z).hom ≫ (K.mapId Za).hom ▷ K.map z) := by
    have hl : K.map₂ (λ_ z).inv =
        (λ_ (K.map z)).inv ≫ (K.mapId Za).inv ▷ K.map z ≫ (K.mapComp (𝟙 Za) z).inv := by
      rw [← cancel_epi (K.map₂ (λ_ z).hom), ← K.map₂_comp]
      simp [Pseudofunctor.map₂_left_unitor]
    simp [Pseudofunctor.map₂_right_unitor, Pseudofunctor.map₂_whisker_left, hl]
  rw [e₁, e₂, hH]

/-- The pasting identity behind the modification law of the counit of a composite
`χ_K ≫ K(χ_H)`, for plain cells. -/
theorem aux1_counitNat {C : Type*} [Bicategory C] {D : Type*} [Bicategory D]
    (K : C ⥤ᵖ D) {Xa Xb : D} {Ya Yb Za Zb : C} {x : Xa ⟶ Xb} {y : Ya ⟶ Yb} {z : Za ⟶ Zb}
    {κa : Xa ⟶ K.obj Ya} {κb : Xb ⟶ K.obj Yb} {κ'a : K.obj Ya ⟶ Xa} {κ'b : K.obj Yb ⟶ Xb}
    {ha : Ya ⟶ Za} {hb : Yb ⟶ Zb} {h'a : Za ⟶ Ya} {h'b : Zb ⟶ Yb}
    {NK : x ≫ κb ≅ κa ≫ K.map y} {NK' : K.map y ≫ κ'b ≅ κ'a ≫ x}
    {NH : y ≫ hb ≅ ha ≫ z} {NH' : z ≫ h'b ≅ h'a ≫ y}
    {cKa : κ'a ≫ κa ⟶ 𝟙 (K.obj Ya)} {cKb : κ'b ≫ κb ⟶ 𝟙 (K.obj Yb)}
    {cHa : h'a ≫ ha ⟶ 𝟙 Za} {cHb : h'b ≫ hb ⟶ 𝟙 Zb}
    {ea : (K.map h'a ≫ κ'a) ≫ (κa ≫ K.map ha) ⟶ 𝟙 (K.obj Za)}
    {eb : (K.map h'b ≫ κ'b) ≫ (κb ≫ K.map hb) ⟶ 𝟙 (K.obj Zb)}
    (hK : K.map y ◁ cKb ≫ (ρ_ _).hom ≫ (λ_ _).inv = ((α_ _ _ _).inv ≫ NK'.hom ▷ κb ≫
      (α_ _ _ _).hom ≫ κ'a ◁ NK.hom ≫ (α_ _ _ _).inv) ≫ cKa ▷ K.map y)
    (hH : z ◁ cHb ≫ (ρ_ z).hom ≫ (λ_ z).inv = ((α_ _ _ _).inv ≫ NH'.hom ▷ hb ≫
      (α_ _ _ _).hom ≫ h'a ◁ NH.hom ≫ (α_ _ _ _).inv) ≫ cHa ▷ z)
    (hea : ea = (α_ _ _ _).hom ≫ K.map h'a ◁ (α_ _ _ _).inv ≫
      K.map h'a ◁ (cKa ▷ K.map ha ≫ (λ_ _).hom) ≫
      (K.mapComp h'a ha).inv ≫ K.map₂ cHa ≫ (K.mapId Za).hom)
    (heb : eb = (α_ _ _ _).hom ≫ K.map h'b ◁ (α_ _ _ _).inv ≫
      K.map h'b ◁ (cKb ▷ K.map hb ≫ (λ_ _).hom) ≫
      (K.mapComp h'b hb).inv ≫ K.map₂ cHb ≫ (K.mapId Zb).hom) :
    K.map z ◁ eb ≫ (ρ_ _).hom ≫ (λ_ _).inv =
      ((α_ _ _ _).inv ≫ (pasteNat (K.mapSquare NH') NK').hom ▷ (κb ≫ K.map hb) ≫
        (α_ _ _ _).hom ≫ (K.map h'a ≫ κ'a) ◁ (pasteNat NK (K.mapSquare NH)).hom ≫
        (α_ _ _ _).inv) ≫ ea ▷ K.map z := by
  simp only [Category.assoc] at hK hH ⊢
  have hm := aux1_counitNat_mid K hH
  subst hea heb
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  symm
  refine Eq.trans (b := 𝟙 _ ⊗≫ (K.mapSquare NH').hom ▷ κ'b ▷ κb ▷ K.map hb ⊗≫
      K.map h'a ◁ NK'.hom ▷ κb ▷ K.map hb ⊗≫ K.map h'a ◁ κ'a ◁ NK.hom ▷ K.map hb ⊗≫
      K.map h'a ◁ ((κ'a ≫ κa) ◁ (K.mapSquare NH).hom ≫ cKa ▷ (K.map ha ≫ K.map z)) ⊗≫
      ((K.mapComp h'a ha).inv ≫ K.map₂ cHa ≫ (K.mapId Za).hom) ▷ K.map z ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [whisker_exchange]
  refine Eq.trans (b := 𝟙 _ ⊗≫ (K.mapSquare NH').hom ▷ κ'b ▷ κb ▷ K.map hb ⊗≫
      K.map h'a ◁ ((α_ _ _ _).inv ≫ NK'.hom ▷ κb ≫ (α_ _ _ _).hom ≫ κ'a ◁ NK.hom ≫
        (α_ _ _ _).inv ≫ cKa ▷ K.map y) ▷ K.map hb ⊗≫
      K.map h'a ◁ (K.mapSquare NH).hom ⊗≫
      ((K.mapComp h'a ha).inv ≫ K.map₂ cHa ≫ (K.mapId Za).hom) ▷ K.map z ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [← hK]
  refine Eq.trans (b := 𝟙 _ ⊗≫
      ((K.mapSquare NH').hom ▷ (κ'b ≫ κb) ≫ (K.map h'a ≫ K.map y) ◁ cKb) ▷ K.map hb ⊗≫
      K.map h'a ◁ (K.mapSquare NH).hom ⊗≫
      ((K.mapComp h'a ha).inv ≫ K.map₂ cHa ≫ (K.mapId Za).hom) ▷ K.map z ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [← whisker_exchange]
  refine Eq.trans (b := 𝟙 _ ⊗≫ K.map z ◁ K.map h'b ◁ cKb ▷ K.map hb ⊗≫
      ((α_ _ _ _).inv ≫ (K.mapSquare NH').hom ▷ K.map hb ≫ (α_ _ _ _).hom ≫
        K.map h'a ◁ (K.mapSquare NH).hom ≫ (α_ _ _ _).inv ≫
        ((K.mapComp h'a ha).inv ≫ K.map₂ cHa ≫ (K.mapId Za).hom) ▷ K.map z) ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [hm]
  bicategory

section Pasting

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- A pseudofunctor carries an adjunction to one whose unit and counit are the images of the given
ones, conjugated by the unit and composition comparisons of the pseudofunctor. -/
theorem exists_map_adjunction (K : C ⥤ᵖ D) {a b : C} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    ∃ A : K.map f ⊣ K.map g, A.unit = (K.mapId a).inv ≫ K.map₂ adj.unit ≫ (K.mapComp f g).hom ∧
      A.counit = (K.mapComp g f).inv ≫ K.map₂ adj.counit ≫ (K.mapId b).hom := by
  refine ⟨⟨_, _, ?_, ?_⟩, rfl, rfl⟩
  · have h := congrArg K.map₂ adj.left_triangle
    simp [leftZigzag, bicategoricalComp, Pseudofunctor.map₂_left_unitor,
      Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
      Pseudofunctor.map₂_associator] at h ⊢
    have hρ : K.map₂ (ρ_ f).inv =
        (ρ_ (K.map f)).inv ≫ K.map f ◁ (K.mapId b).inv ≫ (K.mapComp f (𝟙 b)).inv := by
      rw [← cancel_epi (K.map₂ (ρ_ f).hom), ← K.map₂_comp, Iso.hom_inv_id, K.map₂_id,
        Pseudofunctor.map₂_right_unitor]
      simp
    have h' := congrArg (fun e => (K.mapId a).inv ▷ K.map f ≫ e ≫ (K.mapComp f (𝟙 b)).hom ≫
      K.map f ◁ (K.mapId b).hom) h
    simpa [hρ] using h'
  · have h := congrArg K.map₂ adj.right_triangle
    simp [rightZigzag, bicategoricalComp, core_map₂_associator_inv,
      Pseudofunctor.map₂_right_unitor, Pseudofunctor.map₂_whisker_left,
      Pseudofunctor.map₂_whisker_right] at h ⊢
    have hl : K.map₂ (λ_ g).inv =
        (λ_ (K.map g)).inv ≫ (K.mapId b).inv ▷ K.map g ≫ (K.mapComp (𝟙 b) g).inv := by
      rw [← cancel_epi (K.map₂ (λ_ g).hom), ← K.map₂_comp, Iso.hom_inv_id, K.map₂_id,
        Pseudofunctor.map₂_left_unitor]
      simp
    have h' := congrArg (fun e => K.map g ◁ (K.mapId a).inv ≫ e ≫ (K.mapComp (𝟙 b) g).hom ≫
      (K.mapId b).hom ▷ K.map g) h
    simpa [hl] using h'

/-- The unit pasted from that of an adjunction `κ ⊣ κ'` and the image of that of `h ⊣ h'` is the
unit of the composite adjunction. -/
theorem pasted_unit (K : C ⥤ᵖ D) {y z : C} {x : D} {κ : x ⟶ K.obj y} {κ' : K.obj y ⟶ x}
    {h : y ⟶ z} {h' : z ⟶ y} (u : 𝟙 x ≅ κ ≫ κ') (A₁ : κ ⊣ κ') (v : 𝟙 y ≅ h ≫ h')
    (A₂ : K.map h ⊣ K.map h') (hu : A₁.unit = u.hom)
    (hv : A₂.unit = (K.mapId y).inv ≫ K.map₂ v.hom ≫ (K.mapComp h h').hom) :
    (u ≪≫ whiskerLeftIso κ ((λ_ κ').symm ≪≫
        whiskerRightIso ((K.mapId y).symm ≪≫ K.map₂Iso v ≪≫ K.mapComp h h') κ') ≪≫
        whiskerLeftIso κ (α_ _ _ _) ≪≫ (α_ _ _ _).symm).hom = (A₁.comp A₂).unit := by
  simp [Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit, hu, hv, bicategoricalComp]

/-- The counit pasted from that of an adjunction `κ ⊣ κ'` and the image of that of `h ⊣ h'` is the
counit of the composite adjunction. -/
theorem pasted_counit (K : C ⥤ᵖ D) {y z : C} {x : D} {κ : x ⟶ K.obj y} {κ' : K.obj y ⟶ x}
    {h : y ⟶ z} {h' : z ⟶ y} (c : κ' ≫ κ ≅ 𝟙 (K.obj y)) (A₁ : κ ⊣ κ') (d : h' ≫ h ≅ 𝟙 z)
    (A₂ : K.map h ⊣ K.map h') (hc : A₁.counit = c.hom)
    (hd : A₂.counit = (K.mapComp h' h).inv ≫ K.map₂ d.hom ≫ (K.mapId z).hom) :
    (α_ (K.map h') κ' (κ ≫ K.map h) ≪≫ whiskerLeftIso (K.map h') (α_ _ _ _).symm ≪≫
        whiskerLeftIso (K.map h') (whiskerRightIso c (K.map h) ≪≫ λ_ _) ≪≫
        (K.mapComp h' h).symm ≪≫ K.map₂Iso d ≪≫ K.mapId z).hom = (A₁.comp A₂).counit := by
  simp [Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit, hc, hd, bicategoricalComp]

/-- For adjoint pairs `(κ, κ')` and `(h, h')` the unit and the counit pasted from those of
`(κ, κ')` and the images of those of `(h, h')` satisfy the triangle identity. -/
theorem pasted_leftZigzag (K : C ⥤ᵖ D) {y z : C} {x : D} {κ : x ⟶ K.obj y} {κ' : K.obj y ⟶ x}
    {h : y ⟶ z} {h' : z ⟶ y} (u : 𝟙 x ≅ κ ≫ κ') (c : κ' ≫ κ ≅ 𝟙 (K.obj y)) (A₁ : κ ⊣ κ')
    (v : 𝟙 y ≅ h ≫ h') (d : h' ≫ h ≅ 𝟙 z) (A₂ : h ⊣ h') (hu : A₁.unit = u.hom)
    (hc : A₁.counit = c.hom) (hv : A₂.unit = v.hom) (hd : A₂.counit = d.hom) :
    leftZigzagIso
        (u ≪≫ whiskerLeftIso κ ((λ_ κ').symm ≪≫
          whiskerRightIso ((K.mapId y).symm ≪≫ K.map₂Iso v ≪≫ K.mapComp h h') κ') ≪≫
          whiskerLeftIso κ (α_ _ _ _) ≪≫ (α_ _ _ _).symm)
        (α_ (K.map h') κ' (κ ≫ K.map h) ≪≫ whiskerLeftIso (K.map h') (α_ _ _ _).symm ≪≫
          whiskerLeftIso (K.map h') (whiskerRightIso c (K.map h) ≪≫ λ_ _) ≪≫
          (K.mapComp h' h).symm ≪≫ K.map₂Iso d ≪≫ K.mapId z) =
      λ_ (κ ≫ K.map h) ≪≫ (ρ_ (κ ≫ K.map h)).symm := by
  obtain ⟨A, hA, hA'⟩ := exists_map_adjunction K A₂
  refine Iso.ext ((leftZigzagIso_hom _ _).trans ?_)
  rw [pasted_unit K u A₁ v A hu (hv ▸ hA), pasted_counit K c A₁ d A hc (hd ▸ hA')]
  exact (A₁.comp A).left_triangle

end Pasting

section Laws

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M''] {S : TensorAssociator M} {S' : TensorAssociator M'}
  {S'' : TensorAssociator M''} {H : M ⥤ᵖ M'} {K : M' ⥤ᵖ M''}

section Forward

variable (χH : (H.prod H).comp S'.tensor ⟶ S.tensor.comp H)
  (χK : (K.prod K).comp S''.tensor ⟶ S'.tensor.comp K)

/-- `naturality_naturality` of the comparison `χ_K ≫ K(χ_H)`. -/
theorem law_chiHom_natNat :
    NatNat (F := ((H.comp K).prod (H.comp K)).comp S''.tensor) (G := S.tensor.comp (H.comp K))
      (fun X => χK.app (H.obj X.1, H.obj X.2) ≫ K.map (χH.app X))
      (fun f => pasteNat (χK.naturality (H.map f.1 ×ₘ H.map f.2))
        (K.mapSquare (χH.naturality f))) := by
  intro a b f g η
  exact core_pasteNat_natural _ _ _ (χK.naturality_naturality ((H.prod H).map₂ η))
    (core_mapSquare_natural K _ _ (χH.naturality_naturality η))

/-- `naturality_id` of the comparison `χ_K ≫ K(χ_H)`. -/
theorem law_chiHom_natId :
    NatId (F := ((H.comp K).prod (H.comp K)).comp S''.tensor) (G := S.tensor.comp (H.comp K))
      (fun X => χK.app (H.obj X.1, H.obj X.2) ≫ K.map (χH.app X))
      (fun f => pasteNat (χK.naturality (H.map f.1 ×ₘ H.map f.2))
        (K.mapSquare (χH.naturality f))) := by
  rintro ⟨A, B⟩
  have h1 := Pseudofunctor.StrongTrans.naturality_naturality_hom χK
    (a := (H.obj A, H.obj B)) (b := (H.obj A, H.obj B))
    (f := (𝟙 (H.obj A), 𝟙 (H.obj B))) (g := (H.map (𝟙 A), H.map (𝟙 B)))
    (Iso.prod (H.mapId A).symm (H.mapId B).symm :
      ((𝟙 (H.obj A), 𝟙 (H.obj B)) : (H.obj A, H.obj B) ⟶ (H.obj A, H.obj B)) ≅
        (H.map (𝟙 A), H.map (𝟙 B)))
  have h2 := Pseudofunctor.StrongTrans.naturality_id_hom χK (H.obj A, H.obj B)
  have h3 := Pseudofunctor.StrongTrans.naturality_id_hom χH (A, B)
  refine core_natId K h1 h2 h3 (τ' := (S'.tensor.mapId (H.obj A, H.obj B)).inv)
    ?_ ?_ ?_ ?_
  · rfl
  · erw [Iso.trans_hom, ← PrelaxFunctor.map₂_comp_assoc]
    erw [show ((H.mapId A).symm.prod (H.mapId B).symm).hom ≫
        ((H.prod H).mapId (A, B)).hom = 𝟙 _ from
      Prod.ext (Iso.inv_hom_id _) (Iso.inv_hom_id _), PrelaxFunctor.map₂_id, Category.id_comp]
    exact Iso.inv_hom_id _
  · exact (congrArg (· ≫ (S''.tensor.mapId _).hom) (S''.tensor.map₂_comp
      ((K.prod K).map₂ ((H.prod H).mapId (A, B)).hom) ((K.prod K).mapId _).hom)).trans
      (Category.assoc _ _ _)
  · erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, PrelaxFunctor.map₂_comp]
    exact (Category.assoc _ _ _).symm

/-- `naturality_comp` of the comparison `χ_K ≫ K(χ_H)`. -/
theorem law_chiHom_natComp :
    NatComp (F := ((H.comp K).prod (H.comp K)).comp S''.tensor) (G := S.tensor.comp (H.comp K))
      (fun X => χK.app (H.obj X.1, H.obj X.2) ≫ K.map (χH.app X))
      (fun f => pasteNat (χK.naturality (H.map f.1 ×ₘ H.map f.2))
        (K.mapSquare (χH.naturality f))) := by
  intro X Y Z f g
  have h1 := Pseudofunctor.StrongTrans.naturality_naturality_hom χK
    ((H.prod H).mapComp f g).symm
  have h2 := Pseudofunctor.StrongTrans.naturality_comp_hom χK ((H.prod H).map f)
    ((H.prod H).map g)
  have h3 := Pseudofunctor.StrongTrans.naturality_comp_hom χH f g
  refine core_natComp K h1 h2 h3
    (τ' := (S'.tensor.mapComp ((H.prod H).map f) ((H.prod H).map g)).inv) ?_ ?_ ?_ ?_
  · erw [Iso.trans_inv]
    rfl
  · erw [Iso.trans_hom, ← PrelaxFunctor.map₂_comp_assoc, Iso.symm_hom, Iso.inv_hom_id,
      PrelaxFunctor.map₂_id, Category.id_comp]
    exact Iso.inv_hom_id _
  · exact (congrArg (· ≫ (S''.tensor.mapComp _ _).hom) (S''.tensor.map₂_comp
      ((K.prod K).map₂ ((H.prod H).mapComp f g).hom) ((K.prod K).mapComp _ _).hom)).trans
      (Category.assoc _ _ _)
  · erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, PrelaxFunctor.map₂_comp]
    exact (Category.assoc _ _ _).symm

end Forward

section Backward

variable (χH : S.tensor.comp H ⟶ (H.prod H).comp S'.tensor)
  (χK : S'.tensor.comp K ⟶ (K.prod K).comp S''.tensor)

/-- `naturality_naturality` of the comparison `K(χ•_H) ≫ χ•_K`. -/
theorem law_chiInv_natNat :
    NatNat (F := S.tensor.comp (H.comp K)) (G := ((H.comp K).prod (H.comp K)).comp S''.tensor)
      (fun X => K.map (χH.app X) ≫ χK.app (H.obj X.1, H.obj X.2))
      (fun f => pasteNat (K.mapSquare (χH.naturality f))
        (χK.naturality (H.map f.1 ×ₘ H.map f.2))) := by
  intro a b f g η
  exact core_pasteNat_natural _ _ _
    (core_mapSquare_natural K _ _ (χH.naturality_naturality η))
    (χK.naturality_naturality ((H.prod H).map₂ η))

/-- `naturality_id` of the comparison `K(χ•_H) ≫ χ•_K`. -/
theorem law_chiInv_natId :
    NatId (F := S.tensor.comp (H.comp K)) (G := ((H.comp K).prod (H.comp K)).comp S''.tensor)
      (fun X => K.map (χH.app X) ≫ χK.app (H.obj X.1, H.obj X.2))
      (fun f => pasteNat (K.mapSquare (χH.naturality f))
        (χK.naturality (H.map f.1 ×ₘ H.map f.2))) := by
  rintro ⟨A, B⟩
  have h1 := Pseudofunctor.StrongTrans.naturality_naturality_hom χK
    (a := (H.obj A, H.obj B)) (b := (H.obj A, H.obj B))
    (f := (𝟙 (H.obj A), 𝟙 (H.obj B))) (g := (H.map (𝟙 A), H.map (𝟙 B)))
    (Iso.prod (H.mapId A).symm (H.mapId B).symm :
      ((𝟙 (H.obj A), 𝟙 (H.obj B)) : (H.obj A, H.obj B) ⟶ (H.obj A, H.obj B)) ≅
        (H.map (𝟙 A), H.map (𝟙 B)))
  have h2 := Pseudofunctor.StrongTrans.naturality_id_hom χK (H.obj A, H.obj B)
  have h3 := Pseudofunctor.StrongTrans.naturality_id_hom χH (A, B)
  refine core_natId' K h1 h2 h3 (τ := (S'.tensor.mapId (H.obj A, H.obj B)).hom)
    ?_ ?_ ?_ ?_
  · erw [Iso.trans_hom]
    rfl
  · erw [Iso.trans_hom]
    rfl
  · erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, PrelaxFunctor.map₂_comp]
    exact (Category.assoc _ _ _).symm
  · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (S''.tensor.mapId _).hom)
      ((S''.tensor.map₂_comp ((K.prod K).map₂ ((H.prod H).mapId (A, B)).inv)
        (((H.comp K).prod (H.comp K)).mapId (A, B)).hom).symm.trans
          (congrArg S''.tensor.map₂ (Prod.ext ?_ ?_))))
    · change K.map₂ (H.mapId A).inv ≫ K.map₂ (H.mapId A).hom ≫ (K.mapId (H.obj A)).hom =
        (K.mapId (H.obj A)).hom
      rw [← Category.assoc, ← K.map₂_comp, Iso.inv_hom_id, K.map₂_id, Category.id_comp]
    · change K.map₂ (H.mapId B).inv ≫ K.map₂ (H.mapId B).hom ≫ (K.mapId (H.obj B)).hom =
        (K.mapId (H.obj B)).hom
      rw [← Category.assoc, ← K.map₂_comp, Iso.inv_hom_id, K.map₂_id, Category.id_comp]

/-- `naturality_comp` of the comparison `K(χ•_H) ≫ χ•_K`. -/
theorem law_chiInv_natComp :
    NatComp (F := S.tensor.comp (H.comp K)) (G := ((H.comp K).prod (H.comp K)).comp S''.tensor)
      (fun X => K.map (χH.app X) ≫ χK.app (H.obj X.1, H.obj X.2))
      (fun f => pasteNat (K.mapSquare (χH.naturality f))
        (χK.naturality (H.map f.1 ×ₘ H.map f.2))) := by
  intro X Y Z f g
  have h1 := Pseudofunctor.StrongTrans.naturality_naturality_hom χK
    ((H.prod H).mapComp f g).symm
  have h2 := Pseudofunctor.StrongTrans.naturality_comp_hom χK ((H.prod H).map f)
    ((H.prod H).map g)
  have h3 := Pseudofunctor.StrongTrans.naturality_comp_hom χH f g
  refine aux1_core_natComp' K h1 h2 h3
    (τ := (S'.tensor.mapComp ((H.prod H).map f) ((H.prod H).map g)).hom) ?_ ?_ ?_ ?_
  · erw [Iso.trans_hom]
    rfl
  · erw [Iso.trans_hom]
    rfl
  · erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, PrelaxFunctor.map₂_comp]
    exact (Category.assoc _ _ _).symm
  · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (S''.tensor.mapComp _ _).hom)
      ((S''.tensor.map₂_comp ((K.prod K).map₂ ((H.prod H).mapComp f g).inv)
        (((H.comp K).prod (H.comp K)).mapComp f g).hom).symm.trans
          (congrArg S''.tensor.map₂ (Prod.ext ?_ ?_))))
    · change K.map₂ (H.mapComp f.1 g.1).inv ≫ K.map₂ (H.mapComp f.1 g.1).hom ≫
        (K.mapComp (H.map f.1) (H.map g.1)).hom = (K.mapComp (H.map f.1) (H.map g.1)).hom
      rw [← Category.assoc, ← K.map₂_comp, Iso.inv_hom_id, K.map₂_id, Category.id_comp]
    · change K.map₂ (H.mapComp f.2 g.2).inv ≫ K.map₂ (H.mapComp f.2 g.2).hom ≫
        (K.mapComp (H.map f.2) (H.map g.2)).hom = (K.mapComp (H.map f.2) (H.map g.2)).hom
      rw [← Category.assoc, ← K.map₂_comp, Iso.inv_hom_id, K.map₂_id, Category.id_comp]

end Backward

end Laws

end SymBicatComp
