/-
The double braiding of an endomorphism of the unit along a 1-morphism from the image of the unit.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Descent.Natural
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.Collapse
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.ImageSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.TransparentCommuting
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.TransparentUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CommutingEquivalent

/-!
# Transparency along a 1-morphism

Let `K` be a central homomorphism from a braided monoidal 2-category with unit `I`, and let
`u : K I ⟶ K b` commute with all endomorphisms of the unit. An endomorphism `f` of `I` is
transparent at `I`. The double half-braiding of `K f` is natural along `u`, so the image of the
double braiding of `f` with `b` is trivial along `u`.

## Main results

* `FurtherProofs.EmergentFermions.whiskerLeft_eq_of_natural`: double half-braidings along a
  1-morphism.
* `FurtherProofs.EmergentFermions.overCell_natural_left`: the naturality of the double braiding
  lies over that of the double half-braiding.
* `FurtherProofs.EmergentFermions.whiskerLeft_map₂_collapse`: the image of the double braiding.
-/

universe w w₁ w₂ v v₁ v₂ u u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

section Plain

variable {B : Type u} [Bicategory.{w, v} B] {a b a' b' : B} {x : a ⟶ b} {x' : a' ⟶ b'}
  {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂}

/-- Along an equivalence every 2-isomorphism of the second leg has a partner. -/
theorem exists_iso_legsComm (hx : IsEquivalence x') (n : u ≫ x' ≅ x ≫ v) (m : u₂ ≫ x' ≅ x ≫ v₂)
    (t : v ≅ v₂) : ∃ s : u ≅ u₂, LegsComm n m s.hom t.hom := by
  obtain ⟨r, ⟨i⟩, ⟨j⟩⟩ := hx
  let κ := n ≪≫ whiskerLeftIso x t ≪≫ m.symm
  refine ⟨(whiskerRightIsoEquiv i j _ _).symm κ, ?_⟩
  have h : ((whiskerRightIsoEquiv i j _ _).symm κ).hom ▷ x' = κ.hom :=
    congrArg Iso.hom ((whiskerRightIsoEquiv i j _ _).apply_symm_apply κ)
  rw [LegsComm, h]
  simp [κ]

/-- 2-morphisms of the second leg agree along `z ≫ x` if their partners agree along `z`. -/
theorem whiskerLeft_eq_of_legsComm {s s' : u ⟶ u₂} {t t' : v ⟶ v₂} (h : LegsComm n m s t)
    (h' : LegsComm n m s' t') {c : B} {z : c ⟶ a} (hz : z ◁ s = z ◁ s') :
    (z ≫ x) ◁ t = (z ≫ x) ◁ t' := by
  have e {s : u ⟶ u₂} {t : v ⟶ v₂} (h : LegsComm n m s t) :
      (z ≫ x) ◁ t = (α_ _ _ _).hom ≫ z ◁ n.inv ≫ (α_ _ _ _).inv ≫ (z ◁ s) ▷ x' ≫ (α_ _ _ _).hom ≫
        z ◁ m.hom ≫ (α_ _ _ _).inv := by
    have h₁ : x ◁ t = n.inv ≫ s ▷ x' ≫ m.hom := by
      rw [show s ▷ x' ≫ m.hom = n.hom ≫ x ◁ t from h, Iso.inv_hom_id_assoc]
    simp [comp_whiskerLeft, h₁]
  rw [e h, e h', hz]

/-- The image of a collapse is trivial along `t` if its ends commute with the square along `t`. -/
theorem whiskerLeft_map₂_collapse_eq_id {D : Type u₂} [Bicategory.{w₂, v₂} D] (G : B ⥤ᵖ D)
    {r : a ⟶ a} {r' : a' ⟶ a'} (n : u ≫ r' ≅ r ≫ u) (e : r ≅ 𝟙 a) (e' : r' ≅ 𝟙 a') {c : D}
    {t : c ⟶ G.obj a}
    (h : t ◁ G.map₂ (n.hom ≫ e.hom ▷ u ≫ (λ_ u).hom) = t ◁ G.map₂ (u ◁ e'.hom ≫ (ρ_ u).hom)) :
    t ◁ G.map₂ (collapse n e e').hom = 𝟙 _ := by
  let R := whiskerLeftIso u e' ≪≫ ρ_ u
  have h₁ : (collapse n e e').hom = R.inv ≫ n.hom ≫ e.hom ▷ u ≫ (λ_ u).hom := by
    simp [collapse, R]
  have h₂ : R.inv ≫ u ◁ e'.hom ≫ (ρ_ u).hom = 𝟙 u := R.inv_hom_id
  rw [h₁, G.map₂_comp, Bicategory.whiskerLeft_comp, h, ← Bicategory.whiskerLeft_comp,
    ← G.map₂_comp, h₂, G.map₂_id, Bicategory.whiskerLeft_id]

end Plain

section HalfBraided

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {a b : M}

/-- Let `u : a ⟶ b` commute with the squares at an endomorphism `f` of `a` over which there are
natural cells. If the double half-braiding of `f` with `a` is trivial, then that with `b` is trivial
along `u`. -/
theorem whiskerLeft_eq_of_natural {h : TwoHalfBraiding MC a} {k : TwoHalfBraiding MC b} {f : a ⟶ a}
    {c : CellOver MC.toTensorAssociator h.app h.app f} (hc : CellNatural h.squares h.squares c)
    {u : a ⟶ b}
    (hu : ∀ γ : MC.tensorHom u (𝟙 a) ≫ k.app a ≅ h.app a ≫ MC.tensorHom (𝟙 a) u,
      SquareComm (pasteNat (MC.tensorInterchange u f).symm (k.squares f))
        (pasteNat (h.squares f) (MC.tensorInterchange f u)) γ.hom γ.hom)
    {η : h.app a ≫ h.app a ≅ 𝟙 _}
    (hη : SquareComm (pasteNat (c a) (h.squares f)) (idNat _) η.hom η.hom)
    (ε : h.app b ≫ k.app a ≅ 𝟙 _) :
    MC.tensorHom (𝟙 a) u ◁ (MC.tensorHom f (𝟙 b) ◁ ε.hom ≫ (idNat _).hom) =
      MC.tensorHom (𝟙 a) u ◁ ((pasteNat (c b) (k.squares f)).hom ≫
        ε.hom ▷ MC.tensorHom f (𝟙 b)) := by
  -- the cell over `u` at `a` for which the trivialisations agree along `u`
  let K : h.app a ≫ MC.tensorHom u (𝟙 a) ≫ k.app a ≅
      h.app a ≫ h.app a ≫ MC.tensorHom (𝟙 a) u :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (h.squares u).symm _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ ε ≪≫
      ρ_ _ ≪≫ (λ_ _).symm ≪≫ whiskerRightIso η.symm _ ≪≫ α_ _ _ _
  obtain ⟨e, ⟨i⟩, ⟨j⟩⟩ := isEquivalence_app h a
  let γ := (whiskerLeftIsoEquiv i j _ _).symm K
  have hγ : h.app a ◁ γ.hom = K.hom :=
    congrArg Iso.hom ((whiskerLeftIsoEquiv i j _ _).apply_symm_apply K)
  let n := MC.tensorInterchange f u
  have H := (SquareComm.associator_inv n (c b) (k.squares f)).comp <|
    ((squareComm_of_cellNatural hc u).whiskerRight (k.squares f)).comp <|
    (SquareComm.associator_hom _ _ _).comp <| ((hu γ).whiskerLeft (c a)).comp <|
    (SquareComm.associator_inv _ _ _).comp <| (hη.whiskerRight n).comp <|
    (SquareComm.leftUnitor_hom n).comp (SquareComm.rightUnitor_inv n)
  refine SquareComm.whiskerLeft_of_pasteNat n ?_
  rw [hγ] at H
  simpa [K] using H

end HalfBraided

section Central

open FarTopology.Fusion.Descent MonoidalHomomorphismData

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {P : Type u₂} [Bicategory.{w₂, v₂} P] {MP : MonoidalBicategory P}
  {K : CentralHomomorphism Br MP}

variable (K) in
/-- A trivialisation of a double braiding lies over one of the double half-braiding. -/
theorem exists_overCell_trivialisation {x y : Z}
    (τ : Br.braiding.bApp x y ≫ Br.braiding.bApp y x ≅ 𝟙 _) :
    ∃ t : (K.halfBraiding x).app (K.obj y) ≫ (K.halfBraiding y).app (K.obj x) ≅ 𝟙 _,
      (hom K).toPseudofunctor.OverCell ((hom K).toPseudofunctor.compOver (K.u x y) (K.u y x))
        ((hom K).toPseudofunctor.idOver ((hom K).χApp x y)) t.hom τ.hom :=
  exists_iso_legsComm (isEquivalence_χ K x y) _ _ (K.map₂Iso τ)

/-- The two sides of the naturality of the double braiding at `f ⊗ 1` lie under those of the double
half-braiding. -/
theorem overCell_natural_left {x y y' : Z} {f : y ⟶ y'}
    {t : (K.halfBraiding y).app (K.obj x) ≫ (K.halfBraiding x).app (K.obj y) ≅ 𝟙 _}
    {t' : (K.halfBraiding y').app (K.obj x) ≫ (K.halfBraiding x).app (K.obj y') ≅ 𝟙 _}
    {τ : Br.braiding.bApp y x ≫ Br.braiding.bApp x y ≅ 𝟙 _}
    {τ' : Br.braiding.bApp y' x ≫ Br.braiding.bApp x y' ≅ 𝟙 _}
    (hτ : (hom K).toPseudofunctor.OverCell ((hom K).toPseudofunctor.compOver (K.u y x) (K.u x y))
      ((hom K).toPseudofunctor.idOver ((hom K).χApp y x)) t.hom τ.hom)
    (hτ' : (hom K).toPseudofunctor.OverCell
      ((hom K).toPseudofunctor.compOver (K.u y' x) (K.u x y'))
      ((hom K).toPseudofunctor.idOver ((hom K).χApp y' x)) t'.hom τ'.hom) :
    (hom K).toPseudofunctor.OverCell
        ((hom K).toPseudofunctor.compOver (passSquare' K x f)
          ((hom K).toPseudofunctor.compOver (K.u y' x) (K.u x y')))
        (passSquare' K x f)
        ((pasteNat (K.cell f (K.obj x)) ((K.halfBraiding x).squares (K.map f))).hom ≫
          t.hom ▷ MP.tensorHom (K.map f) (𝟙 (K.obj x)) ≫ (λ_ _).hom)
        (((doubleBraiding Br.braiding).naturality (f ×ₘ 𝟙 x)).hom ≫
          τ.hom ▷ MZ.tensorHom f (𝟙 x) ≫ (λ_ _).hom) ∧
      (hom K).toPseudofunctor.OverCell
        ((hom K).toPseudofunctor.compOver (passSquare' K x f)
          ((hom K).toPseudofunctor.compOver (K.u y' x) (K.u x y')))
        (passSquare' K x f)
        (MP.tensorHom (K.map f) (𝟙 (K.obj x)) ◁ t'.hom ≫ (ρ_ _).hom)
        (MZ.tensorHom f (𝟙 x) ◁ τ'.hom ≫ (ρ_ _).hom) :=
  ⟨((overCell_bNat_left K x f).pasteNat (overCell_bNat_right K x f)).comp
    ((hτ.whiskerRight (passSquare' K x f)).comp (Pseudofunctor.OverCell.leftUnitor_hom _)),
    (hτ'.whiskerLeft (passSquare' K x f)).comp (Pseudofunctor.OverCell.rightUnitor_hom _)⟩

/-- **The double braiding of an endomorphism `f` of the unit with `b` becomes trivial along a
1-morphism** `u : K I ⟶ K b` that commutes with all endomorphisms of the unit. -/
theorem whiskerLeft_map₂_collapse {b : Z} (f : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit)
    (τ : (doubleBraiding Br.braiding).app (MZ.tensorUnit.unit, b) ≅ 𝟙 _)
    {u : K.obj MZ.tensorUnit.unit ⟶ K.obj b} (hu : CommutesWith ⊤
      (K.halfBraiding MZ.tensorUnit.unit).squares (K.halfBraiding b).squares u) :
    (MP.tensorHom (𝟙 (K.obj MZ.tensorUnit.unit)) u ≫ (hom K).χApp MZ.tensorUnit.unit b) ◁
      K.map₂ (collapse ((doubleBraiding Br.braiding).naturality (f ×ₘ 𝟙 b)) τ τ).hom = 𝟙 _ := by
  obtain ⟨τ₀, hτ₀⟩ := isTransparentAt_unit Br f
  obtain ⟨t₀, ht₀⟩ := exists_overCell_trivialisation K τ₀
  obtain ⟨t, ht⟩ := exists_overCell_trivialisation K τ
  have h₀ : SquareComm (pasteNat (K.cell f (K.obj MZ.tensorUnit.unit))
      ((K.halfBraiding MZ.tensorUnit.unit).squares (K.map f))) (idNat _) t₀.hom t₀.hom := by
    obtain ⟨h₁, h₂⟩ := overCell_natural_left (f := f) ht₀ ht₀
    have h₃ := (isEquivalence_χ K _ _).whiskerRight_injective
      ((Iso.cancel_iso_hom_right _ _ (passSquare' K _ f)).1 ((Eq.subst
        (motive := fun x => LegsComm _ _ _ (K.map₂ x)) hτ₀ h₁).trans h₂.symm))
    rw [SquareComm, idNat, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq,
      Category.assoc, h₃]
  have h₁ := whiskerLeft_eq_of_natural (K.cell_natural f)
    (fun γ => hu.natural_of_isEquivalence ⟨K.ι.inv, ⟨K.ι.unit⟩, ⟨K.ι.counit⟩⟩ γ (K.map f)) h₀ t
  obtain ⟨h₂, h₃⟩ := overCell_natural_left (f := f) ht ht
  refine whiskerLeft_map₂_collapse_eq_id K.toPseudofunctor _ τ τ
    (whiskerLeft_eq_of_legsComm h₂ h₃ (z := MP.tensorHom (𝟙 _) u) ?_)
  have h₄ := h₁ =≫ MP.tensorHom (𝟙 _) u ◁ (λ_ _).hom
  simp only [← Bicategory.whiskerLeft_comp, Category.assoc] at h₄
  simpa [idNat] using h₄.symm

end Central

end FurtherProofs.EmergentFermions
