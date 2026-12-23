/-
Squares with identities on two sides.
-/
import Canon.Lemmas.Bicategory.OverCell

/-!
# Squares with identities on two sides

An isomorphism between parallel 1-morphisms is a square with an identity on one side and a
1-morphism isomorphic to an identity on the other. Such squares are natural and may be pasted if the
isomorphisms are.

* `FurtherNotions.FusionTwo.padSquare`: the square of an isomorphism.
* `FurtherNotions.FusionTwo.padSquare_squareComm`, `FurtherNotions.FusionTwo.padSquare_legsComm`:
  naturality on either side.
* `FurtherNotions.FusionTwo.pasteNat_padSquare`: pasted squares.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open CategoryTheory.Bicategory (pasteNat idNat)
open scoped Pseudofunctor.StrongTrans

namespace FurtherNotions.FusionTwo

variable {R : Type u₁} [Bicategory.{w₁, v₁} R] {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

section Square

variable {z q z' q' : Q} {a b : z ⟶ q} {a' b' : z' ⟶ q'} {w : q ⟶ q} {w' : q' ⟶ q'}

/-- An isomorphism as a square. -/
def padSquare (i : w ≅ 𝟙 q) (s : a ≅ b) : 𝟙 z ≫ b ≅ a ≫ w :=
  λ_ b ≪≫ s.symm ≪≫ (ρ_ a).symm ≪≫ whiskerLeftIso a i.symm

/-- The square of an isomorphism followed by another one. -/
theorem padSquare_trans (i : w ≅ 𝟙 q) (s : a ≅ b) {c : z ⟶ q} (t : c ≅ b) :
    𝟙 z ◁ t.hom ≫ (padSquare i s).hom = (padSquare i (s ≪≫ t.symm)).hom := by
  simp [padSquare]

/-- A square that becomes that of an isomorphism when its end is replaced. -/
theorem eq_padSquare {i : w ≅ 𝟙 q} {s : a ≅ b} {c : z ⟶ q} {t : c ≅ b} {n : 𝟙 z ≫ c ≅ a ≫ w}
    {P : 𝟙 z ≫ b ≅ a ≫ w} {u : a ≅ a} (h : 𝟙 z ◁ t.hom ≫ P.hom = n.hom ≫ u.hom ▷ w)
    (hP : P = padSquare i s) (hu : u = Iso.refl a) : n = padSquare i (s ≪≫ t.symm) := by
  subst hP hu
  rw [padSquare_trans] at h
  exact Iso.ext (by simpa using h.symm)

/-- Squares of isomorphisms commute with squares on both sides if the isomorphisms do. -/
theorem padSquare_squareComm {u : z ⟶ z'} {v : q ⟶ q'} {n : u ≫ a' ≅ a ≫ v} {n' : u ≫ b' ≅ b ≫ v}
    {s : a ≅ b} {s' : a' ≅ b'} (h : SquareComm n n' s.hom s'.hom) {i : w ≅ 𝟙 q} {i' : w' ≅ 𝟙 q'}
    {p : v ≫ w' ≅ w ≫ v} (hp : SquareComm p (idNat v) i.hom i'.hom) :
    SquareComm (pasteNat (idNat u) n') (pasteNat n p) (padSquare i s).hom (padSquare i' s').hom :=
  (SquareComm.leftUnitor_hom n').comp ((SquareComm.inv _ _ h).comp
    ((SquareComm.inv (ρ_ a) (ρ_ a') (SquareComm.rightUnitor_hom n)).comp
      ((SquareComm.inv _ _ hp).whiskerLeft n)))

/-- A unit square before a square. -/
theorem legsComm_unit_sqVPaste {e : z ⟶ z'} {d : q ⟶ q'} (T : b ≫ d ≅ e ≫ b') :
    LegsComm (sqVPaste (λ_ e ≪≫ (ρ_ e).symm) T) T (λ_ b).hom (λ_ b').hom := by
  simp only [LegsComm, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  bicategory

/-- A unit square after a square. -/
theorem legsComm_sqVPaste_unit {e : z ⟶ z'} {d : q ⟶ q'} (T : b ≫ d ≅ e ≫ b') :
    LegsComm (sqVPaste T (λ_ d ≪≫ (ρ_ d).symm)) T (ρ_ b).hom (ρ_ b').hom := by
  simp only [LegsComm, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  bicategory

end Square

/-- The image of an identity square. -/
theorem squareComm_mapSquare_idNat (F : R ⥤ᵖ Q) {a b : R} (x : a ⟶ b) :
    SquareComm (F.mapSquare (idNat x)) (idNat (F.map x)) (F.mapId a).hom (F.mapId b).hom := by
  have h : F.map₂ (λ_ x).inv ≫ (F.mapComp (𝟙 a) x).hom =
      (λ_ (F.map x)).inv ≫ (F.mapId a).inv ▷ F.map x := by
    rw [← cancel_epi (F.map₂ (λ_ x).hom), ← F.map₂_comp_assoc, Iso.hom_inv_id, F.map₂_id,
      F.map₂_left_unitor]
    simp
  simp only [SquareComm, idNat, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, Category.assoc, reassoc_of% h,
    F.map₂_right_unitor, inv_hom_whiskerRight, Category.comp_id, Iso.inv_hom_id_assoc]

/-- The naturality at an identity. -/
theorem squareComm_naturality_id {F F' : R ⥤ᵖ Q} (t : F ⟶ F') (a : R) :
    SquareComm (t.naturality (𝟙 a)).symm (idNat (t.app a)) (F.mapId a).hom (F'.mapId a).hom := by
  have h := t.naturality_id a
  simp only [SquareComm, idNat, Iso.trans_hom, Iso.symm_hom]
  rw [Iso.eq_inv_comp, reassoc_of% h]
  simp

section Image

variable (F : R ⥤ᵖ Q)

/-- The image of the square of an isomorphism. -/
theorem mapSquare_padSquare_hom {z q : R} {a b : z ⟶ q} {w : q ⟶ q} (i : w ≅ 𝟙 q) (s : a ≅ b) :
    (F.mapSquare (padSquare i s)).hom = (F.mapId z).hom ▷ F.map b ≫ (λ_ _).hom ≫ F.map₂ s.inv ≫
      (ρ_ _).inv ≫ F.map a ◁ ((F.mapId _).inv ≫ F.map₂ i.inv) := by
  have h : F.map₂ (ρ_ a).inv ≫ (F.mapComp a (𝟙 _)).hom =
      (ρ_ (F.map a)).inv ≫ F.map a ◁ (F.mapId _).inv := by
    rw [← cancel_epi (F.map₂ (ρ_ a).hom), ← F.map₂_comp_assoc, Iso.hom_inv_id, F.map₂_id,
      F.map₂_right_unitor]
    simp
  simp only [Pseudofunctor.mapSquare, padSquare, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, Category.assoc, whiskerLeftIso_hom,
    F.map₂_left_unitor, F.map₂_whisker_left, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id, reassoc_of% h, Bicategory.whiskerLeft_comp]

/-- Pasted squares of isomorphisms. -/
theorem pasteNat_padSquare {y m : R} {z : Q} {a b : z ⟶ F.obj y} {a' b' : y ⟶ m} {w : m ⟶ m}
    (i : w ≅ 𝟙 m) (s : a ≅ b) (s' : a' ≅ b') :
    pasteNat (padSquare (F.mapId y) s) (F.mapSquare (padSquare i s')) =
      padSquare (F.map₂Iso i ≪≫ F.mapId m)
        (whiskerRightIso s _ ≪≫ whiskerLeftIso b (F.map₂Iso s')) := by
  ext
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    mapSquare_padSquare_hom]
  simp only [padSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Iso.trans_inv,
    whiskerRightIso_inv, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_inv]
  calc
    _ = 𝟙 _ ⊗≫ s.inv ▷ F.map b' ⊗≫ a ◁ ((F.mapId _).inv ≫ (F.mapId _).hom) ▷ F.map b' ⊗≫
        a ◁ F.map₂ s'.inv ⊗≫ (a ≫ F.map a') ◁ ((F.mapId _).inv ≫ F.map₂ i.inv) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (s.inv ▷ F.map b' ≫ a ◁ F.map₂ s'.inv) ⊗≫
        (a ≫ F.map a') ◁ ((F.mapId _).inv ≫ F.map₂ i.inv) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by
      rw [← whisker_exchange]; bicategory

/-- Squares of isomorphisms are the legs of a square if the isomorphisms are. -/
theorem padSquare_legsComm {o m : R} {o' m' : Q} {a b : o ⟶ m} {a' b' : o' ⟶ m'} {e : F.obj o ⟶ o'}
    {d : F.obj m ⟶ m'} {s : a ≅ b} {s' : a' ≅ b'} {T : F.map a ≫ d ≅ e ≫ a'}
    {T' : F.map b ≫ d ≅ e ≫ b'} {w : m ⟶ m} {w' : m' ⟶ m'} {i : w ≅ 𝟙 m} {i' : w' ≅ 𝟙 m'}
    {S : F.map (𝟙 o) ≫ e ≅ e ≫ 𝟙 o'} {U : F.map w ≫ d ≅ d ≫ w'}
    (hS : LegsComm S (λ_ e ≪≫ (ρ_ e).symm) (F.mapId o).hom (𝟙 _))
    (hU : LegsComm U (λ_ d ≪≫ (ρ_ d).symm) (F.map₂ i.hom ≫ (F.mapId m).hom) i'.hom)
    (hT : LegsComm T T' (F.map₂ s.hom) s'.hom) :
    LegsComm (sqVPaste S T') (sqVPaste T U) (F.mapSquare (padSquare i s)).hom
      (padSquare i' s').hom := by
  have h₁ := hS.sqVPaste (LegsComm.refl T')
  have h₂ := legsComm_unit_sqVPaste T'
  have h₃ : LegsComm T' T (F.map₂ s.inv) s'.inv := LegsComm.inv (F.map₂Iso s) s' hT
  have h₄ := LegsComm.inv (ρ_ _) (ρ_ _) (legsComm_sqVPaste_unit T)
  have h₅ := (LegsComm.refl T).sqVPaste (LegsComm.inv (F.map₂Iso i ≪≫ F.mapId m) i' hU)
  refine (h₁.comp (h₂.comp (h₃.comp (h₄.comp h₅)))).of_eq ?_ ?_
  · simp [mapSquare_padSquare_hom]
  · simp [padSquare]

/-- The unit square of a composite with an image. -/
theorem legsComm_idOver_mapSquare_unit {m n : R} {z : Q} (e : z ⟶ F.obj m) (c : m ⟶ n) :
    LegsComm (pasteNat (F.idOver e) (F.mapSquare (λ_ c ≪≫ (ρ_ c).symm)))
      (λ_ (e ≫ F.map c) ≪≫ (ρ_ _).symm) (𝟙 _) (F.mapId n).hom := by
  have h := squareComm_mapSquare_idNat F c
  have e₁ : (F.mapSquare (λ_ c ≪≫ (ρ_ c).symm)).hom = (F.mapSquare (idNat c)).inv :=
    congrArg Iso.hom (F.mapSquare_symm (idNat c))
  have h₁ : (F.mapSquare (λ_ c ≪≫ (ρ_ c).symm)).hom ≫ F.map c ◁ (F.mapId n).hom =
      (F.mapId m).hom ▷ F.map c ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
    rw [e₁, Iso.inv_comp_eq]
    unfold SquareComm at h
    rw [reassoc_of% h.symm]
    simp [idNat]
  simp only [LegsComm, pasteNat, Pseudofunctor.idOver, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ e ◁ ((F.mapId m).inv ≫ (F.mapId m).hom) ▷ F.map c ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ e ◁ (F.mapId m).inv ▷ F.map c ⊗≫
        e ◁ ((F.mapId m).hom ▷ F.map c ≫ (λ_ _).hom ≫ (ρ_ _).inv) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [← h₁]; bicategory

end Image

/-- The unit square of a 1-morphism. -/
theorem legsComm_unit {z y : Q} {w : z ⟶ z} (i : w ≅ 𝟙 z) (c : z ⟶ y) :
    LegsComm (whiskerRightIso i c ≪≫ λ_ c ≪≫ (ρ_ c).symm) (λ_ c ≪≫ (ρ_ c).symm) i.hom (𝟙 _) := by
  simp [LegsComm]

/-- The unit square of a composite. -/
theorem legsComm_pasteNat_unit {z y q : Q} {w : z ⟶ z} (i : w ≅ 𝟙 z) (c : z ⟶ y) (d : y ⟶ q) :
    LegsComm (pasteNat (whiskerRightIso i c ≪≫ λ_ c ≪≫ (ρ_ c).symm) (idNat d).symm)
      (λ_ (c ≫ d) ≪≫ (ρ_ _).symm) i.hom (𝟙 _) := by
  simp only [LegsComm, pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Iso.trans_inv, Iso.symm_inv]
  bicategory

end FurtherNotions.FusionTwo
