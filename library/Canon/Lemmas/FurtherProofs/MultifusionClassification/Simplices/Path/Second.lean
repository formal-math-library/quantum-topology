/-
The second projection of the linear Gray category of squares.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Linear
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Path.Gray
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Path.Natural

/-!
# The second projection of squares

## Main definitions

* `pathGraySnd`: the strict functor to the endomorphisms of the last object.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells GrayWords
open GrayCategories (mkTwoFun heq_functor)
open CoherentSections (isEquivalence_precomp)

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {t : ι}
  {p : ∀ i, D.hom i t} {i j l m : ι}

namespace PathObj.Hom

variable {x y z : PathObj D p i j}

/-- Two 2-morphisms that agree on the square. -/
def Matches (f g : Hom x y) (η : f.fst ⟶ g.fst) (θ : f.snd ⟶ g.snd) : Prop :=
  ((D.right (p j)).map _ _).map η ▷ y.arrow ≫ g.iso.hom =
    f.iso.hom ≫ x.arrow ◁ ((D.left (p i)).map _ _).map θ

/-- Agreement on a square as an equation of elements. -/
theorem matches_iff {f g : Hom x y} {η : f.fst ⟶ g.fst} {θ : f.snd ⟶ g.snd} : Matches f g η θ ↔
    Cells.right y.arrow (tensorRight D (p j) (cell η)) * cell g.iso.hom =
      cell f.iso.hom * Cells.left x.arrow (tensorLeft D (p i) (cell θ)) := by
  rw [mapFun_cell, mapFun_cell, right_cell, left_cell, ← cell_comp, ← cell_comp, cell_inj]
  rfl

/-- Identities agree on a square. -/
theorem matches_id (f : Hom x y) : Matches f f (𝟙 f.fst) (𝟙 f.snd) :=
  matches_iff.2 (by rw [cell_id, cell_id, map_one, map_one, map_one, map_one, one_mul, mul_one])

/-- Composites of 2-morphisms that agree on a square agree. -/
theorem Matches.comp {f g h : Hom x y} {η : f.fst ⟶ g.fst} {η' : g.fst ⟶ h.fst}
    {θ : f.snd ⟶ g.snd} {θ' : g.snd ⟶ h.snd} (h₁ : Matches f g η θ) (h₂ : Matches g h η' θ') :
    Matches f h (η ≫ η') (θ ≫ θ') :=
  matches_iff.2 (by
    rw [cell_comp, cell_comp, map_mul, map_mul, map_mul, map_mul, mul_assoc, matches_iff.1 h₂,
      ← mul_assoc, matches_iff.1 h₁, mul_assoc])

/-- Whiskerings on the left of 2-morphisms that agree on a square agree. -/
theorem Matches.whiskerLeft (f : Hom x y) {g h : Hom y z} {η : g.fst ⟶ h.fst} {θ : g.snd ⟶ h.snd}
    (h₁ : Matches g h η θ) : Matches (f.comp g) (f.comp h) (f.fst ◁ η) (f.snd ◁ θ) := by
  have h₂ := congrArg (Cells.left (((D.right (p j)).map _ _).obj f.fst)) (matches_iff.1 h₁)
  have h₃ := exchange f.iso.hom (((D.left (p i)).map _ _).map θ)
  rw [map_mul, map_mul, left_right_apply, mapFun_cell, mapFun_cell] at h₂
  rw [left_comp_apply, left_comp_apply] at h₃
  refine matches_iff.2 ?_
  rw [cell_iso_comp, cell_iso_comp]
  refine (congrArg (fun t => Cells.right z.arrow t * _) ((cell_map_whiskerLeft _ _ _).trans
    (left_cell _ _).symm)).trans (Eq.trans ?_ (congrArg (fun t => _ * Cells.left x.arrow t)
      ((cell_map_whiskerLeft _ _ _).trans (left_cell _ _).symm)).symm)
  rw [← mul_assoc, h₂, mul_assoc, h₃, mul_assoc]

/-- Whiskerings on the right of 2-morphisms that agree on a square agree. -/
theorem Matches.whiskerRight {f g : Hom x y} {η : f.fst ⟶ g.fst} {θ : f.snd ⟶ g.snd}
    (h₁ : Matches f g η θ) (h : Hom y z) :
    Matches (f.comp h) (g.comp h) (η ▷ h.fst) (θ ▷ h.snd) := by
  have h₂ := congrArg (Cells.right (((D.left (p i)).map _ _).obj h.snd)) (matches_iff.1 h₁)
  have h₃ := exchange (((D.right (p j)).map _ _).map η) h.iso.hom
  rw [map_mul, map_mul, ← left_right_apply, mapFun_cell, mapFun_cell] at h₂
  rw [right_comp_apply, right_comp_apply] at h₃
  refine matches_iff.2 ?_
  rw [cell_iso_comp, cell_iso_comp]
  refine (congrArg (fun t => Cells.right z.arrow t * _) ((cell_map_whiskerRight _ _ _).trans
    (right_cell _ _).symm)).trans (Eq.trans ?_ (congrArg (fun t => _ * Cells.left x.arrow t)
      ((cell_map_whiskerRight _ _ _).trans (right_cell _ _).symm)).symm)
  rw [← mul_assoc, ← h₃, mul_assoc, h₂, mul_assoc]

/-- Products on the left with the sides of a square preserve agreement. -/
theorem Matches.left (a : PathObj D p l i) {f g : Hom x y} {η : f.fst ⟶ g.fst} {θ : f.snd ⟶ g.snd}
    (h : Matches f g η θ) : Matches (Hom.left a f) (Hom.left a g)
      (((D.left a.fst).map _ _).map η) (((D.left a.snd).map _ _).map θ) :=
  matches_iff.2 (pasteLeft_natural a.arrow f.iso g.iso (matches_iff.1 h))

/-- Products on the right with the sides of a square preserve agreement. -/
theorem Matches.right (b : PathObj D p j l) {f g : Hom x y} {η : f.fst ⟶ g.fst} {θ : f.snd ⟶ g.snd}
    (h : Matches f g η θ) : Matches (Hom.right f b) (Hom.right g b)
      (((D.right b.fst).map _ _).map η) (((D.right b.snd).map _ _).map θ) :=
  matches_iff.2 (pasteRight_natural f.iso g.iso b.arrow (matches_iff.1 h))

/-- The interchanges of the two sides agree on the squares. -/
theorem matches_interchange {a a' : PathObj D p i j} {b b' : PathObj D p j l} (f : Hom a a')
    (g : Hom b b') : Matches ((Hom.right f b).comp (Hom.left a' g))
      ((Hom.left a g).comp (Hom.right f b')) (D.interchange f.fst g.fst).hom
      (D.interchange f.snd g.snd).hom := by
  refine matches_iff.2 ?_
  rw [cell_iso_comp, cell_iso_comp]
  exact paste_interchange f.iso g.iso

/-- Sums of 2-morphisms that agree on a square agree. -/
theorem Matches.add {f g : Hom x y} {η η' : f.fst ⟶ g.fst} {θ θ' : f.snd ⟶ g.snd}
    (h : Matches f g η θ) (h' : Matches f g η' θ') : Matches f g (η + η') (θ + θ') := by
  have := ((D.right (i := i) (p j)).linear x.fst y.fst).1
  have := ((D.left (l := t) (p i)).linear x.snd y.snd).1
  rw [Matches, Functor.map_add, Functor.map_add, LocallyLinear.add_whiskerRight k,
    LocallyLinear.whiskerLeft_add k, Preadditive.add_comp, Preadditive.comp_add, h, h']

/-- Multiples of 2-morphisms that agree on a square agree. -/
theorem Matches.smul (c : k) {f g : Hom x y} {η : f.fst ⟶ g.fst} {θ : f.snd ⟶ g.snd}
    (h : Matches f g η θ) : Matches f g (c • η) (c • θ) := by
  have := ((D.right (i := i) (p j)).linear x.fst y.fst).2
  have := ((D.left (l := t) (p i)).linear x.snd y.snd).2
  rw [Matches, Functor.map_smul, Functor.map_smul, LocallyLinear.smul_whiskerRight,
    LocallyLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, h]

section Second

variable (hp : ∀ i (x y : D.hom t t), ((D.left (l := t) (p i)).map x y).IsEquivalence)

include hp in
/-- A 2-morphism of first sides determines one of second sides. -/
theorem exists_matches (f g : Hom x y) (η : f.fst ⟶ g.fst) : ∃! θ, Matches f g η θ := by
  have h₁ := hp i x.snd y.snd
  have h₂ := isEquivalence_precomp x.isEquivalence (D.tensor (p i) y.snd)
  let Φ := (D.left (p i)).map x.snd y.snd ⋙ precomp _ x.arrow
  refine ⟨Φ.preimage (f.iso.inv ≫ ((D.right (p j)).map _ _).map η ▷ y.arrow ≫ g.iso.hom), ?_,
    fun θ h => Φ.map_injective ?_⟩
  · exact ((Iso.inv_comp_eq _).1 (Φ.map_preimage _).symm)
  · rw [Φ.map_preimage]
    exact ((Iso.inv_comp_eq _).2 h).symm

/-- The 2-morphism of the second sides. -/
noncomputable def second {f g : Hom x y} (η : f ⟶ g) : f.snd ⟶ g.snd :=
  (exists_matches hp f g η).choose

/-- The 2-morphism of second sides agrees with that of first sides on the square. -/
theorem matches_second {f g : Hom x y} (η : f ⟶ g) : Matches f g η (second hp η) :=
  (exists_matches hp f g η).choose_spec.1

/-- The 2-morphism of second sides is determined by the square. -/
theorem second_eq {f g : Hom x y} {η : f ⟶ g} {θ : f.snd ⟶ g.snd} (h : Matches f g η θ) :
    second hp η = θ :=
  (exists_matches hp f g η).unique (matches_second hp η) h

end Second

end PathObj.Hom

open PathObj PathObj.Hom

section

variable (hp : ∀ i (x y : D.hom t t), ((D.left (l := t) (p i)).map x y).IsEquivalence)

/-- The second sides of squares, as a strict 2-functor. -/
noncomputable def sndFun : LinearTwoFun (squares D p i j) (D.hom t t) PathObj.snd :=
  mkTwoFun _ (fun _ _ =>
      { obj := Hom.snd
        map := second hp
        map_id := fun f => second_eq hp (matches_id f)
        map_comp := fun η θ => second_eq hp ((matches_second hp η).comp (matches_second hp θ)) })
    (fun _ _ => ⟨⟨second_eq hp ((matches_second hp _).add (matches_second hp _))⟩,
      ⟨fun _ c => second_eq hp ((matches_second hp _).smul c)⟩⟩) (fun _ => rfl) (fun _ _ => rfl)
    (fun f _ _ θ => heq_of_eq (second_eq hp ((matches_second hp θ).whiskerLeft f)))
    (fun η g => heq_of_eq (second_eq hp ((matches_second hp η).whiskerRight g)))

/-- The strict functor to the endomorphisms of the last object. -/
noncomputable def pathGraySnd : pathGray D p ⟶ D.reindex (fun _ : ι => t) where
  obj _ _ := PathObj.snd
  fn _ _ := sndFun hp
  obj_unit _ := rfl
  obj_tensor _ _ := rfl
  fn_left a _ _ := heq_functor (B := D.hom t t) rfl rfl fun η =>
    congrArg GrayCategories.cell (second_eq hp ((matches_second hp η).left a))
  fn_right b _ _ := heq_functor (B := D.hom t t) rfl rfl fun η =>
    congrArg GrayCategories.cell (second_eq hp ((matches_second hp η).right b))
  fn_interchange f g := heq_of_eq (second_eq hp (matches_interchange f g))

end

end FurtherProofs.MultifusionClassification
