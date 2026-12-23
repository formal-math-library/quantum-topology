/-
The associator commutes with the two pastings of three cells.
-/
import Canon.Lemmas.Bicategory.OverInverse
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.CocycleSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.UnitPasting

/-!
# Pasting cells is associative

Three cells over a 1-morphism between half-braided objects paste to two cells, at `(x ⊗ y) ⊗ z` and
at `x ⊗ (y ⊗ z)`. The associator commutes with them, because both half-braidings satisfy the cocycle
law.

## Main definitions and results

* `FurtherProofs.EmergentFermions.legSquare`: a square moved along an invertible 2-morphism.
* `FurtherProofs.EmergentFermions.cellsCommute_assoc`: the associator commutes with the cells.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D]

section Legs

variable {S : TensorAssociator D} {a a' : D} {h : BraidFamily S a} {h' : BraidFamily S a'}
  {f : a ⟶ a'} {x y z x' y' : D} {p p₁ p₂ : x ⟶ x'} {q q₁ : y ⟶ y'}

/-- A square at a 1-morphism, moved along an invertible 2-morphism. -/
def legSquare (e : p ≅ p₁) (P : BraidSquare h h' f p₁) : BraidSquare h h' f p :=
  whiskerRightIso (S.tensorHomIso (Iso.refl f) e) _ ≪≫ P ≪≫
    whiskerLeftIso _ (S.tensorHomIso e.symm (Iso.refl f))

/-- The square moved along an identity. -/
theorem legSquare_refl (P : BraidSquare h h' f p) : legSquare (Iso.refl p) P = P := by
  have h₁ : S.tensorHomIso (Iso.refl f) (Iso.refl p) = Iso.refl _ :=
    Iso.ext (S.tensor.map₂_id (f ×ₘ p))
  have h₂ : S.tensorHomIso (Iso.refl p) (Iso.refl f) = Iso.refl _ :=
    Iso.ext (S.tensor.map₂_id (p ×ₘ f))
  ext
  simp [legSquare, h₁, h₂]

/-- The moved square against the given one. -/
theorem legsComm_legSquare (e : p ≅ p₁) (P : BraidSquare h h' f p₁) :
    LegsComm P (legSquare e P) (S.tensorHomIso (Iso.refl f) e.symm).hom
      (S.tensorHomIso e.symm (Iso.refl f)).hom := by
  have he : (S.tensorHomIso (Iso.refl f) e.symm).hom =
    (S.tensorHomIso (Iso.refl f) e).inv := rfl
  simp [LegsComm, legSquare, he]

/-- Different squares stay different when they are moved. -/
theorem legSquare_injective (e : p ≅ p₁) :
    Function.Injective (legSquare (h := h) (h' := h') (f := f) e) := fun P P' hP => by
  have h₁ := congrArg Iso.hom hP
  simp only [legSquare, Iso.trans_hom, cancel_epi] at h₁
  exact Iso.ext ((cancel_mono _).1 h₁)

variable {R : ∀ x y, MonoidalityCell S h x y} {R' : ∀ x y, MonoidalityCell S h' x y}

/-- Pasted squares are pasted after they are moved. -/
theorem SquaresPaste.legSquare {P : BraidSquare h h' f p₁} {Q : BraidSquare h h' f q₁}
    {PQ : BraidSquare h h' f (S.tensorHom p₁ q₁)} (H : SquaresPaste R R' P Q PQ) (e : p ≅ p₁)
    (e' : q ≅ q₁) : SquaresPaste R R' (legSquare e P) (legSquare e' Q)
      (legSquare (S.tensorHomIso e e') PQ) :=
  SquareComm.of_legsComm_iso
    (S.tensorHomIso (S.tensorHomIso (Iso.refl f) e.symm) e'.symm)
    (S.tensorHomIso e.symm (S.tensorHomIso e'.symm (Iso.refl f)))
    ((S.assocNat_legsComm _ _ _).pasteNat
      ((legsComm_legSquare _ PQ).pasteNat (S.assocNat_legsComm _ _ _)))
    (LegsComm.pasteNat (S.tensorNat_legs (legsComm_legSquare e P) (LegsComm.idNat _))
      ((S.assocNat_legsComm _ _ _).pasteNat
        (S.tensorNat_legs (LegsComm.idNat _) (legsComm_legSquare e' Q)))) H

/-- The squares moved along two invertible 2-morphisms. -/
theorem legSquare_trans (e : p ≅ p₁) (e' : p₁ ≅ p₂) (P : BraidSquare h h' f p₂) :
    legSquare e (legSquare e' P) = legSquare (e ≪≫ e') P := by
  have h₁ : (S.tensorHomIso (Iso.refl f) (e ≪≫ e')).hom =
      (S.tensorHomIso (Iso.refl f) e).hom ≫ (S.tensorHomIso (Iso.refl f) e').hom := by
    simp [TensorAssociator.tensorHomIso, ← PrelaxFunctor.map₂_comp]
  have h₂ : (S.tensorHomIso (e ≪≫ e').symm (Iso.refl f)).hom =
      (S.tensorHomIso e'.symm (Iso.refl f)).hom ≫ (S.tensorHomIso e.symm (Iso.refl f)).hom := by
    simp [TensorAssociator.tensorHomIso, ← PrelaxFunctor.map₂_comp]
  ext
  simp only [legSquare, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, h₁, h₂,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]

variable {n : FamilySquares S h} {n' : FamilySquares S h'}

/-- The cube of two cells that commute with the associator, at tensor products of identities. -/
theorem CellsCommute.squareComm_assoc
    {l : CellAt h h' f (S.tensorObj (S.tensorObj x y) z)}
    {r : CellAt h h' f (S.tensorObj x (S.tensorObj y z))}
    (H : CellsCommute n n' (S.assocApp x y z) l r) :
    SquareComm
      (pasteNat (legSquare (S.tensorHomIso (S.tensorIdIso x y) (Iso.refl (𝟙 z)) ≪≫
        S.tensorIdIso _ z) l) (S.tensorNat (S.assocNat (𝟙 x) (𝟙 y) (𝟙 z)) (idNat f)))
      (pasteNat (S.tensorNat (idNat f) (S.assocNat (𝟙 x) (𝟙 y) (𝟙 z)))
        (legSquare (S.tensorHomIso (Iso.refl (𝟙 x)) (S.tensorIdIso y z) ≪≫ S.tensorIdIso x _) r))
      (n (S.assocApp x y z)).inv (n' (S.assocApp x y z)).inv := by
  let i₁ := S.tensorHomIso (S.tensorIdIso x y) (Iso.refl (𝟙 z)) ≪≫ S.tensorIdIso _ z
  let i₂ := S.tensorHomIso (Iso.refl (𝟙 x)) (S.tensorIdIso y z) ≪≫ S.tensorIdIso x _
  have h₁ := SquareComm.transpose _ _ _ _ l r H
  rw [tensorInterchange_symm_eq] at h₁
  have h₂ := LegsComm.inv i₁ i₂ (legsComm_assocNat_id x y z)
  have h₃ : (S.tensorInterchange f (S.assocApp x y z)).symm.symm =
    S.tensorNat (idNat f) (idNat (S.assocApp x y z)).symm := tensorInterchange_eq _ _
  rw [h₃] at h₁
  exact SquareComm.of_legsComm_iso (S.tensorHomIso (Iso.refl f) i₁.symm)
    (S.tensorHomIso i₂.symm (Iso.refl f))
    ((legsComm_legSquare i₁ l).pasteNat (S.tensorNat_legs h₂ (LegsComm.idNat _)))
    (LegsComm.pasteNat (S.tensorNat_legs (LegsComm.idNat _) h₂) (legsComm_legSquare i₂ r)) h₁

end Legs

section Cancel

variable {B : Type*} [Bicategory B] {b c d b' c' d' : B} {u : b ⟶ b'} {v : c ⟶ c'} {w : d ⟶ d'}
  {p : b ⟶ c} {p' : b' ⟶ c'} {q : c ⟶ d} {q' : c' ⟶ d'}

/-- A square on the right is determined by its pasting if the side on its left is an
equivalence. -/
theorem pasteNat_right_cancel (hp : Bicategory.IsEquivalence p) {n : u ≫ p' ≅ p ≫ v}
    {m m' : v ≫ q' ≅ q ≫ w} (h : pasteNat n m = pasteNat n m') : m = m' := by
  have h₁ := congrArg Iso.hom h
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    cancel_epi] at h₁
  exact Iso.ext (SymBicatGeneral.whiskerLeft_injective_of_isEquivalence hp _ _
    ((cancel_mono _).1 h₁))

end Cancel

section Cells

variable {S : TensorAssociator D} {a a' : D} {h : BraidFamily S a} {h' : BraidFamily S a'}
  {n : FamilySquares S h} {n' : FamilySquares S h'} {R : ∀ x y, MonoidalityCell S h x y}
  {R' : ∀ x y, MonoidalityCell S h' x y} {f : a ⟶ a'} {x y z : D}

/-- The square between the sources of the cocycle laws determines the square at three
1-morphisms. -/
theorem sourceSquare_injective {x' y' z' : D} {p : x ⟶ x'} {q : y ⟶ y'} {t : z ⟶ z'} :
    Function.Injective (sourceSquare (h := h) (h' := h') (f := f) (p := p) (q := q) (t := t)) := by
  have hα (b c d : D) : Bicategory.IsEquivalence (S.assocApp b c d) :=
    isEquivalence_app S.associator ((b, c), d)
  intro L L' H
  have h₁ := pasteNat_right_cancel (hα _ _ _) (pasteNat_right_cancel
    (SymBicatGeneral.isEquivalence_tensorHom S (hα _ _ _) (.id _)) H)
  obtain ⟨k, ⟨η⟩, ⟨ε⟩⟩ := (hα (S.tensorObj x' y') z' a').comp (hα x' y' (S.tensorObj z' a'))
  exact pasteNat_left_cancel η.symm _ (congrArg Iso.hom h₁)

/-- The cell at `(x ⊗ y) ⊗ z` pasted from three is the one with which the associator commutes. -/
theorem CellsPaste.eq_of_cocycle (π : Pentagonator S)
    (hR : cocycleA π n R x y z = cocycleB π R x y z)
    (hR' : cocycleA π n' R' x y z = cocycleB π R' x y z) {γ : CellAt h h' f x}
    {δ : CellAt h h' f y} {ε : CellAt h h' f z} {γδ : CellAt h h' f (S.tensorObj x y)}
    {δε : CellAt h h' f (S.tensorObj y z)}
    {l l' : CellAt h h' f (S.tensorObj (S.tensorObj x y) z)}
    {r : CellAt h h' f (S.tensorObj x (S.tensorObj y z))} (h₁ : CellsPaste R R' γ δ γδ)
    (h₂ : CellsPaste R R' δ ε δε) (hl : CellsPaste R R' γδ ε l) (hr : CellsPaste R R' γ δε r)
    (hl' : CellsCommute n n' (S.assocApp x y z) l' r) : l = l' := by
  have e₁ := SquaresPaste.legSquare (PQ := legSquare (S.tensorIdIso _ z) l) hl (S.tensorIdIso x y)
    (Iso.refl (𝟙 z))
  have e₂ := SquaresPaste.legSquare (PQ := legSquare (S.tensorIdIso x _) r) hr (Iso.refl (𝟙 x))
    (S.tensorIdIso y z)
  rw [legSquare_refl, legSquare_trans] at e₁ e₂
  have c₁ := squareComm_cocycleB π h₁ h₂ e₁
  have c₂ := squareComm_cocycleA π hl'.squareComm_assoc e₂
  rw [hR, hR'] at c₂
  have : IsIso (cocycleB π R x y z) := by
    unfold cocycleB bicategoricalComp
    infer_instance
  exact legSquare_injective _ (sourceSquare_injective
    (Iso.ext ((cancel_mono _).1 (c₁.symm.trans c₂))))

end Cells

variable {MD : MonoidalBicategory D} {X X' : HalfBraided MD} {s : X.obj ⟶ X'.obj} {x y z : D}

/-- **The associator commutes with the two pastings of three cells.** -/
theorem cellsCommute_assoc {γ : CellAt X.braiding.app X'.braiding.app s x}
    {δ : CellAt X.braiding.app X'.braiding.app s y} {ε : CellAt X.braiding.app X'.braiding.app s z}
    {γδ : CellAt X.braiding.app X'.braiding.app s (MD.tensorObj x y)}
    {δε : CellAt X.braiding.app X'.braiding.app s (MD.tensorObj y z)}
    {l : CellAt X.braiding.app X'.braiding.app s (MD.tensorObj (MD.tensorObj x y) z)}
    {r : CellAt X.braiding.app X'.braiding.app s (MD.tensorObj x (MD.tensorObj y z))}
    (h₁ : CellsPaste X.braiding.monoidality X'.braiding.monoidality γ δ γδ)
    (h₂ : CellsPaste X.braiding.monoidality X'.braiding.monoidality δ ε δε)
    (hl : CellsPaste X.braiding.monoidality X'.braiding.monoidality γδ ε l)
    (hr : CellsPaste X.braiding.monoidality X'.braiding.monoidality γ δε r) :
    CellsCommute X.braiding.squares X'.braiding.squares (MD.assocApp x y z) l r := by
  obtain ⟨l', hl'⟩ := exists_cellsCommute (appEquivalence MD.associator ((x, y), z)) r
  exact CellsPaste.eq_of_cocycle MD.pentagonator (X.braiding.cocycle x y z)
    (X'.braiding.cocycle x y z) h₁ h₂ hl hr hl' ▸ hl'

end FurtherProofs.EmergentFermions
