/-
Half-braided objects have marks.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Equivalence
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.PastedCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Squares
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitConstraint
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitPasses
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.InvolutivePaste
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.MarkOf

/-!
# Existence of marks

Let `s` be an involution of the unit. A half-braiding of `x` passes the unit by the unit
constraints, and so does the half-braiding of the unit at `x`. Therefore the square of the
half-braiding of `x` at `s` has an inverse over the half-braiding of the unit. The square at `s ≫ s`
is pasted from those at `s`, so this inverse is involutive.

## Main result

* `FurtherProofs.EmergentFermions.exists_isInvolutive_isMarkOf`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

open Checks.MonoidalBicategory

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {U : CentreUnit MD}
  {s : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit}

/-- Passing the unit and being passed by it are inverse to each other. -/
theorem nonempty_app_braiding_iso (U : CentreUnit MD) {x : D} (h : TwoHalfBraiding MD x) :
    Nonempty (h.app MD.tensorUnit.unit ≫ U.braiding.app x ≅ 𝟙 _) := by
  obtain ⟨i⟩ := nonempty_app_lApp_iso h
  obtain ⟨j⟩ := U.nonempty_braiding_rApp_iso x
  obtain ⟨_, ⟨η⟩, ⟨ε⟩⟩ := (HigherFusion.isEquivalence_app MD.tensorUnit.rightUnitor x).1
  exact ⟨(whiskerRightIsoEquiv η ε _ _).symm
    (α_ _ _ _ ≪≫ whiskerLeftIso _ j ≪≫ i ≪≫ (λ_ (MD.tensorUnit.rApp x)).symm)⟩

/-- The identity squares of two inverse equivalences are inverse to each other. -/
theorem squareComm_pasteNat_idNat_symm {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (e : f ≫ g ≅ 𝟙 a) :
    SquareComm (pasteNat (idNat f).symm (idNat g).symm) (idNat (𝟙 a)) e.hom e.hom := by
  simp only [SquareComm, pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv]
  bicategory

/-- The square of a half-braiding at an identity is inverse to the identity cell. -/
theorem squareComm_pasteNat_idCell {x : D} (h : TwoHalfBraiding MD x)
    (e : h.app MD.tensorUnit.unit ≫ U.braiding.app x ≅ 𝟙 _) :
    SquareComm (pasteNat (h.squares (𝟙 MD.tensorUnit.unit)) (idCell U.braiding.app x))
      (idNat (MD.tensorHom (𝟙 x) (𝟙 MD.tensorUnit.unit))) e.hom e.hom := by
  let i := (tensorLeftBy MD.toTensorAssociator x).mapId MD.tensorUnit.unit
  have h₁ : LegsComm (idCell U.braiding.app x) (idNat (U.braiding.app x)).symm
      ((tensorRightBy MD.toTensorAssociator x).mapId MD.tensorUnit.unit).hom i.hom := by
    rw [tensorRightBy_mapId, tensorLeftBy_mapId]
    simp [LegsComm, idCell, idNat]
  exact SquareComm.of_legsComm_iso i.symm i.symm
    (LegsComm.inv i i ((legsComm_naturality_id h.braid _).pasteNat h₁))
    (LegsComm.inv i i (LegsComm.idNat i.hom)) (squareComm_pasteNat_idNat_symm e)

/-- **Half-braided objects have marks.** -/
theorem exists_isInvolutive_isMarkOf (μ : s ≫ s ≅ 𝟙 MD.tensorUnit.unit) {x : D}
    (h : TwoHalfBraiding MD x) : ∃ κ : CellAt U.braiding.app U.braiding.app s x,
      IsInvolutive μ κ ∧ IsMarkOf h.squares κ := by
  obtain ⟨e⟩ := nonempty_app_braiding_iso U h
  have hI : Bicategory.IsEquivalence (h.app MD.tensorUnit.unit) := by
    obtain ⟨E, hE⟩ := h.isEquivalence MD.tensorUnit.unit
    exact show Bicategory.IsEquivalence (h.braid.app _) from hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩
  obtain ⟨κ, hκ⟩ := exists_pasteNat_left hI (h.squares s) (whiskerLeftIso _ e ≪≫
    idNat (MD.tensorHom (𝟙 x) s) ≪≫ (whiskerRightIso e _).symm)
  have hm : SquareComm (pasteNat (h.squares s) κ) (idNat (MD.tensorHom (𝟙 x) s)) e.hom e.hom := by
    simp [SquareComm, hκ]
  refine ⟨κ, isInvolutive_iff.2 ?_, e, hm⟩
  have h₁ := legsComm_mapTri h.braid μ
  have h₂ := (legsComm_idNat_tri (mapTri (tensorLeftBy MD.toTensorAssociator x) μ)).congr_ends
    e.symm e.symm (SquareComm.inv e e (hm.sqVPaste hm))
    (SquareComm.inv e e (squareComm_pasteNat_idCell h e))
  rw [← pasteNat_sqVPaste] at h₂
  have h₃ := LegsComm.cancel_left_pasteNat hI.whiskerLeft_injective h₁ h₂
  rw [mapTri_tensorLeftBy, mapTri_tensorRightBy] at h₃
  exact h₃

end FurtherProofs.EmergentFermions
