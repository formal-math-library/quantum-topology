/-
Trivialisations at the two marks of the unit extend a half-braiding past marked objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.ExistsMark
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.OddExtension
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.OddFamilies
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.UnitMarks

/-!
# Half-braidings that extend by trivialisations at the unit

Let every mark of a restriction have an opposite one, and let `X` be a half-braided object among the
marked objects. If the double half-braidings of `X` with the unit, with both its marks, have central
trivialisations that multiply, then the half-braiding of `X` extends to all 1-morphisms between
marked objects, so that the identity between the two marks of the unit takes one trivialisation to
the other.

## Main definition and result

* `FurtherProofs.EmergentFermions.MarkedBraiding.Extension.Joins`
* `FurtherProofs.EmergentFermions.MarkedBraiding.exists_joins`
-/

universe x w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.MarkedBraiding

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {R : Restriction.{x} MC}

/-- The square of a half-braiding at an identity is inverse to the identity cell. -/
theorem squareComm_square_id {a y : M} (B : MarkedBraiding R a) (s : R.Mark y)
    {h : BraidFamily MC.toTensorAssociator y} (e : B.app s ≫ h a ≅ 𝟙 _) :
    SquareComm (pasteNat (B.square (R.id_mem s)) (idCell h a)) (idNat (MC.tensorHom (𝟙 a) (𝟙 y)))
      e.hom e.hom := by
  let i := (tensorLeftBy MC.toTensorAssociator a).mapId y
  have h₀ : LegsComm (B.square (R.id_mem s)) (idNat (B.app s)).symm i.hom
      ((tensorRightBy MC.toTensorAssociator a).mapId y).hom := (B.square_id s).symm
  have h₁ : LegsComm (idCell h a) (idNat (h a)).symm
      ((tensorRightBy MC.toTensorAssociator a).mapId y).hom i.hom := by
    rw [tensorRightBy_mapId, tensorLeftBy_mapId]
    simp [LegsComm, idCell, idNat]
  exact SquareComm.of_legsComm_iso i.symm i.symm (LegsComm.inv i i (h₀.pasteNat h₁))
    (LegsComm.inv i i (LegsComm.idNat i.hom)) (squareComm_pasteNat_idNat_symm e)

variable {U : CentreUnit MC} {u : R.Mark MC.tensorUnit.unit} {X : HalfBraided R.monoidal}
  {h₀ : R.Admits R.unitObj U.braiding} {h₁ : R.Admits ⟨MC.tensorUnit.unit, u⟩ U.braiding}

/-- An extension of a half-braiding **joins** trivialisations of its double half-braidings with the
unit, with two marks, if the identity between the marks takes one to the other. -/
def Extension.Joins (q : (ofHalfBraiding X.braiding).Extension)
    (t₀ : X.braiding.app (Restriction.unitWith h₀).obj ≫
      (Restriction.unitWith h₀).braiding.app X.obj ≅ 𝟙 _)
    (t₁ : X.braiding.app (Restriction.unitWith h₁).obj ≫
      (Restriction.unitWith h₁).braiding.app X.obj ≅ 𝟙 _) : Prop :=
  SquareComm (pasteNat (q.square R.unitMark u (𝟙 _)) (idCell U.braiding.app X.obj.obj)) (idNat _)
    (Restriction.Cell.val t₀.hom) (Restriction.Cell.val t₁.hom)

variable [∀ a b : M, Preadditive (a ⟶ b)] {P : R.Parity} {k : Type*} [Field k]
  [∀ a b : M, Linear k (a ⟶ b)]
  {t₀ : X.braiding.app (Restriction.unitWith h₀).obj ≫
    (Restriction.unitWith h₀).braiding.app X.obj ≅ 𝟙 _}
  {t₁ : X.braiding.app (Restriction.unitWith h₁).obj ≫
    (Restriction.unitWith h₁).braiding.app X.obj ≅ 𝟙 _}

/-- **Trivialisations at the two marks of the unit extend a half-braiding to all 1-morphisms.** -/
theorem exists_joins (hC : MC.IsLinear k) (hu : P.Opposite R.unitMark u)
    (ht₀ : IsCentralTrivialisation t₀) (ht₁ : IsCentralTrivialisation t₁)
    (hs₀ : Multiply (Y := Restriction.unitWith h₀) (Y' := Restriction.unitWith h₁)
      (W := Restriction.unitWith h₁) (e := ⟨MC.tensorUnit.lApp _, R.left_mem u⟩)
      (Restriction.iso (U.left U.braiding X.obj.obj)) t₀ t₁ t₁)
    (hs₁ : Multiply (Y := Restriction.unitWith h₁) (Y' := Restriction.unitWith h₁)
      (W := Restriction.unitWith h₀)
      (e := ⟨MC.tensorUnit.lApp _, P.mem (P.tensor_left hu u) (P.symm hu) (R.left_mem u)⟩)
      (Restriction.iso (U.left U.braiding X.obj.obj)) t₁ t₁ t₀) :
    ∃ q : (ofHalfBraiding X.braiding).Extension, q.Joins t₀ t₁ := by
  let B := ofHalfBraiding X.braiding
  let a := X.obj.obj
  let q := U.braiding.app a
  let θ₀ : B.app R.unitMark ≫ q ≅ 𝟙 _ := Restriction.isoBelow t₀
  let θ₁ : B.app u ≫ q ≅ 𝟙 _ := Restriction.isoBelow t₁
  obtain ⟨ν, hν⟩ : ∃ ν : B.app R.unitMark ≅ B.app u, ν.hom ▷ q ≫ θ₁.hom = θ₀.hom := by
    obtain ⟨E, hE⟩ := U.braiding.isEquivalence a
    obtain ⟨q', ⟨η⟩, ⟨ε⟩⟩ : Bicategory.IsEquivalence q :=
      show Bicategory.IsEquivalence (U.braiding.braid.app a) from
        hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩
    obtain ⟨ν, h⟩ := (whiskerRightIsoEquiv η ε _ _).surjective (θ₀ ≪≫ θ₁.symm)
    exact ⟨ν, (Iso.eq_comp_inv θ₁).1 (congrArg Iso.hom h)⟩
  have hs := isCarriedLeft_inv_of_multiply h₀ h₁ hu hs₀ hs₁ hν
  obtain ⟨ν', hν'⟩ :=
    exists_oddFamily hu ν (exists_isCarried_of_isCentral h₀ h₁ hu ht₀ ht₁ hν) hs
  obtain rfl : ν'.iso hu = ν := by
    obtain ⟨l, k₁, k₂⟩ := hν' (P.symm hu)
    obtain ⟨l', k₁', k₂'⟩ := hs
    obtain rfl := (B.existsUnique_isPasted _ _).unique k₁ k₁'
    have h := squareComm_unique (Bicategory.isEquivalence_app MC.tensorUnit.leftUnitor _) k₂ k₂'
    rw [← ν'.iso_symm hu] at h
    exact Iso.symm_eq_iff.1 (Iso.ext h)
  obtain ⟨sq, hq⟩ := ν'.exists_squares hC
  obtain ⟨q', rfl⟩ := hq.exists_extension hC
  have h := B.squareComm_square_id R.unitMark θ₀
  rw [← q'.square_eq] at h
  have h' := (SquareComm.inv (whiskerRightIso (Iso.refl _) q) (whiskerRightIso (ν'.iso hu) q)
    ((hq.squareComm_target (s := R.unitMark) hu (𝟙 _)).whiskerRight
      (idCell U.braiding.app a))).comp h
  have e : (ν'.iso hu).inv ▷ q ≫ θ₀.hom = θ₁.hom := by rw [← hν, inv_hom_whiskerRight_assoc]
  rw [whiskerRightIso_inv, whiskerRightIso_inv, e, Iso.refl_inv, id_whiskerRight,
    Category.id_comp] at h'
  exact ⟨q', h'⟩

end FurtherProofs.EmergentFermions.MarkedBraiding
