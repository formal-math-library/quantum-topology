import Canon.Lemmas.Bicategory.ProductBiequivalence
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.Checks.MonoidalBicategory.TwoUnitors
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.ImageModifications
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.SolvedTriangles

/-!
# The middle cells of a unit

Let `I` be a unit object with unitors and natural left cells. The unit equation at `A, I, I, D`
determines the middle cell at `A` and `I ⊗ D` from that at `A` and `I`, and so natural middle cells
at all objects, since `I ⊗ -` is a biequivalence.

## Main results

* `FurtherProofs.EmergentFermions.exists_middleCells`
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M}

/-- Tensoring with a unit is a biequivalence. -/
theorem isBiequivalence_tensorUnit (U : TensorUnit S) :
    ((Bicategory.Prod.sectR U.unit M).toPseudofunctor.comp S.tensor).IsBiequivalence := by
  have h (x : M) : ∃ e : Bicategory.Equivalence (S.tensorObj U.unit x) x, e.hom = U.lApp x := by
    obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := Bicategory.isEquivalence_app U.leftUnitor x
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε, rfl⟩
  exact ⟨fun x => ⟨x, ⟨(h x).choose⟩⟩,
    Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence.isEquivalence_mapFunctor
      (θ := U.leftUnitor.hom) h⟩

variable {U : TensorUnit S} {n : ∀ A B, LeftCell U A B}
  (hn : ∀ {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B'),
    S.tensorHom (S.tensorHom (𝟙 U.unit) f) g ◁ (n A' B').hom ≫
        (S.tensorNat (U.lNat f) (idNat g)).hom =
      (pasteNat (S.assocNat (𝟙 U.unit) f g) (U.lNat (S.tensorHom f g))).hom ≫
        (n A B).hom ▷ S.tensorHom f g)
  {e : ∀ A, MiddleCell U (U.rApp A) U.unit}

/-- Middle cells at `A` and `I` that are natural in `A` satisfy the naturality law of 2-unitors at
`f` and `𝟙 I`. -/
theorem natural_middleCell {A A' : M} (f : A ⟶ A') (he : SquareComm
      (pasteNat (firstNat S f U.unit U.unit) (S.tensorNat (idNat f) (idNat (U.lApp U.unit)).symm))
      (S.tensorNat (U.rNat f) (idNat (𝟙 U.unit))) (e A).hom (e A').hom) :
    TriNatural (S.assocNat f (𝟙 U.unit) (𝟙 U.unit)) (S.tensorNat (idNat f) (U.lNat (𝟙 U.unit)))
      (S.tensorNat (U.rNat f) (idNat (𝟙 U.unit))) (e A) (e A') := by
  have s₁ := legsComm_firstNat S f (Iso.refl (𝟙 U.unit)) (Iso.refl (𝟙 U.unit))
  have s₂ := legsComm_tensorNat S (legsComm_refl (idNat f)) (legsComm_lNat_id U.unit (U := U))
  simp only [tensorHomIso_refl, Iso.refl_trans] at s₁ s₂
  exact SquareComm.of_legsComm_iso (Iso.refl _) (Iso.refl _)
    (LegsComm.inv (Iso.refl _) (Iso.refl _) (s₁.pasteNat s₂)) (legsComm_refl _) he

include hn in
/-- Middle cells that satisfy the unit equation at `A, I, I, D` are natural. -/
theorem natural_of_middlePrism {π : Pentagonator S} {A A' D D' : M} (f : A ⟶ A') (g : D ⟶ D')
    (he : SquareComm
      (pasteNat (firstNat S f U.unit U.unit) (S.tensorNat (idNat f) (idNat (U.lApp U.unit)).symm))
      (S.tensorNat (U.rNat f) (idNat (𝟙 U.unit))) (e A).hom (e A').hom)
    {y : MiddleCell U (U.rApp A) (S.tensorObj U.unit D)}
    {y' : MiddleCell U (U.rApp A') (S.tensorObj U.unit D')}
    (h : MiddlePrism π (e A) y (n U.unit D)) (h' : MiddlePrism π (e A') y' (n U.unit D')) :
    TriNatural (S.assocNat f (𝟙 U.unit) (S.tensorHom (𝟙 U.unit) g))
      (S.tensorNat (idNat f) (U.lNat (S.tensorHom (𝟙 U.unit) g)))
      (S.tensorNat (U.rNat f) (idNat (S.tensorHom (𝟙 U.unit) g))) y y' := by
  have h₁ := ((natural_middleCell f he).tensor S (triNatural_unit g)).post
    (S.assocNat f (𝟙 U.unit) g)
  have h₂ : TriNatural _ _ _ (S.assocNat (𝟙 A) (U.lApp U.unit) (𝟙 D)).symm
      (S.assocNat (𝟙 A') (U.lApp U.unit) (𝟙 D')).symm :=
    S.assocNat_inv_squareComm (idNat f) (U.lNat (𝟙 U.unit)) (idNat g)
  have h₃ := (triNatural_unit f).tensor S (hn (𝟙 U.unit) g)
  exact TriNatural.of_respects_triComp (Bicategory.isEquivalence_app S.associator ((_, _), _))
    (π.app_squareComm f (𝟙 U.unit) (𝟙 U.unit) g) (h₁.comp (h₂.comp h₃))
    (triNatural_firstNat S (U.rNat f) (𝟙 U.unit) g) h h'

include hn in
/-- **Middle cells exist**, natural in both objects, with the unit equation at `A, I, I, D` for
given ones at the unit. -/
theorem exists_middleCells (π : Pentagonator S)
    (he : ∀ {A A' : M} (f : A ⟶ A'), SquareComm
      (pasteNat (firstNat S f U.unit U.unit) (S.tensorNat (idNat f) (idNat (U.lApp U.unit)).symm))
      (S.tensorNat (U.rNat f) (idNat (𝟙 U.unit))) (e A).hom (e A').hom) :
    ∃ m : ∀ A B, MiddleCell U (U.rApp A) B,
      (∀ {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B'),
        S.tensorHom (S.tensorHom f (𝟙 U.unit)) g ◁ (m A' B').hom ≫
            (S.tensorNat (U.rNat f) (idNat g)).hom =
          (pasteNat (S.assocNat f (𝟙 U.unit) g) (S.tensorNat (idNat f) (U.lNat g))).hom ≫
            (m A B).hom ▷ S.tensorHom f g) ∧
      ∀ A D, MiddlePrism π (e A) (m A (S.tensorObj U.unit D)) (n U.unit D) := by
  have hy (A D : M) : ∃ y : MiddleCell U (U.rApp A) (S.tensorObj U.unit D),
      MiddlePrism π (e A) y (n U.unit D) :=
    exists_respects_triComp (Bicategory.isEquivalence_app S.associator ((_, _), _)) _ _ _
  choose y hy using hy
  obtain ⟨m, hm, hq⟩ := Pseudofunctor.StrongTrans.exists_isoFamily_of_biequivalence
    (θ := assocUnitMiddle U ≫ tensorLeft U) (θ' := rightTensor U)
    ((Pseudofunctor.isBiequivalence_id M).prod (isBiequivalence_tensorUnit U))
    (fun c => y c.1 c.2)
    fun f => natural_of_middlePrism hn f.1 f.2 (he f.1) (hy _ _) (hy _ _)
  exact ⟨fun A B => m (A, B), fun f g => hm (f ×ₘ g), fun A D =>
    (congrArg (fun y => MiddlePrism π (e A) y (n U.unit D)) (hq (A, D))).mpr (hy A D)⟩

end FurtherProofs.EmergentFermions
