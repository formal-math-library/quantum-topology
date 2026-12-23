/-
Inverse squares over homomorphisms, read along isomorphisms of their sides.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.NaturalSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.ReadSquares

/-!
# Inverse squares

A cell of the centre that is inverse to the cell of an associator reads, at every endofunctor and
object, as an identity square as well.

* `FurtherProofs.EmergentFermions.readsOver_inverse`: inverse squares.
* `FurtherProofs.EmergentFermions.overCell_of_cellCompatible`: compatible 2-morphisms at an
  object.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {D : Type u₂} [Bicategory.{w₂, v₂} D] {F : P ⥤ᵖ D}
  {z w : D} {X Y : P}

/-- The squares that squares lying over one another read as do so too. -/
theorem overCell_reads {e E : z ⟶ F.obj X} {e' E' : w ⟶ F.obj Y} {u u₀ v v₀ : z ⟶ w}
    {p p₀ q q₀ : X ⟶ Y} {n : u ≫ e' ≅ e ≫ F.map p} {eu : u ≅ u₀} {ep : p ≅ p₀} {L : e ≅ E}
    {R : e' ≅ E'} {N : u₀ ≫ E' ≅ E ≫ F.map p₀} {m : v ≫ e' ≅ e ≫ F.map q} {ev : v ≅ v₀}
    {eq : q ≅ q₀} {K : v₀ ≫ E' ≅ E ≫ F.map q₀} (h : ReadsOver F n eu ep L R N)
    (h' : ReadsOver F m ev eq L R K) {t : u ⟶ v} {t₀ : u₀ ⟶ v₀} {s : p ⟶ q} {s₀ : p₀ ⟶ q₀}
    (ht : Reads t eu ev t₀) (hs : Reads s ep eq s₀) (H : F.OverCell n m t s) :
    F.OverCell N K t₀ s₀ := by
  have hF : Reads (F.map₂ s) (F.map₂Iso ep) (F.map₂Iso eq) (F.map₂ s₀) := by
    have := congrArg F.map₂ hs
    simpa [Reads] using this
  exact (reads_eq_iff (ht.whiskerRight.comp h') (h.comp hF.whiskerLeft)).1 H

/-- A square whose composite after an identity square is one is an identity square. -/
theorem readsOver_inverse {k k' E : z ⟶ F.obj X} {u₁ u₂ : z ⟶ z} {p₁ p₂ : X ⟶ X}
    {n : u₁ ≫ k' ≅ k ≫ F.map p₁} {m : u₂ ≫ k ≅ k' ≫ F.map p₂} {ea : u₁ ≅ 𝟙 z} {pa : p₁ ≅ 𝟙 X}
    {L : k ≅ E} {R : k' ≅ E} (h : ReadsOver F n ea pa L R (F.idOver E)) {t : 𝟙 z ≅ u₁ ≫ u₂}
    {s : 𝟙 X ≅ p₁ ≫ p₂} (H : F.OverCell (F.idOver k) (F.compOver n m) t.hom s.hom) :
    ReadsOver F m ((λ_ u₂).symm ≪≫ whiskerRightIso ea.symm u₂ ≪≫ t.symm)
      ((λ_ p₂).symm ≪≫ whiskerRightIso pa.symm p₂ ≪≫ s.symm) R L (F.idOver E) := by
  have hm : ReadsOver F m (Iso.refl _) (Iso.refl _) R L (Bicategory.conjSquare m R L) := by
    have hF : F.map₂Iso (Iso.refl p₂) = Iso.refl _ := Iso.ext (F.map₂_id _)
    unfold ReadsOver
    rw [hF]
    simp [Reads, readComp, Bicategory.conjSquare]
  have h₁ := (overCell_reads (readsOver_idOver L) (h.compOver hm) (t := t.hom) (s := s.hom)
    (t₀ := t.hom ≫ ea.hom ▷ u₂) (s₀ := s.hom ≫ pa.hom ▷ p₂) (by simp [Reads, readComp])
    (by simp [Reads, readComp]) H).comp (Pseudofunctor.OverCell.leftUnitor_hom _)
  have h₂ : F.OverCell (Bicategory.conjSquare m R L) (F.idOver E)
      ((λ_ u₂).symm ≪≫ whiskerRightIso ea.symm u₂ ≪≫ t.symm).hom
      ((λ_ p₂).symm ≪≫ whiskerRightIso pa.symm p₂ ≪≫ s.symm).hom := by
    have := Pseudofunctor.OverCell.inv (t := t ≪≫ whiskerRightIso ea u₂ ≪≫ λ_ u₂)
      (s := s ≪≫ whiskerRightIso pa p₂ ≪≫ λ_ p₂) (by simpa using h₁)
    simpa using this
  have h₃ := readsOver_of_overCell R L h₂
  have e : whiskerLeftIso u₂ L ≪≫ Bicategory.conjSquare m R L ≪≫ whiskerRightIso R.symm _ = m := by
    ext
    simp [Bicategory.conjSquare]
  rwa [e] at h₃

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a b : LinearModuleEnd k A}

/-- 2-morphisms compatible with cells lie over one another at every object. -/
theorem overCell_of_cellCompatible {h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator a}
    {h' : BraidFamily (OppEnd.monoidal k A).toTensorAssociator b} {f g : a ⟶ b}
    {γ : CellOver (OppEnd.monoidal k A).toTensorAssociator h h' f}
    {δ : CellOver (OppEnd.monoidal k A).toTensorAssociator h h' g} {η : f ⟶ g}
    (H : CellCompatible γ δ η) (X : LinearModuleEnd k A) (m : M) :
    X.1.toPseudofunctor.OverCell (cellSquare k A γ X m) (cellSquare k A δ X m)
      (cellApp k A η (X.1.obj m)) (cellApp k A η m) :=
  legsComm_of_reads (Q := M) (readRight k A f X m) (readLeft k A X f m) (readRight k A g X m)
    (readLeft k A X g m) (n := cellIso k A (γ X) m) (m := cellIso k A (δ X) m)
    (congrArg (fun z => cellApp k A z m) (H X)) (legsComm_cellSquare k A γ X m)
    (legsComm_cellSquare k A δ X m) (reads_rightMap₂ k A η X m) (reads_leftMap₂ k A η X m)

end FurtherProofs.EmergentFermions

end
