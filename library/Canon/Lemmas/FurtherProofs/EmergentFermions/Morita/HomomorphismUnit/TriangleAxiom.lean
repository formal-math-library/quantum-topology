/-
(HTA2) from the triangles of the unit cells.
-/
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy.Natural
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.OpenUnitAxiom
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.HomomorphismUnit.MiddleOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.HomomorphismUnit.UnitCells

/-!
# The axiom (HTA2) from its triangles

At identity ends the relation of the middle 2-unitors along homomorphism data is the triangle of
the unit cells, and at all objects it is the axiom (HTA2).

* `CategoryTheory.Bicategory.MonoidalHomomorphismData.middleOver_of_triangle`
* `CategoryTheory.Bicategory.MonoidalHomomorphismData.hta2_of_middleOver`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section Plain

variable {B : Type u} [Bicategory.{w, v} B] {a b c d : B}

/-- A square conjugated by contractions of an identity. -/
theorem core_conj_id {W : a ⟶ a} {l : a ⟶ b} {t : a ⟶ c} {h : c ⟶ b} (i : W ≅ 𝟙 a)
    (N : W ≫ l ≅ l ≫ 𝟙 b) (hN : N.hom = i.hom ▷ l ≫ (λ_ l).hom ≫ (ρ_ l).inv)
    (γ : l ≫ 𝟙 b ≅ t ≫ h) (m : W ≫ t ≅ t) (hm : m.hom = i.hom ▷ t ≫ (λ_ t).hom) :
    conjSquare (pasteNat N.symm γ) m (ρ_ (𝟙 b)) = γ := by
  have hN' : N.inv = (ρ_ l).hom ≫ (λ_ l).inv ≫ i.inv ▷ l := by
    rw [← cancel_epi N.hom, N.hom_inv_id, hN]
    simp
  ext
  simp only [conjSquare, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, hN', hm]
  calc
    _ = 𝟙 _ ⊗≫ (i.inv ▷ (l ≫ 𝟙 b) ≫ W ◁ γ.hom) ⊗≫ i.hom ▷ (t ≫ h) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ γ.hom ⊗≫ (i.inv ≫ i.hom) ▷ (t ≫ h) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A cell into a composite of three 1-cells carries one of two squares to the other. -/
theorem legsComm_edge {l : a ⟶ d} {t : a ⟶ b} {q : b ⟶ c} {k : c ⟶ d} (γ : l ≅ t ≫ q ≫ k) :
    LegsComm (ρ_ l ≪≫ γ ≪≫ (α_ t q k).symm) (ρ_ (t ≫ q ≫ k) ≪≫ (α_ t q k).symm) γ.hom (𝟙 k) := by
  simp [LegsComm]

end Plain

namespace MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']

section Identity

variable {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H : MonoidalHomomorphismData U U'}

/-- The merge of two identities is their contraction. -/
theorem endMerge_id {P Q : M'} {A B : M} (X : P ⟶ H.obj A) (Y : Q ⟶ H.obj B) :
    (endMerge (λ_ X) (λ_ Y)).hom =
      (S'.tensorIdIso P Q).hom ▷ H.tensorEnd X Y ≫ (λ_ (H.tensorEnd X Y)).hom := by
  have h := S'.tensor.map₂_left_unitor (X ×ₘ Y : (P, Q) ⟶ (H.obj A, H.obj B))
  have h' : (tensorator S'.tensor (𝟙 P) X (𝟙 Q) Y).hom ≫ (S'.tensorHomIso (λ_ X) (λ_ Y)).hom =
      (S'.tensorIdIso P Q).hom ▷ S'.tensorHom X Y ≫ (λ_ (S'.tensorHom X Y)).hom := by
    rw [← Iso.eq_inv_comp]
    exact h
  simp only [endMerge, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  rw [h']
  simp

/-- The square of `γ` along an identity. -/
theorem γSquareAt_id (A : M) : γSquareAt (𝟙 (H.obj A)) = H.γSquare A := by
  have hρ : ρ_ (𝟙 (H.obj A)) = λ_ (𝟙 (H.obj A)) := Iso.ext unitors_equal.symm
  refine core_conj_id (S'.tensorIdIso _ _) _ ?_ _ _ ?_
  · simpa [LegsComm, idNat] using
      (Checks.MonoidalBicategory.legsComm_lNat_id (U := U') (H.obj A)).symm
  · rw [hρ]
    exact endMerge_id _ _

/-- The square of `δ` along an identity. -/
theorem δEndSquareAt_id (A : M) : δEndSquareAt (𝟙 (H.obj A)) = H.δEndSquare A := by
  have hρ : ρ_ (𝟙 (H.obj A)) = λ_ (𝟙 (H.obj A)) := Iso.ext unitors_equal.symm
  refine core_conj_id (S'.tensorIdIso _ _) _ ?_ _ _ ?_
  · simpa [LegsComm, idNat] using
      (Checks.MonoidalBicategory.legsComm_rNat_id (U := U') (H.obj A)).symm
  · rw [hρ]
    exact endMerge_id _ _

/-- The identity square over an identity. -/
theorem idOver_id (A : M) : H.toPseudofunctor.idOver (𝟙 (H.obj A)) = H.idSquare A := by
  ext
  simp [Pseudofunctor.idOver, idSquare, unitors_equal]

end Identity

variable {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}

open TensorComparison in
/-- The triangle of the unit cells gives the relation of the middle 2-unitors. -/
theorem middleOver_of_triangle {A B : M}
    (hχ : ∀ A B, Bicategory.IsEquivalence (TensorComparison.χApp H.χ.hom A B))
    (h : MiddleTriangle H.ω hχ MB.twoUnitors MB'.twoUnitors (H.γ B) (H.δ A)) :
    MiddleOver (𝟙 (H.obj A)) (𝟙 (H.obj B)) := by
  have hγ : H.toPseudofunctor.OverCell (H.γSquare B)
      (ρ_ (leftEdge H.χ.hom H.ι.hom B) ≪≫ (α_ _ _ _).symm) (H.γ B).hom
      (𝟙 (MB.tensorUnit.lApp B)) := by
    unfold Pseudofunctor.OverCell
    rw [H.map₂_id]
    exact legsComm_edge (H.γ B)
  have hδ : H.toPseudofunctor.OverCell
      (ρ_ (rightEdge H.χ.hom H.ι.hom A) ≪≫ (α_ _ _ _).symm) (H.δEndSquare A) (H.δ A).hom
      (𝟙 (MB.tensorUnit.rApp A)) := by
    unfold Pseudofunctor.OverCell
    rw [H.map₂_id]
    exact LegsComm.inv (H.δ A).symm (Iso.refl _) (legsComm_edge (H.δ A).symm)
  rw [MiddleOver, γSquareAt_id, δEndSquareAt_id, idOver_id, idOver_id]
  refine LegsComm.of_eq (((overCell_tensor (Pseudofunctor.OverCell.refl (H.idSquare A))
    hγ).whiskerLeft (H.ωSquareAt (𝟙 (H.obj A)) H.ι.hom (𝟙 (H.obj B)))).comp
      ((overCell_middleCell (χ := H.χ.hom) H.ι.hom H.ω hχ MB.twoUnitors A B).comp
        (overCell_tensor hδ (Pseudofunctor.OverCell.refl (H.idSquare B)))))
    (congrArg Iso.hom h) (congrArg H.map₂ ?_)
  have e₁ := MB.tensor.map₂_id (𝟙 A ×ₘ MB.tensorUnit.lApp B :
    (A, MB.tensorObj MB.tensorUnit.unit B) ⟶ (A, B))
  have e₂ := MB.tensor.map₂_id (MB.tensorUnit.rApp A ×ₘ 𝟙 B :
    (MB.tensorObj A MB.tensorUnit.unit, B) ⟶ (A, B))
  erw [e₁, e₂]
  simp

/-- (HTA2) from the relation of the middle 2-unitors. -/
theorem hta2_of_middleOver (h : ∀ A B, MiddleOver (𝟙 (H.obj A)) (𝟙 (H.obj B))) :
    H.HTA2 MB MB' := by
  refine FarTopology.Fusion.hta2_of_triangle H fun A B => ?_
  have h₁ := h A B
  rw [MiddleOver, γSquareAt_id, δEndSquareAt_id, idOver_id, idOver_id] at h₁
  have h₂ := ((Pseudofunctor.OverCell.compOver_legsComm (F := H.toPseudofunctor)
    (H.ωSquareAt (𝟙 (H.obj A)) H.ι.hom (𝟙 (H.obj B)))
    (H.tensorSquare (H.idSquare A) (H.γSquare B))).comp h₁).congr_ends (Iso.refl _)
      (H.unitEnd A B) (SquareComm.sqVPaste (SquareComm.refl _)
        (conjSquare_squareComm _ (Iso.refl _) (H.unitEnd A B)))
      (conjSquare_squareComm _ (Iso.refl _) (H.unitEnd A B))
  rw [Category.id_comp] at h₂
  exact h₂

end MonoidalHomomorphismData

end CategoryTheory.Bicategory
