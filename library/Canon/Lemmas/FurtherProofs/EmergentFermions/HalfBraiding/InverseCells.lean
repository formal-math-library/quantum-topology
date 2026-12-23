/-
Cells that are inverse to the squares of half-braidings commute with the 1-morphisms of the centre.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentreCellClosure
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.SingleCells

/-!
# Cells inverse to squares

Let `z` be an object with a half-braiding such that tensoring with `z` is surjective on 2-morphisms,
and let `l` be an endomorphism of `z`. A 1-morphism of the centre passes `z` by its cell, and `z`
passes it back. Together these are a 2-endomorphism of the 1-morphism, tensored with `z`, which
passes `l`. So the 1-morphism commutes with cells over `l` that are inverse to the squares of the
half-braidings of its source and target.

## Main result

* `FurtherProofs.EmergentFermions.cellsCommute_of_inverseSquares`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {z : D}
  {Y : TwoHalfBraiding MD z} {l : z ⟶ z} {x y : D} {h : BraidFamily MD.toTensorAssociator x}
  {h' : BraidFamily MD.toTensorAssociator y} {n : FamilySquares MD.toTensorAssociator h}
  {n' : FamilySquares MD.toTensorAssociator h'} {κ : CellAt Y.app Y.app l x}
  {κ' : CellAt Y.app Y.app l y}

/-- **Cells inverse to squares of half-braidings commute with the 1-morphisms of the centre.** -/
theorem cellsCommute_of_inverseSquares {f : x ⟶ y}
    (hz : ∀ θ : MD.tensorHom f (𝟙 z) ⟶ MD.tensorHom f (𝟙 z),
      ∃ η : f ⟶ f, rightMap₂ (S := MD.toTensorAssociator) η z = θ)
    {e : h z ≫ Y.app x ≅ 𝟙 _} {e' : h' z ≫ Y.app y ≅ 𝟙 _}
    (he : SquareComm (pasteNat (n l) κ) (idNat (MD.tensorHom (𝟙 x) l)) e.hom e.hom)
    (he' : SquareComm (pasteNat (n' l) κ') (idNat (MD.tensorHom (𝟙 y) l)) e'.hom e'.hom)
    {γ : CellOver MD.toTensorAssociator h h' f} (hγ : CellNatural n n' γ) :
    CellsCommute Y.squares Y.squares f κ κ' := by
  let B := (MD.tensorInterchange f l).symm
  let P := pasteNat (γ z) (Y.squares f)
  let W := conjSquare P e e'
  obtain ⟨η, hη⟩ := hz ((ρ_ _).inv ≫ W.hom ≫ (λ_ _).hom)
  have hB : SquareComm B B (rightMap₂ η z) (rightMap₂ η z) := by
    show SquareComm (MD.tensorInterchange f l).symm (MD.tensorInterchange f l).symm _ _
    rw [tensorInterchange_symm_eq]
    exact MD.tensorNat_squareComm (SquareComm.of_legsComm (LegsComm.idNat η)) (SquareComm.refl _)
  have hW : SquareComm (pasteNat B (idNat _)) (pasteNat (idNat _) B) W.hom W.hom := by
    have h1 : W.hom = (ρ_ _).hom ≫ rightMap₂ η z ≫ (λ_ _).inv := by
      rw [hη]
      simp
    rw [h1]
    exact (SquareComm.rightUnitor_hom B).comp (hB.comp (SquareComm.leftUnitor_inv B))
  have hP : SquareComm (pasteNat B (pasteNat (n' l) κ')) (pasteNat (pasteNat (n l) κ) B) P.hom
      P.hom :=
    hW.congr_cube (eR := e'.symm) (eR' := e'.symm) (eL := e.symm) (eL' := e.symm)
      (SquareComm.inv e' e' he') (SquareComm.inv e e he)
      (SquareComm.inv _ _ (conjSquare_squareComm _ e e'))
      (SquareComm.inv _ _ (conjSquare_squareComm _ e e'))
  obtain ⟨E, hE⟩ := Y.isEquivalence x
  have i : Y.braid.app x ≫ E.inv ≅ 𝟙 _ := hE ▸ E.unit.symm
  have ε : Y.app x ≫ h z ≅ 𝟙 _ :=
    whiskerLeftIso _ ((ρ_ _).symm ≪≫ whiskerLeftIso _ i.symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso e E.inv ≪≫ λ_ _) ≪≫ i
  have hU : SquareComm (pasteNat (MD.tensorInterchange l f) κ') (pasteNat κ B)
      (Y.squares f).hom (Y.squares f).hom :=
    SquareComm.of_whiskerLeft (n l) ε <|
      SquareComm.of_comp_right (τ := (α_ _ _ _).symm) (τ' := (α_ _ _ _).symm)
        (SquareComm.associator_inv _ _ _) <|
      SquareComm.of_comp_left (SquareComm.associator_hom _ _ _) <|
      SquareComm.of_comp_left (σ := whiskerRightIso _ _) (σ' := whiskerRightIso _ _)
        (SquareComm.whiskerRight (hγ l) κ') <|
      SquareComm.of_comp_left (σ := (α_ _ _ _).symm) (σ' := (α_ _ _ _).symm)
        (SquareComm.associator_inv _ _ _) hP
  exact SquareComm.inv κ.symm κ'.symm (SquareComm.transpose _ _ _ _ _ _ hU)

end FurtherProofs.EmergentFermions

end
