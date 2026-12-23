/-
Cells pasted from those at the factors of a tensor product.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Module.EvaluationUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.TensorCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.SingleCells

/-!
# Cells pasted from those at the factors

Cells over a 1-morphism between two half-braidings at two objects paste to one at the tensor
product. If the cells commute with equivalences `g` and `g'`, so does the pasted one with `g ⊗ g'`.
Therefore cells are pasted if they are so after passing along equivalences.

## Main results

* `FurtherProofs.EmergentFermions.exists_cellsPaste`: the pasted cell exists.
* `FurtherProofs.EmergentFermions.CellsPaste.of_commutes`: pasting passes along equivalences.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {S : TensorAssociator D} {a a' : D}

section Cubes

variable {h : BraidFamily S a} {h' : BraidFamily S a'} {n : FamilySquares S h}
  {n' : FamilySquares S h'} {f : a ⟶ a'} {x x' y y' : D} {g : x ⟶ x'} {g' : y ⟶ y'}

/-- Identity squares at the two ends of a 1-morphism commute with it. -/
theorem squareComm_idNat_pasteNat (g : x ⟶ x') :
    SquareComm (pasteNat (idNat g) (idNat g)) (pasteNat (idNat g) (idNat g)) (idNat (𝟙 x)).hom
      (idNat (𝟙 x')).hom := by
  simp only [SquareComm, pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- The pastings of cells at the factors commute with a tensor product if the cells do. -/
theorem squareComm_pasted {γ : CellAt h h' f x} {γ' : CellAt h h' f x'} {δ : CellAt h h' f y}
    {δ' : CellAt h h' f y'} (hγ : CellsCommute n n' g γ γ') (hδ : CellsCommute n n' g' δ δ') :
    SquareComm
      (pasteNat (S.tensorNat (S.tensorInterchange f g).symm (idNat g'))
        (pasteNat (S.tensorNat (n' g) (idNat g'))
          (pasteNat (S.assocNat g (𝟙 a') g') (S.tensorNat (idNat g) (n' g')))))
      (pasteNat (pasteNat (S.tensorNat (n g) (idNat g'))
          (pasteNat (S.assocNat g (𝟙 a) g') (S.tensorNat (idNat g) (n g'))))
        (S.tensorNat (idNat g) (S.tensorInterchange g' f)))
      (pasteNat (S.tensorNat γ (idNat (𝟙 y)))
        (pasteNat (S.assocNat (𝟙 x) f (𝟙 y)) (S.tensorNat (idNat (𝟙 x)) δ))).hom
      (pasteNat (S.tensorNat γ' (idNat (𝟙 y')))
        (pasteNat (S.assocNat (𝟙 x') f (𝟙 y')) (S.tensorNat (idNat (𝟙 x')) δ'))).hom := by
  have h₁ : SquareComm (pasteNat (S.tensorInterchange f g).symm (n' g))
      (pasteNat (n g) (S.tensorInterchange g f)) γ.hom γ'.hom := hγ
  have h₂ : SquareComm (pasteNat (S.tensorInterchange f g').symm (n' g'))
      (pasteNat (n g') (S.tensorInterchange g' f)) δ.hom δ'.hom := hδ
  have h₃ := S.assocNat_squareComm (idNat g) (idNat f).symm (idNat g')
  rw [← tensorInterchange_eq, ← tensorInterchange_symm_eq] at h₃
  exact (tensorNat_cube h₁ (squareComm_idNat_pasteNat g')).pasteNat_cube
    (h₃.pasteNat_cube (tensorNat_cube (squareComm_idNat_pasteNat g) h₂))

/-- The associators around a cell at a tensor product commute with a tensor product if the cell
does. -/
theorem squareComm_atTensor {ε : CellAt h h' f (S.tensorObj x y)}
    {ε' : CellAt h h' f (S.tensorObj x' y')}
    (hε : CellsCommute n n' (S.tensorHom g g') ε ε') :
    SquareComm
      (pasteNat (S.tensorNat (S.tensorInterchange f g).symm (idNat g'))
        (pasteNat (S.assocNat (𝟙 a') g g')
          (pasteNat (n' (S.tensorHom g g')) (S.assocNat g g' (𝟙 a')))))
      (pasteNat (pasteNat (S.assocNat (𝟙 a) g g')
          (pasteNat (n (S.tensorHom g g')) (S.assocNat g g' (𝟙 a))))
        (S.tensorNat (idNat g) (S.tensorInterchange g' f)))
      (pasteNat (S.assocNat f (𝟙 x) (𝟙 y))
        (pasteNat (whiskerRightIso (S.tensorHomIso (Iso.refl f) (S.tensorIdIso x y)) _ ≪≫ ε ≪≫
          whiskerLeftIso _ (S.tensorHomIso (S.tensorIdIso x y).symm (Iso.refl f)))
          (S.assocNat (𝟙 x) (𝟙 y) f))).hom
      (pasteNat (S.assocNat f (𝟙 x') (𝟙 y'))
        (pasteNat (whiskerRightIso (S.tensorHomIso (Iso.refl f) (S.tensorIdIso x' y')) _ ≪≫ ε' ≪≫
          whiskerLeftIso _ (S.tensorHomIso (S.tensorIdIso x' y').symm (Iso.refl f)))
          (S.assocNat (𝟙 x') (𝟙 y') f))).hom := by
  have h₀ : SquareComm (pasteNat (S.tensorInterchange f (S.tensorHom g g')).symm
      (n' (S.tensorHom g g'))) (pasteNat (n (S.tensorHom g g'))
        (S.tensorInterchange (S.tensorHom g g') f)) ε.hom ε'.hom := hε
  have h₁ := S.assocNat_squareComm (idNat f).symm (idNat g) (idNat g')
  have h₂ := S.assocNat_squareComm (idNat g) (idNat g') (idNat f).symm
  rw [← tensorInterchange_symm_eq] at h₁
  rw [← tensorInterchange_eq] at h₂
  refine h₁.pasteNat_cube (SquareComm.pasteNat_cube ?_ h₂)
  rw [tensorInterchange_symm_eq, tensorInterchange_eq] at h₀
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  exact (SquareComm.whiskerRight (S.tensorHomIso_squareComm (SquareComm.refl _)
    S.tensorIdIso_squareComm) _).comp (h₀.comp (SquareComm.whiskerLeft _
      (S.tensorHomIso_squareComm S.tensorIdIso_inv_squareComm (SquareComm.refl _))))

end Cubes

section Paste

variable {B : Type*} [Bicategory B] {p q r s t p' q' r' s' : B}

/-- A square is pasted from a given one on the left and another one. -/
theorem exists_pasteNat_left {x : p ⟶ q} (hx : Bicategory.IsEquivalence x) {x' : p' ⟶ q'}
    {y : q ⟶ r} {y' : q' ⟶ r'} {u : p ⟶ p'} {v : q ⟶ q'} {w : r ⟶ r'} (σ : u ≫ x' ≅ x ≫ v)
    (N : u ≫ x' ≫ y' ≅ (x ≫ y) ≫ w) : ∃ τ : v ≫ y' ≅ y ≫ w, pasteNat σ τ = N := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hx
  let M := whiskerRightIso σ.symm y' ≪≫ α_ u x' y' ≪≫ N ≪≫ α_ x y w
  refine ⟨(whiskerLeftIsoEquiv η ε _ _).symm ((α_ x v y').symm ≪≫ M), Iso.ext ?_⟩
  have h : x ◁ ((whiskerLeftIsoEquiv η ε _ _).symm ((α_ x v y').symm ≪≫ M)).hom =
      ((α_ x v y').symm ≪≫ M).hom :=
    congrArg Iso.hom ((whiskerLeftIsoEquiv η ε _ _).apply_symm_apply _)
  simp only [pasteNat, Iso.trans_hom, whiskerLeftIso_hom, h]
  simp [M]

/-- A square is pasted from another one and a given one on the right. -/
theorem exists_pasteNat_right {x : p ⟶ q} {x' : p' ⟶ q'} {y : q ⟶ r} {y' : q' ⟶ r'}
    (hy : Bicategory.IsEquivalence y') {u : p ⟶ p'} {v : q ⟶ q'} {w : r ⟶ r'} (τ : v ≫ y' ≅ y ≫ w)
    (N : u ≫ x' ≫ y' ≅ (x ≫ y) ≫ w) : ∃ σ : u ≫ x' ≅ x ≫ v, pasteNat σ τ = N := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hy
  let M := α_ u x' y' ≪≫ N ≪≫ α_ x y w ≪≫ whiskerLeftIso x τ.symm ≪≫ (α_ x v y').symm
  refine ⟨(whiskerRightIsoEquiv η ε _ _).symm M, Iso.ext ?_⟩
  have h : ((whiskerRightIsoEquiv η ε _ _).symm M).hom ▷ y' = M.hom :=
    congrArg Iso.hom ((whiskerRightIsoEquiv η ε _ _).apply_symm_apply _)
  simp only [pasteNat, Iso.trans_hom, whiskerRightIso_hom, h]
  simp [M]

/-- Two opposite sides of a square are changed and changed back. -/
theorem square_conj_symm {x : p ⟶ q} {x' : p' ⟶ q'} {u u' : p ⟶ p'} {v v' : q ⟶ q'} (s : u ≅ u')
    (t : v ≅ v') (σ : u ≫ x' ≅ x ≫ v') :
    whiskerRightIso s x' ≪≫ (whiskerRightIso s.symm x' ≪≫ σ ≪≫ whiskerLeftIso x t.symm) ≪≫
      whiskerLeftIso x t = σ := by
  ext
  simp

end Paste

section Cells

variable {h : BraidFamily S a} {h' : BraidFamily S a'} {R : ∀ x y, MonoidalityCell S h x y}
  {R' : ∀ x y, MonoidalityCell S h' x y} {f : a ⟶ a'} {x x' y y' : D}

variable (R R') in
/-- There is a cell pasted from two given ones. -/
theorem exists_cellsPaste (γ : CellAt h h' f x) (δ : CellAt h h' f y) :
    ∃ ε, CellsPaste R R' γ δ ε := by
  let N := whiskerLeftIso (S.tensorHom (S.tensorHom f (𝟙 x)) (𝟙 y)) (R' x y) ≪≫
    pasteNat (S.tensorNat γ (idNat (𝟙 y)))
      (pasteNat (S.assocNat (𝟙 x) f (𝟙 y)) (S.tensorNat (idNat (𝟙 x)) δ)) ≪≫
    whiskerRightIso (R x y).symm _
  have hα (b c d : D) : Bicategory.IsEquivalence (S.assocApp b c d) :=
    isEquivalence_app S.associator ((b, c), d)
  obtain ⟨τ, hτ⟩ := exists_pasteNat_left (hα a x y) (S.assocNat f (𝟙 x) (𝟙 y)) N
  obtain ⟨σ, hσ⟩ := exists_pasteNat_right (hα x y a') (S.assocNat (𝟙 x) (𝟙 y) f) τ
  refine ⟨whiskerRightIso (S.tensorHomIso (Iso.refl f) (S.tensorIdIso x y)).symm _ ≪≫ σ ≪≫
    whiskerLeftIso _ (S.tensorHomIso (S.tensorIdIso x y).symm (Iso.refl f)).symm, ?_⟩
  unfold CellsPaste
  rw [square_conj_symm, hσ, hτ]
  simp [N]

/-- Cells are pasted if they are so after passing along equivalences. -/
theorem CellsPaste.of_commutes {n : FamilySquares S h} {n' : FamilySquares S h'} {g : x ⟶ x'}
    {g' : y ⟶ y'} (hg : Bicategory.IsEquivalence g) (hg' : Bicategory.IsEquivalence g')
    (hR : SquareComm
      (pasteNat (S.assocNat (𝟙 a) g g')
        (pasteNat (n (S.tensorHom g g')) (S.assocNat g g' (𝟙 a))))
      (pasteNat (S.tensorNat (n g) (idNat g'))
        (pasteNat (S.assocNat g (𝟙 a) g') (S.tensorNat (idNat g) (n g'))))
      (R x y).hom (R x' y').hom)
    (hR' : SquareComm
      (pasteNat (S.assocNat (𝟙 a') g g')
        (pasteNat (n' (S.tensorHom g g')) (S.assocNat g g' (𝟙 a'))))
      (pasteNat (S.tensorNat (n' g) (idNat g'))
        (pasteNat (S.assocNat g (𝟙 a') g') (S.tensorNat (idNat g) (n' g'))))
      (R' x y).hom (R' x' y').hom)
    {γ : CellAt h h' f x} {γ' : CellAt h h' f x'} {δ : CellAt h h' f y} {δ' : CellAt h h' f y'}
    {ε : CellAt h h' f (S.tensorObj x y)} {ε' : CellAt h h' f (S.tensorObj x' y')}
    (hγ : CellsCommute n n' g γ γ') (hδ : CellsCommute n n' g' δ δ')
    (hε : CellsCommute n n' (S.tensorHom g g') ε ε') (H : CellsPaste R R' γ' δ' ε') :
    CellsPaste R R' γ δ ε := by
  have h₁ := (SquareComm.whiskerLeft (S.tensorNat (S.tensorInterchange f g).symm (idNat g'))
    hR').comp (squareComm_pasted hγ hδ)
  have h₂ := (squareComm_atTensor hε).comp (SquareComm.whiskerRight hR
    (S.tensorNat (idNat g) (S.tensorInterchange g' f)))
  have hv : Bicategory.IsEquivalence (S.tensorHom g (S.tensorHom g' (𝟙 a'))) :=
    SymBicatGeneral.isEquivalence_tensorHom _ hg
      (SymBicatGeneral.isEquivalence_tensorHom _ hg' (.id a'))
  exact hv.whiskerRight_injective ((cancel_epi _).1
    (h₁.symm.trans ((congrArg (fun t => _ ◁ t ≫ _) H).trans h₂)))

end Cells

end FurtherProofs.EmergentFermions
