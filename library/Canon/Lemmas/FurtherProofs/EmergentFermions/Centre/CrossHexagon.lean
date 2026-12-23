/-
The braiding of the centre with a tensor product.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CrossPasting
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.TensorCell

/-!
# The second hexagonator of the centre

The second hexagonator of the Drinfeld centre is the composite half-braiding of a tensor product,
freed of its outer associators. It is natural in all three objects.

## Main results

* `FurtherProofs.EmergentFermions.crossSquare_tensor`: the braiding with a tensor product.
* `FurtherProofs.EmergentFermions.hexagonCell_crossSquare`: the second hexagonator is natural.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open HigherFusion FarTopology.Fusion

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {a a' b b' : M}
  {h : BraidFamily S a} {h' : BraidFamily S a'} {k : BraidFamily S b} {k' : BraidFamily S b'}

/-- The tensorator is natural in 2-cells of its first pair of arguments. -/
theorem whiskerRight_tensorator {a b c d e f : M} {x x' : a ⟶ b} (y : b ⟶ c) {z z' : d ⟶ e}
    (y' : e ⟶ f) (s : x ⟶ x') (t : z ⟶ z') :
    S.tensor.map₂ (s ×ₘ t) ▷ S.tensorHom y y' ≫ (tensorator S.tensor x' y z' y').hom =
      (tensorator S.tensor x y z y').hom ≫ S.tensor.map₂ (s ▷ y ×ₘ t ▷ y') := by
  have h := S.tensor.map₂_whisker_right (a := (a, d)) (b := (b, e)) (c := (c, f))
    (f := x ×ₘ z) (g := x' ×ₘ z') (s ×ₘ t) (y ×ₘ y')
  change _ = (tensorator S.tensor x y z y').hom ≫
    S.tensor.map₂ ((s ×ₘ t : x ×ₘ z ⟶ x' ×ₘ z') ▷ (y ×ₘ y'))
  rw [h]
  simp [tensorator]

/-- An identity square pasted before the one of a 1-morphism is the latter, up to unitors. -/
theorem legsComm_id_idNat_sqVPaste {x y : M} (g : x ⟶ y) :
    LegsComm (sqVPaste (idNat (𝟙 x)) (idNat g)) (idNat g) (λ_ g).hom (λ_ g).hom := by
  unfold LegsComm
  simp only [Bicategory.sqVPaste, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- The squares of composite half-braidings at tensor products of cells are composed of the squares
of the factors. -/
theorem crossSquare_tensorCell (n : FamilySquares S h) (m : FamilySquares S k) {f : a ⟶ a'}
    {g : b ⟶ b'} (γ : CellOver S h h' f) (δ : CellOver S k k' g) {x x' : M} (r : x ⟶ x') :
    crossSquare (tensorFamilySquares n m) (tensorCell γ δ) r =
      tensorSquare (crossSquare n γ r) (crossSquare m δ r) := by
  have hB := LegsComm.comp (S.tensorNat_sqVPaste (idNat (𝟙 a)) (idNat f) (m r) (δ x'))
    (S.tensorNat_legs (legsComm_id_idNat_sqVPaste f) (legsComm_crossSquare m δ r))
  have hD := LegsComm.comp (S.tensorNat_sqVPaste (n r) (γ x') (idNat (𝟙 b)) (idNat g))
    (S.tensorNat_legs (legsComm_crossSquare n γ r) (legsComm_id_idNat_sqVPaste g))
  have h₁ := (legsComm_assocNat_comp (S := S) (λ_ f).hom (λ_ g).hom (ρ_ r).hom).pasteNat <|
    LegsComm.pasteNat hB <|
    (legsComm_assocInvNat_comp (S := S) (λ_ f).hom (ρ_ r).hom (λ_ g).hom).pasteNat <|
    LegsComm.pasteNat hD <|
    legsComm_assocNat_comp (S := S) (ρ_ r).hom (λ_ f).hom (λ_ g).hom
  simp only [pasteNat_sqVPaste] at h₁
  have h₂ := LegsComm.comp ((legsComm_tensorFamilySquares n m r).sqVPaste
    (LegsComm.refl (tensorCell γ δ x')))
      (legsComm_crossSquare (tensorFamilySquares n m) (tensorCell γ δ) r)
  let s : S.tensorHom (S.tensorHom (𝟙 a) (𝟙 b)) r ≫ S.tensorHom (S.tensorHom f g) (𝟙 x') ≅
      S.tensorHom (S.tensorHom f g) r :=
    tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (tensorator S.tensor _ _ _ _ ≪≫
      S.tensorHomIso (λ_ _) (λ_ _)) (ρ_ _)
  let t : S.tensorHom r (S.tensorHom (𝟙 a) (𝟙 b)) ≫ S.tensorHom (𝟙 x') (S.tensorHom f g) ≅
      S.tensorHom r (S.tensorHom f g) :=
    tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (ρ_ _) (tensorator S.tensor _ _ _ _ ≪≫
      S.tensorHomIso (λ_ _) (λ_ _))
  refine LegsComm.unique s t (LegsComm.of_eq h₂ ?_ ?_) h₁
  · rw [whiskerLeft_id, Category.comp_id]
    refine (Category.assoc _ _ _).symm.trans
      ((eq_whisker (whiskerRight_tensorator _ _ _ _) _).trans ?_)
    rw [Category.assoc, ← PrelaxFunctor.map₂_comp]
    refine congrArg (_ ≫ S.tensor.map₂ ·) (Prod.ext ?_ ?_)
    · exact (SymBicatGeneral.tensorator_leftUnitor S f g (λ_ f) (λ_ g) rfl rfl).symm
    · simp
  · rw [whiskerLeft_id, Category.comp_id]
    refine (Category.assoc _ _ _).symm.trans
      ((eq_whisker (whiskerRight_tensorator _ _ _ _) _).trans ?_)
    rw [Category.assoc, ← PrelaxFunctor.map₂_comp]
    refine congrArg (_ ≫ S.tensor.map₂ ·) (Prod.ext ?_ ?_)
    · simp
    · exact (SymBicatGeneral.tensorator_leftUnitor S f g (λ_ f) (λ_ g) rfl rfl).symm

/-- The half-braiding of a tensor product, freed of its outer associators, is natural in all
objects. -/
theorem hexagonCell_squareComm {p : a ⟶ a'} {q : b ⟶ b'} {x x' : M} {g : x ⟶ x'}
    (σ : S.tensorHom p g ≫ h' x' ≅ h x ≫ S.tensorHom g p)
    (τ : S.tensorHom q g ≫ k' x' ≅ k x ≫ S.tensorHom g q) :
    SquareComm
      (pasteNat (S.assocInvNat p q g) (pasteNat (tensorSquare σ τ) (S.assocInvNat g p q)))
      (pasteNat (S.tensorNat (idNat p) τ)
        (pasteNat (S.assocInvNat p g q) (S.tensorNat σ (idNat q))))
      (hexagonCell h k x).hom (hexagonCell h' k' x').hom := by
  simp only [hexagonCell, tensorFamily, bicategoricalIsoComp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat' first
    | with_reducible exact SquareComm.refl _
    | with_reducible apply SquareComm.comp
    | with_reducible apply SquareComm.whiskerLeft
    | with_reducible apply SquareComm.whiskerRight
    | with_reducible exact SquareComm.associator_hom _ _ _
    | with_reducible exact SquareComm.associator_inv _ _ _
    | with_reducible exact SquareComm.leftUnitor_hom _
    | with_reducible exact SquareComm.leftUnitor_inv _
    | with_reducible exact SquareComm.rightUnitor_hom _
    | with_reducible exact (SquareComm.rightUnitor_hom _).inv (ρ_ _) (ρ_ _)
    | with_reducible exact S.assocUnitIso_inv_squareComm _ _ _
    | with_reducible exact S.assocCounitIso_squareComm _ _ _

variable {C : MonoidalBicategory M} {h : TwoHalfBraiding C a} {h' : TwoHalfBraiding C a'}
  {l : TwoHalfBraiding C b} {l' : TwoHalfBraiding C b'}

/-- The square of a braiding with a tensor product is that of the composite half-braiding. -/
theorem crossSquare_tensor (f : TwoHalfBraiding.Hom h h') (g : TwoHalfBraiding.Hom l l') {x x' : M}
    (r : x ⟶ x') :
    crossSquare (tensorFamilySquares h.squares l.squares) (tensorCell f.cell g.cell) r =
      tensorSquare (crossSquare h.squares f.cell r) (crossSquare l.squares g.cell r) :=
  crossSquare_tensorCell h.squares l.squares f.cell g.cell r

/-- **The second hexagonator** of the centre is natural. -/
theorem hexagonCell_crossSquare (f : TwoHalfBraiding.Hom h h') (g : TwoHalfBraiding.Hom l l')
    {x x' : M} (r : x ⟶ x') :
    SquareComm
      (pasteNat (C.assocInvNat f.hom g.hom r)
        (pasteNat
          (crossSquare (tensorFamilySquares h.squares l.squares) (tensorCell f.cell g.cell) r)
          (C.assocInvNat r f.hom g.hom)))
      (pasteNat (C.tensorNat (idNat f.hom) (crossSquare l.squares g.cell r))
        (pasteNat (C.assocInvNat f.hom r g.hom)
          (C.tensorNat (crossSquare h.squares f.cell r) (idNat g.hom))))
      (hexagonCell h.app l.app x).hom (hexagonCell h'.app l'.app x').hom :=
  crossSquare_tensor f g r ▸ hexagonCell_squareComm _ _

end FurtherProofs.EmergentFermions

end
