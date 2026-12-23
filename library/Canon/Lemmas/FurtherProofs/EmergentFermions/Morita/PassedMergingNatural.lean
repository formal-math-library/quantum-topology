/-
Merging after passing is natural.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.CrossSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PassedMerging
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SharpCellLaws

/-!
# Naturality of merging after passing

Half-braided endofunctors of a module 2-category are half-braided module 2-functors over the
endofunctors. Two 1-morphisms have a square for the braiding of endofunctors and one for the
half-braiding of module 2-functors, and these agree at every object. So the comparison of passing
and merging with merging and braiding is natural.

* `FurtherProofs.EmergentFermions.cellApp_crossSquare_sharp`: the two squares agree.
* `FurtherProofs.EmergentFermions.sharpPassIso_naturality`: the comparison is natural.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {D : Type u₁} [Bicategory.{w₁, v₁} D]

/-- An identity at the end of a composite is dropped. -/
theorem core_dropWhisker {a b c : D} {x₁ x₂ x₃ x₄ x₅ x₆ : a ⟶ c} {p : a ⟶ b} {q : b ⟶ c}
    (η₁ : x₁ ⟶ x₂) (η₂ : x₂ ⟶ x₃) (η₃ : x₃ ⟶ x₄) (η₄ : x₄ ⟶ x₅) (η₅ : x₅ ⟶ x₆)
    (η₆ : x₆ ⟶ p ≫ q) :
    η₁ ≫ η₂ ≫ η₃ ≫ η₄ ≫ η₅ ≫ η₆ ≫ p ◁ 𝟙 q = η₁ ≫ η₂ ≫ η₃ ≫ η₄ ≫ η₅ ≫ η₆ := by
  simp

/-- Two ways around a cube. -/
theorem core_crossEq {o p q p₂ r r₀ s s₀ : D} {G : o ⟶ p} {F' : p ⟶ q} {F : o ⟶ p₂} {G' : p₂ ⟶ q}
    {H' : q ⟶ s} {H₁ : p ⟶ r} {K : r ⟶ s} {H₀ : o ⟶ r₀} {J : r₀ ⟶ r} {H₂ : p₂ ⟶ s₀} {J' : s₀ ⟶ s}
    {K₀ : r₀ ⟶ s₀} (S' : F' ≫ H' ≅ H₁ ≫ K) (S : F ≫ H₂ ≅ H₀ ≫ K₀) (T : G ≫ H₁ ≅ H₀ ≫ J)
    (T' : G' ≫ H' ≅ H₂ ≫ J') (ν : G ≫ F' ≅ F ≫ G') (μ : K₀ ≫ J' ≅ J ≫ K)
    (h : SquareComm (pasteNat ν.symm S') (pasteNat S μ) T.hom T'.hom) :
    (α_ _ _ _).hom ≫ G ◁ S'.hom ≫ (α_ _ _ _).inv ≫ T.hom ▷ K ≫ (α_ _ _ _).hom ≫ H₀ ◁ μ.inv =
      ν.hom ▷ H' ≫ (α_ _ _ _).hom ≫ F ◁ T'.hom ≫ (α_ _ _ _).inv ≫ S.hom ▷ J' ≫
        (α_ _ _ _).hom := by
  unfold SquareComm at h
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h
  calc
    _ = 𝟙 _ ⊗≫ (ν.hom ≫ ν.inv) ▷ H' ⊗≫ G ◁ S'.hom ⊗≫ T.hom ▷ K ⊗≫ H₀ ◁ μ.inv ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = ν.hom ▷ H' ⊗≫ (F ◁ T'.hom ≫ (α_ F H₂ J').inv ≫ S.hom ▷ J' ≫ (α_ H₀ K₀ J').hom ≫
          H₀ ◁ μ.hom ≫ (α_ H₀ J K).inv) ⊗≫ H₀ ◁ μ.inv ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = ν.hom ▷ H' ⊗≫ F ◁ T'.hom ⊗≫ S.hom ▷ J' ⊗≫ H₀ ◁ (μ.hom ≫ μ.inv) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [Iso.hom_inv_id]; bicategory

end Plain

open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

section Endofunctors

variable {F F' G G' : LinearModuleEnd k A}

/-- A tensor product of transformations, one after the other, reads as a naturality square. -/
theorem reads_endTensorSplit (φ : F ⟶ F') (θ : G ⟶ G') (m : M) :
    Reads (cellApp k A ((LinearModuleEnd.monoidal k A).tensorHomIso (λ_ φ).symm (ρ_ θ).symm ≪≫
        (tensorator (LinearModuleEnd.monoidal k A).tensor (𝟙 F) φ θ (𝟙 G')).symm).hom m)
      (Iso.refl (((LinearModuleEnd.monoidal k A).tensorHom φ θ).hom.trans.app m))
      (readComp (OppEnd.readRight k A θ F m) (OppEnd.readLeft k A G' φ m))
      (θ.hom.trans.naturality (φ.hom.trans.app m)).hom :=
  Reads.inv (η := cellIso k A (tensorator (OppEnd.tensorAssociator k A).tensor θ (𝟙 G') (𝟙 F) φ ≪≫
        (OppEnd.tensorAssociator k A).tensorHomIso (ρ_ θ) (λ_ φ)) m)
    (η' := (θ.hom.trans.naturality (φ.hom.trans.app m)).symm)
    (OppEnd.reads_tensorHom_merge k A θ φ m)

/-- Two transformations, one after the other, as a tensor product. -/
theorem reads_endTensorMerge (θ : G ⟶ G') (φ : F ⟶ F') (m : M) :
    Reads (cellApp k A (tensorator (LinearModuleEnd.monoidal k A).tensor θ (𝟙 G') (𝟙 F) φ ≪≫
        (LinearModuleEnd.monoidal k A).tensorHomIso (ρ_ θ) (λ_ φ)).hom m)
      (readComp (OppEnd.readLeft k A F θ m) (OppEnd.readRight k A φ G' m))
      (Iso.refl (((LinearModuleEnd.monoidal k A).tensorHom θ φ).hom.trans.app m)) (𝟙 _) :=
  Reads.inv (η := cellIso k A (OppEnd.tensorSplit k A φ θ) m) (η' := Iso.refl _)
    (OppEnd.reads_tensorHom_split k A φ θ m)

/-- The square of the braiding of endofunctors at an object. -/
theorem reads_endCrossSquare {h : BraidFamily (LinearModuleEnd.monoidal k A).toTensorAssociator F}
    {h' : BraidFamily (LinearModuleEnd.monoidal k A).toTensorAssociator F'}
    (n : FamilySquares (LinearModuleEnd.monoidal k A).toTensorAssociator h) {f : F ⟶ F'}
    (γ : CellOver (LinearModuleEnd.monoidal k A).toTensorAssociator h h' f) (g : G ⟶ G') (m : M)
    {H₀ : G.1.obj (F.1.obj m) ⟶ F.1.obj (G.1.obj m)}
    {H₁ : G'.1.obj (F.1.obj m) ⟶ F.1.obj (G'.1.obj m)}
    {H' : G'.1.obj (F'.1.obj m) ⟶ F'.1.obj (G'.1.obj m)}
    (e₀ : (h G).hom.trans.app m ≅ H₀) (e₁ : (h G').hom.trans.app m ≅ H₁)
    (e' : (h' G').hom.trans.app m ≅ H')
    {Γ : G'.1.map (f.hom.trans.app m) ≫ H' ⟶ H₁ ≫ f.hom.trans.app (G'.1.obj m)}
    {N : g.hom.trans.app (F.1.obj m) ≫ H₁ ⟶ H₀ ≫ F.1.map (g.hom.trans.app m)}
    (hγ : Reads (cellApp k A (γ G').hom m) (readComp (OppEnd.readLeft k A G' f m) e')
      (readComp e₁ (OppEnd.readRight k A f G' m)) Γ)
    (hn : Reads (cellApp k A (n g).hom m) (readComp (OppEnd.readRight k A g F m) e₁)
      (readComp e₀ (OppEnd.readLeft k A F g m)) N) :
    Reads (cellApp k A (crossSquare n γ g).hom m)
      (readComp (Iso.refl (((LinearModuleEnd.monoidal k A).tensorHom f g).hom.trans.app m)) e')
      (readComp e₀ (Iso.refl (((LinearModuleEnd.monoidal k A).tensorHom g f).hom.trans.app m)))
      ((g.hom.trans.naturality (f.hom.trans.app m)).hom ▷ H' ≫ (α_ _ _ _).hom ≫
        g.hom.trans.app (F.1.obj m) ◁ Γ ≫ (α_ _ _ _).inv ≫
        N ▷ f.hom.trans.app (G'.1.obj m) ≫ (α_ _ _ _).hom) := by
  refine ((reads_endTensorSplit f g m).whiskerRight.comp (Reads.associator.comp
    (hγ.whiskerLeft.comp (Reads.associator_inv.comp (hn.whiskerRight.comp (Reads.associator.comp
      (reads_endTensorMerge g f m).whiskerLeft)))))).of_eq rfl ?_
  exact core_dropWhisker (D := M) _ _ _ _ _ _

end Endofunctors

variable {X X' Y Y' : HalfBraided (LinearModuleEnd.monoidal k A)} (f : X ⟶ X') (g : Y ⟶ Y')

/-- **The square of the half-braiding of an image is that of the braiding.** -/
theorem cellApp_crossSquare_sharp (m : M) :
    cellApp k (evalModule k A)
        (crossSquare (sharpBraiding X).squares (sharpCell f) (sharp.map g)).hom m =
      cellApp k A (crossSquare Y.braiding.squares (TwoHalfBraiding.Hom.cell g)
        (TwoHalfBraiding.Hom.hom f)).hom m := by
  have h := OppEnd.reads_crossSquare k (evalModule k A) (sharpBraiding X).squares (sharpCell f)
    (sharp.map g) m (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (Γ := (sharpSquare Y' (TwoHalfBraiding.Hom.hom f) m).hom)
    (N := (sharpHomSquare g X.obj m).hom)
    ((reads_sharpCell f (sharpObj Y') m).of_eq rfl
      (congrArg Iso.hom (exchangeSquare_sharpFunctor Y' (TwoHalfBraiding.Hom.hom f) m)))
    ((reads_passNat X (sharp.map g) m).of_eq rfl
      (congrArg Iso.hom (comparisonSquare_sharpComparison g X.obj m)))
  have h' := reads_endCrossSquare Y.braiding.squares (TwoHalfBraiding.Hom.cell g)
    (TwoHalfBraiding.Hom.hom f) m (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (reads_sharpHomSquare g X'.obj m)
    (core_readsSquare (Q := M) _ _ (cellIso k A (Y.braiding.squares (TwoHalfBraiding.Hom.hom f)) m))
  exact h.eq h' (core_crossEq (D := M) _ _ _ _ _ _
    (squareComm_sharpSquare g (TwoHalfBraiding.Hom.hom f) m))

/-- **Merging after passing is natural.** -/
theorem sharpPassIso_naturality (L : CentreLaws (LinearModuleEnd.monoidal k A)) :
    SquareComm
      (pasteNat (crossSquare (sharpBraiding X).squares (sharpCell f) (sharp.map g))
        (mergeNat L f g))
      (pasteNat (mergeNat L g f) (sharp.mapSquare (L.braid.bNat g f)))
      (sharpPassIso L X Y).hom (sharpPassIso L X' Y').hom := by
  refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
    fun m ↦ ?_))
  have h : cellIso k (evalModule k A)
        (crossSquare (sharpBraiding X).squares (sharpCell f) (sharp.map g)) m =
      cellIso k A (crossSquare Y.braiding.squares (TwoHalfBraiding.Hom.cell g)
        (TwoHalfBraiding.Hom.hom f)) m := Iso.ext (cellApp_crossSquare_sharp f g m)
  have h' : SquareComm (pasteNat (cellIso k (evalModule k A)
        (crossSquare (sharpBraiding X).squares (sharpCell f) (sharp.map g)) m) (idNat _))
      (pasteNat (idNat _) (cellIso k A (crossSquare Y.braiding.squares (TwoHalfBraiding.Hom.cell g)
        (TwoHalfBraiding.Hom.hom f)) m)) (sharpPassApp L X Y m).hom (sharpPassApp L X' Y' m).hom :=
    h ▸ (SquareComm.rightUnitor_hom (C := M) _).comp (SquareComm.leftUnitor_inv (C := M) _)
  have e : cellIso k (evalModule k A) (sharp.mapSquare (L.braid.bNat g f)) m =
      cellIso k A (crossSquare Y.braiding.squares (TwoHalfBraiding.Hom.cell g)
        (TwoHalfBraiding.Hom.hom f)) m :=
    Iso.ext ((Category.id_comp _).trans (Category.comp_id _))
  exact (congrArg (fun z : _ ≅ _ ↦ _ ◁ (sharpPassApp L X' Y' m).hom ≫ (pasteNat (idNat _) z).hom)
    e).trans h'

end FurtherProofs.EmergentFermions

end
