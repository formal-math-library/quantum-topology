/-
The unitors of a monoidal bicategory are 1-morphisms of its centre.
-/
import Canon.Lemmas.Bicategory.OverNatural
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CompatibleCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.UnitBraid
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.UnitorPasting

/-!
# The cells over the unitors

The unitors of a monoidal bicategory `MC` carry cells that compare the composites of a half-braiding
with that of the unit with the half-braiding itself (`HigherFusion.rightUnitorCell`,
`HigherFusion.leftUnitorCell`). The cells are natural, and the naturality squares of the unitors are
compatible with them.

* `FurtherProofs.EmergentFermions.rightUnitorCell_cellNatural`,
  `FurtherProofs.EmergentFermions.leftUnitorCell_cellNatural`: they are natural.
* `FurtherProofs.EmergentFermions.cellCompatible_rNat`,
  `FurtherProofs.EmergentFermions.cellCompatible_lNat`: the naturality squares.
-/

universe w₁ v₁ u₁

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] (MC : MonoidalBicategory C) {a a' x x' : C}

/-- The counit of the right unitor satisfies the modification law. -/
theorem rInvHomId_squareComm (t : x ⟶ x') :
    SquareComm (pasteNat (MC.tensorUnit.rightUnitor.inv.naturality t) (MC.tensorUnit.rNat t))
      (idNat t) (MC.rInvHomId x).hom (MC.rInvHomId x').hom := by
  have h := MC.tensorUnit.rightUnitor.counit.hom.as.naturality t
  rwa [naturality_comp_eq_pasteNat, naturality_id_eq_idNat'] at h

section Whisker

variable {p : a ⟶ a'} {y y' z z' : C} {t : y ⟶ y'} {s : z ⟶ z'} {f : y ⟶ z} {g : z ⟶ y}
  {f' : y' ⟶ z'} {g' : z' ⟶ y'} {η : 𝟙 y ≅ f ≫ g} {η' : 𝟙 y' ≅ f' ≫ g'} {m₁ : t ≫ f' ≅ f ≫ s}
  {m₂ : s ≫ g' ≅ g ≫ t}

/-- A unit tensored with an identity on the left satisfies the modification law. -/
theorem mapUnitIso_tensorLeftBy_squareComm
    (h : SquareComm (idNat t) (pasteNat m₁ m₂) η.hom η'.hom) :
    SquareComm (idNat (MC.tensorHom p t))
      (pasteNat (MC.tensorNat (idNat p) m₁) (MC.tensorNat (idNat p) m₂))
      ((tensorLeftBy MC.toTensorAssociator a).mapUnitIso η).hom
      ((tensorLeftBy MC.toTensorAssociator a').mapUnitIso η').hom := by
  have h₀ : SquareComm (MC.tensorNat (idNat p) (idNat t)) (idNat (MC.tensorHom p t))
      ((tensorLeftBy MC.toTensorAssociator a).mapId y).hom
      ((tensorLeftBy MC.toTensorAssociator a').mapId y').hom := by
    rw [tensorLeftBy_mapId_hom, tensorLeftBy_mapId_hom]
    exact MC.tensorIdIso_squareComm
  exact (SquareComm.inv _ _ h₀).comp ((MC.tensorHomIso_squareComm (e := Iso.refl _)
    (e' := Iso.refl _) (SquareComm.refl (idNat p)) h).comp (leftComp_squareComm m₁ m₂))

/-- A unit tensored with an identity on the right satisfies the modification law. -/
theorem mapUnitIso_tensorRightBy_squareComm
    (h : SquareComm (idNat t) (pasteNat m₁ m₂) η.hom η'.hom) :
    SquareComm (idNat (MC.tensorHom t p))
      (pasteNat (MC.tensorNat m₁ (idNat p)) (MC.tensorNat m₂ (idNat p)))
      ((tensorRightBy MC.toTensorAssociator a).mapUnitIso η).hom
      ((tensorRightBy MC.toTensorAssociator a').mapUnitIso η').hom := by
  have h₀ : SquareComm (MC.tensorNat (idNat t) (idNat p)) (idNat (MC.tensorHom t p))
      ((tensorRightBy MC.toTensorAssociator a).mapId y).hom
      ((tensorRightBy MC.toTensorAssociator a').mapId y').hom := by
    rw [tensorRightBy_mapId_hom, tensorRightBy_mapId_hom]
    exact MC.tensorIdIso_squareComm
  exact (SquareComm.inv _ _ h₀).comp ((MC.tensorHomIso_squareComm (f := Iso.refl _)
    (f' := Iso.refl _) h (SquareComm.refl (idNat p))).comp (rightComp_squareComm m₁ m₂))

end Whisker

/-- The change of the right unitor is natural. -/
theorem rightUnitorChange_squareComm (p : a ⟶ a') (t : x ⟶ x') :
    SquareComm (MC.tensorNat (MC.tensorUnit.rNat p) (idNat t))
      (pasteNat (pasteNat (MC.assocNat p (𝟙 MC.tensorUnit.unit) t)
        (pasteNat (MC.tensorNat (idNat p) ((unitBraid MC).naturality t))
          (MC.assocInvNat p t (𝟙 MC.tensorUnit.unit)))) (MC.tensorUnit.rNat (MC.tensorHom p t)))
      (rightUnitorChange MC a x).hom (rightUnitorChange MC a' x').hom := by
  refine changeUnitor_squareComm (MC.twoUnitors.mu_naturality p t)
    (nJ := MC.tensorNat (idNat p) (MC.tensorUnit.rightUnitor.inv.naturality t)) ?_
    (mapUnitIso_tensorLeftBy_squareComm MC ((rInvHomId_squareComm MC t).inv _ _))
    (afterInverse_squareComm (MC.assocCounitIso_squareComm p t (𝟙 _))
      (MC.twoUnitors.rho_naturality p t))
  rw [show (unitBraid MC).naturality t = pasteNat (MC.tensorUnit.lNat t)
    (MC.tensorUnit.rightUnitor.inv.naturality t) from naturality_comp_eq_pasteNat _ _ _]
  exact leftComp_squareComm _ _

/-- The change of the left unitor is natural. -/
theorem leftUnitorChange_squareComm (p : a ⟶ a') (t : x ⟶ x') :
    SquareComm (MC.tensorUnit.lNat (MC.tensorHom t p))
      (pasteNat (pasteNat (MC.assocInvNat (𝟙 MC.tensorUnit.unit) t p)
        (pasteNat (MC.tensorNat ((unitBraid MC).naturality t) (idNat p))
          (MC.assocNat t (𝟙 MC.tensorUnit.unit) p)))
        (MC.tensorNat (idNat t) (MC.tensorUnit.lNat p)))
      (leftUnitorChange MC a x).hom (leftUnitorChange MC a' x').hom := by
  refine changeUnitor_squareComm (afterInverse_squareComm (MC.assocCounitIso_squareComm (𝟙 _) t p)
      (MC.twoUnitors.lambda_naturality t p))
    (nJ := MC.tensorNat (MC.tensorUnit.rightUnitor.inv.naturality t) (idNat p)) ?_
    (mapUnitIso_tensorRightBy_squareComm MC ((rInvHomId_squareComm MC t).inv _ _))
    (MC.twoUnitors.mu_naturality t p)
  rw [show (unitBraid MC).naturality t = pasteNat (MC.tensorUnit.lNat t)
    (MC.tensorUnit.rightUnitor.inv.naturality t) from naturality_comp_eq_pasteNat _ _ _]
  exact rightComp_squareComm _ _

section Naturality

variable {y y' z z' : C} {u : y ⟶ y'} {v : z ⟶ z'} {f : y ⟶ z} {f' : y' ⟶ z'}

/-- The naturality squares of the right unitor are natural. -/
theorem rNat_squareComm (σ : u ≫ f' ≅ f ≫ v) :
    SquareComm (pasteNat (MC.tensorNat σ (idNat (𝟙 MC.tensorUnit.unit))) (MC.tensorUnit.rNat v))
      (pasteNat (MC.tensorUnit.rNat u) σ) (MC.tensorUnit.rNat f).hom
      (MC.tensorUnit.rNat f').hom := by
  have h := MC.tensorUnit.rightUnitor.hom.naturality_squareComm σ
  rw [Pseudofunctor.id_mapSquare] at h
  rwa [← tensorRightBy_mapSquare]

/-- The naturality squares of the left unitor are natural. -/
theorem lNat_squareComm (σ : u ≫ f' ≅ f ≫ v) :
    SquareComm (pasteNat (MC.tensorNat (idNat (𝟙 MC.tensorUnit.unit)) σ) (MC.tensorUnit.lNat v))
      (pasteNat (MC.tensorUnit.lNat u) σ) (MC.tensorUnit.lNat f).hom
      (MC.tensorUnit.lNat f').hom := by
  have h := MC.tensorUnit.leftUnitor.hom.naturality_squareComm σ
  rw [Pseudofunctor.id_mapSquare] at h
  rwa [← tensorLeftBy_mapSquare]

/-- The naturality square of the right unitor at an identity. -/
theorem legsComm_rNat_id (a : C) :
    LegsComm (MC.tensorUnit.rNat (𝟙 a)) (idNat (MC.tensorUnit.rApp a)).symm
      (MC.tensorIdIso a MC.tensorUnit.unit).hom (𝟙 (𝟙 a)) :=
  (legsComm_naturality_id MC.tensorUnit.rightUnitor.hom a).of_eq (tensorRightBy_mapId_hom MC _ _)
    rfl

/-- The naturality square of the left unitor at an identity. -/
theorem legsComm_lNat_id (a : C) :
    LegsComm (MC.tensorUnit.lNat (𝟙 a)) (idNat (MC.tensorUnit.lApp a)).symm
      (MC.tensorIdIso MC.tensorUnit.unit a).hom (𝟙 (𝟙 a)) :=
  (legsComm_naturality_id MC.tensorUnit.leftUnitor.hom a).of_eq (tensorLeftBy_mapId_hom MC _ _) rfl

end Naturality

section Natural

variable {g : BraidFamily MC.toTensorAssociator a} {g' : BraidFamily MC.toTensorAssociator a'}

/-- The cells over the right unitors are natural in both objects. -/
theorem rightUnitorCell_squareComm {p : a ⟶ a'} {t : x ⟶ x'}
    (σ : MC.tensorHom p t ≫ g' x' ≅ g x ≫ MC.tensorHom t p) :
    SquareComm (pasteNat (MC.tensorNat (MC.tensorUnit.rNat p) (idNat t)) σ)
      (pasteNat (tensorSquare σ ((unitBraid MC).naturality t))
        (MC.tensorNat (idNat t) (MC.tensorUnit.rNat p)))
      (rightUnitorCell MC g x).hom (rightUnitorCell MC g' x').hom :=
  unitorPass_squareComm (rightUnitorChange_squareComm MC p t) (rNat_squareComm MC σ)
    (MC.twoUnitors.rho_naturality t p)
    (((SquareComm.associator_inv _ _ _).whiskerLeft _).comp (SquareComm.associator_inv _ _ _))

/-- The cells over the left unitors are natural in both objects. -/
theorem leftUnitorCell_squareComm {p : a ⟶ a'} {t : x ⟶ x'}
    (σ : MC.tensorHom p t ≫ g' x' ≅ g x ≫ MC.tensorHom t p) :
    SquareComm (pasteNat (MC.tensorNat (MC.tensorUnit.lNat p) (idNat t)) σ)
      (pasteNat (tensorSquare ((unitBraid MC).naturality t) σ)
        (MC.tensorNat (idNat t) (MC.tensorUnit.lNat p)))
      (leftUnitorCell MC g x).hom (leftUnitorCell MC g' x').hom :=
  unitorPass_squareComm (MC.twoUnitors.lambda_naturality p t) (lNat_squareComm MC σ)
    (leftUnitorChange_squareComm MC p t) (SquareComm.refl _)

/-- **The cells over the right unitor are natural.** -/
theorem rightUnitorCell_cellNatural (n : FamilySquares MC.toTensorAssociator g) :
    CellNatural (tensorFamilySquares n fun t => (unitBraid MC).naturality t) n
      (rightUnitorCell MC g) :=
  fun t => (rightUnitorCell_squareComm MC (n t)).of_legsComm_iso
    (MC.tensorHomIso (MC.tensorIdIso a MC.tensorUnit.unit) (Iso.refl t))
    (MC.tensorHomIso (Iso.refl t) (Iso.refl (𝟙 a)))
    ((legsComm_interchange _ t _ (Iso.refl (𝟙 a)) (legsComm_rNat_id MC a)).pasteNat
      (legsComm_id (n t)))
    ((legsComm_tensorFamilySquares n _ t).pasteNat
      (legsComm_interchange' _ t _ (Iso.refl (𝟙 a)) (legsComm_rNat_id MC a)))

/-- **The cells over the left unitor are natural.** -/
theorem leftUnitorCell_cellNatural (n : FamilySquares MC.toTensorAssociator g) :
    CellNatural (tensorFamilySquares (fun t => (unitBraid MC).naturality t) n) n
      (leftUnitorCell MC g) :=
  fun t => (leftUnitorCell_squareComm MC (n t)).of_legsComm_iso
    (MC.tensorHomIso (MC.tensorIdIso MC.tensorUnit.unit a) (Iso.refl t))
    (MC.tensorHomIso (Iso.refl t) (Iso.refl (𝟙 a)))
    ((legsComm_interchange _ t _ (Iso.refl (𝟙 a)) (legsComm_lNat_id MC a)).pasteNat
      (legsComm_id (n t)))
    ((legsComm_tensorFamilySquares _ n t).pasteNat
      (legsComm_interchange' _ t _ (Iso.refl (𝟙 a)) (legsComm_lNat_id MC a)))

end Natural

/-- A square that trivialisations carry to the identity square. -/
theorem eq_of_legsComm_idNat {b c : C} {f : b ⟶ c} {u : b ⟶ b} {v : c ⟶ c} {n : u ≫ f ≅ f ≫ v}
    (s : u ≅ 𝟙 b) (t : v ≅ 𝟙 c) (h : LegsComm n (idNat f).symm s.hom t.hom) :
    whiskerRightIso s f ≪≫ λ_ f ≪≫ (ρ_ f).symm ≪≫ whiskerLeftIso f t.symm = n := by
  ext
  rw [← cancel_mono (f ◁ t.hom)]
  refine Eq.trans ?_ h
  simp [idNat]

/-- The identity cells of a pseudonatural braid are its squares at identities. -/
theorem idCell_eq_naturality
    (η : tensorLeftBy MC.toTensorAssociator a ⟶ tensorRightBy MC.toTensorAssociator a) (x : C) :
    idCell (S := MC.toTensorAssociator) η.app x = η.naturality (𝟙 x) := by
  have h := legsComm_naturality_id η x
  rw [tensorLeftBy_mapId_hom, tensorRightBy_mapId_hom] at h
  exact eq_of_legsComm_idNat _ _ h

section Compatible

variable {g : BraidFamily MC.toTensorAssociator a} {g' : BraidFamily MC.toTensorAssociator a'}
  {p : a ⟶ a'} (γ : CellOver MC.toTensorAssociator g g' p)

/-- **The naturality squares of the right unitor are 2-morphisms of the centre.** -/
theorem cellCompatible_rNat :
    CellCompatible (HigherFusion.compCell (tensorCell γ (idCell (unitBraid MC).app))
        (rightUnitorCell MC g'))
      (HigherFusion.compCell (rightUnitorCell MC g) γ) (MC.tensorUnit.rNat p).hom :=
  cellCompatible_of_squareComm _ fun x => by
    have h := rightUnitorCell_squareComm MC (γ x)
    rwa [← idCell_eq_naturality] at h

/-- **The naturality squares of the left unitor are 2-morphisms of the centre.** -/
theorem cellCompatible_lNat :
    CellCompatible (HigherFusion.compCell (tensorCell (idCell (unitBraid MC).app) γ)
        (leftUnitorCell MC g'))
      (HigherFusion.compCell (leftUnitorCell MC g) γ) (MC.tensorUnit.lNat p).hom :=
  cellCompatible_of_squareComm _ fun x => by
    have h := leftUnitorCell_squareComm MC (γ x)
    rwa [← idCell_eq_naturality] at h

end Compatible

end FurtherProofs.EmergentFermions
