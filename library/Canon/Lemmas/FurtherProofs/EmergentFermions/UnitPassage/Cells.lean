/-
1-morphisms of half-braided module endofunctors at the unit.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CellsCommuteIff
import Canon.Lemmas.FurtherProofs.EmergentFermions.UnitPassage.Trivialisation

/-!
# 1-morphisms of half-braided objects at the unit

A 1-morphism `f` between half-braided module endofunctors has a cell at the unit. This cell commutes
with the monoidality of the half-braidings, so that the 2-morphism of `f` by which it differs from
an identity is its own square. Hence the trivialisations of the half-braidings make it an identity.

* `FurtherProofs.EmergentFermions.isUnitSquare_cellSquare_unit`
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o o' : Q} {f : o ⟶ o'} {κ : f ⟶ f}
  {x y x₁ p : o ⟶ o} {x' y' x₁' p' : o' ⟶ o'} {ex : x ≅ 𝟙 o} {ey : y ≅ 𝟙 o} {ex₁ : x₁ ≅ 𝟙 o}
  {ep : p ≅ 𝟙 o} {ex' : x' ≅ 𝟙 o'} {ey' : y' ≅ 𝟙 o'} {ex₁' : x₁' ≅ 𝟙 o'} {ep' : p' ≅ 𝟙 o'}

/-- A square that trivialised 2-morphisms turn into a unit square. -/
theorem core_isUnitSquare_of_comm {n : f ≫ x' ⟶ x ≫ f} {n₂ : f ≫ y' ⟶ y ≫ f} {σ : x ⟶ y}
    {σ' : x' ⟶ y'} (H : f ◁ σ' ≫ n₂ = n ≫ σ ▷ f) (hσ : IsTriv σ ex ey) (hσ' : IsTriv σ' ex' ey')
    (h : IsUnitSquare n₂ κ ey ey') : IsUnitSquare n κ ex ex' := by
  unfold IsUnitSquare IsTriv at *
  rw [← hσ, ← hσ', comp_whiskerRight, whiskerLeft_comp, Category.assoc, ← reassoc_of% H, h,
    Category.assoc]

/-- A square that trivialised squares turn into a unit square. -/
theorem core_isUnitSquare_pass {N : f ≫ x' ≅ x ≫ f} {N₂ : f ≫ y' ≅ y ≫ f} {m : p ≫ x ≅ y ≫ 𝟙 o}
    {m' : p' ≫ x' ≅ y' ≫ 𝟙 o'} {F : p ≫ f ≅ f ≫ p'}
    (H : SquareComm (pasteNat F m') (pasteNat m (idNat f).symm) N₂.hom N.hom)
    (hm : IsTriv m.hom (trivComp ep ex) (trivComp ey (Iso.refl (𝟙 o))))
    (hm' : IsTriv m'.hom (trivComp ep' ex') (trivComp ey' (Iso.refl (𝟙 o'))))
    (hF : F.hom ≫ f ◁ ep'.hom ≫ (ρ_ f).hom = ep.hom ▷ f ≫ (λ_ f).hom)
    (h : IsUnitSquare N.hom κ ex ex') : IsUnitSquare N₂.hom κ ey ey' := by
  unfold IsUnitSquare IsTriv SquareComm at *
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.refl_hom, Category.comp_id] at hm hm'
  refine core_whiskerRight_injective (Iso.refl (𝟙 o')) ((cancel_epi (pasteNat F m').hom).1 ?_)
  rw [comp_whiskerRight, reassoc_of% H.symm]
  simp only [pasteNat, idNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ p ◁ N.hom ⊗≫ (m.hom ≫ ey.hom ▷ 𝟙 o ≫ (λ_ (𝟙 o)).hom) ▷ f ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (p ◁ N.hom ≫ ep.hom ▷ (x ≫ f)) ⊗≫ ex.hom ▷ f ⊗≫ 𝟙 _ := by
      rw [hm]; bicategory
    _ = 𝟙 _ ⊗≫ ep.hom ▷ (f ≫ x') ⊗≫ (N.hom ≫ ex.hom ▷ f ≫ (λ_ f).hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (ep.hom ▷ f ≫ (λ_ f).hom) ▷ x' ⊗≫ f ◁ ex'.hom ⊗≫ κ ▷ 𝟙 o' ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ F.hom ▷ x' ⊗≫ f ◁ (ep'.hom ▷ x' ≫ (λ_ x').hom ≫ ex'.hom) ⊗≫ κ ▷ 𝟙 o' ⊗≫ 𝟙 _ := by
      rw [← hF]; bicategory
    _ = _ := by rw [← hm']; bicategory

/-- **A square that commutes with a splitting of two trivialised 1-morphisms** is an identity
square. -/
theorem core_isUnitSquare_split {N : f ≫ x' ≅ x ≫ f} {N₂ : f ≫ y' ≅ y ≫ f} {m : p ≫ x ≅ y ≫ 𝟙 o}
    {m' : p' ≫ x' ≅ y' ≫ 𝟙 o'} {F : p ≫ f ≅ f ≫ p'} {S : y ≅ x ≫ x} {S' : y' ≅ x' ≫ x'}
    (H : SquareComm (pasteNat F m') (pasteNat m (idNat f).symm) N₂.hom N.hom)
    (hm : IsTriv m.hom (trivComp ep ex) (trivComp ey (Iso.refl (𝟙 o))))
    (hm' : IsTriv m'.hom (trivComp ep' ex') (trivComp ey' (Iso.refl (𝟙 o'))))
    (hF : F.hom ≫ f ◁ ep'.hom ≫ (ρ_ f).hom = ep.hom ▷ f ≫ (λ_ f).hom)
    (hS : IsTriv S.hom ey (trivComp ex ex)) (hS' : IsTriv S'.hom ey' (trivComp ex' ex'))
    (H' : f ◁ S'.hom ≫ (pasteNat N N).hom = N₂.hom ≫ S.hom ▷ f) :
    IsUnitSquare N.hom (𝟙 f) ex ex' := by
  let κ : f ≅ f := (ρ_ f).symm ≪≫ whiskerLeftIso f ex'.symm ≪≫ N ≪≫ whiskerRightIso ex f ≪≫ λ_ f
  have h : IsUnitSquare N.hom κ.hom ex ex' := core_isUnitSquare_mk N.hom ex ex'
  have h₂ := core_isUnitSquare_pass H hm hm' hF h
  have h₃ := core_isUnitSquare_of_comm H' hS hS' (h.paste h)
  have e : κ.hom = κ.hom ≫ κ.hom := core_isUnitSquare_unique h₂ h₃
  have e' : κ.hom = 𝟙 f := ((cancel_epi κ.hom).1 ((Category.comp_id _).trans e)).symm
  exact h.of_eq rfl e'

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {P P' : LinearModuleEnd k A} {h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator P}
  {h' : BraidFamily (OppEnd.monoidal k A).toTensorAssociator P'}

/-- **1-morphisms of half-braided objects respect the trivialisations at the unit.** -/
theorem isUnitSquare_cellSquare_unit
    {n : FamilySquares (OppEnd.monoidal k A).toTensorAssociator h}
    {n' : FamilySquares (OppEnd.monoidal k A).toTensorAssociator h'}
    {R : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator h X Y}
    {R' : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator h' X Y} {f : P ⟶ P'}
    {γ : CellOver (OppEnd.monoidal k A).toTensorAssociator h h' f} (hn : CellNatural n n' γ)
    (hm : CellMonoidal R R' γ) {m : M}
    {e : (h (OppEnd.monoidal k A).tensorUnit.unit).hom.trans.app m ≅ 𝟙 (P.1.obj m)}
    {e' : (h' (OppEnd.monoidal k A).tensorUnit.unit).hom.trans.app m ≅ 𝟙 (P'.1.obj m)}
    (he : TrivialAt k A n R m e) (he' : TrivialAt k A n' R' m e') :
    IsUnitSquare (Q := M) (cellSquare k A γ (OppEnd.monoidal k A).tensorUnit.unit m).hom
      (𝟙 (f.hom.trans.app m)) e e' := by
  let U := OppEnd.monoidal k A
  let I := U.tensorUnit.unit
  obtain ⟨d, hd, hS⟩ := he
  obtain ⟨d', hd', hS'⟩ := he'
  have H := (cellsCommute_iff k A n n' (U.tensorUnit.lApp I) (γ (U.tensorObj I I)) (γ I)).1
    (hn (U.tensorUnit.lApp I)) m
  have H' := (cellMonoidal_iff k A R R' γ).1 hm I I m
  have hI : I.1.toPseudofunctor.mapSquare (cellSquare k A γ I m) = cellSquare k A γ I m :=
    Iso.ext ((Category.id_comp _).trans (Category.comp_id _))
  exact core_isUnitSquare_split (Q := M) (N := cellSquare k A γ I m)
    (N₂ := cellSquare k A γ (U.tensorObj I I) m)
    (m := natSquare k A n (U.tensorUnit.lApp I) m) (m' := natSquare k A n' (U.tensorUnit.lApp I) m)
    (F := f.hom.trans.naturality (𝟙 m)) (S := splitIso k A (R I I) m)
    (S' := splitIso k A (R' I I) m) H hd hd'
    (naturality_trivMap (Q := M) (P := M) f.hom.trans (Iso.refl (𝟙 m)))
    (core_isTriv_congr (Q := M) hS rfl (congrArg (trivComp e) (Iso.trans_refl e)))
    (core_isTriv_congr (Q := M) hS' rfl (congrArg (trivComp e') (Iso.trans_refl e')))
    ((congrArg (fun N ↦ _ ◁ (splitIso k A (R' I I) m).hom ≫
      (CategoryTheory.Bicategory.pasteNat (cellSquare k A γ I m) N).hom) hI).symm.trans H')

end FurtherProofs.EmergentFermions

end
