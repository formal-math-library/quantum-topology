/-
A tensor comparison and a unit comparison of the skeletal 2-category on `ℤ/2` whose components are
the non-identity 1-cell.
-/
import Canon.Lemmas.Bicategory.SkeletalZTwo

/-!
# Comparisons with non-identity components

In the skeletal 2-category `Pt` on `ℤ/2` every 1-cell is its own inverse, so the non-identity 1-cell
is an equivalence.

* `SkeletalComparison.chiOne`: the tensor comparison of the identity homomorphism with component the
  non-identity 1-cell and identity naturality cells.
* `SkeletalComparison.iotaOne`: the non-identity 1-cell as an adjoint equivalence.

A pasting that moves another comparison past one of these meets its naturality cell at the
non-identity 1-cell.
-/

open CategoryTheory Bicategory SkeletalZTwo
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherTheory.SkeletalComparison

/-- The strong transformation between two homomorphisms to `Pt` with the same cells whose component
is the non-identity 1-cell and whose naturality cells are identities. -/
def oneTrans (F G : Pt × Pt ⥤ᵖ Pt)
    (h : ∀ {a b : Pt × Pt} (f : a ⟶ b), val (F.map f) = val (G.map f))
    (h₂ : ∀ {a b : Pt × Pt} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η).lbl = (G.map₂ η).lbl)
    (hI : ∀ a : Pt × Pt, (F.mapId a).hom.lbl = (G.mapId a).hom.lbl)
    (hC : ∀ {a b c : Pt × Pt} (f : a ⟶ b) (g : b ⟶ c),
      (F.mapComp f g).hom.lbl = (G.mapComp f g).hom.lbl) : F ⟶ G where
  app _ := (1 : ZMod 2)
  naturality f := isoOfEq ((congrArg (· + 1) (h f)).trans (add_comm _ 1))
  naturality_naturality η := cell_ext ((add_zero _).trans ((h₂ η).trans (zero_add _).symm))
  naturality_id a := cell_ext (by
    simpa only [lbl_comp', lbl_isoOfEq_hom, lbl_whiskerLeft, lbl_whiskerRight, lbl_leftUnitor_hom,
      lbl_rightUnitor_inv, add_zero, zero_add] using (hI a).symm)
  naturality_comp f g := cell_ext (by
    simpa only [lbl_comp', lbl_isoOfEq_hom, lbl_whiskerLeft, lbl_whiskerRight, lbl_associator_hom,
      lbl_associator_inv, add_zero, zero_add] using (hC f g).symm)

/-- The tensor comparison of the identity homomorphism of `Pt` with component the non-identity
1-cell and identity naturality cells. -/
def chiOne : Bicategory.Equivalence (((Pseudofunctor.id Pt).prod (Pseudofunctor.id Pt)).comp
      tensorAssociator.tensor) (tensorAssociator.tensor.comp (Pseudofunctor.id Pt)) :=
  Equivalence.mkOfAdjointifyCounit
    (f := oneTrans _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ => add_comm _ _)
    (g := oneTrans _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ => add_comm _ _)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => isoOfEq (by decide : (0 : ZMod 2) = 1 + 1))
      fun _ => cell_ext rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => isoOfEq (by decide : (1 : ZMod 2) + 1 = 0))
      fun _ => cell_ext rfl)

/-- The adjoint equivalence of the object of `Pt` with itself by the non-identity 1-cell. -/
def iotaOne : Bicategory.Equivalence Pt.pt Pt.pt :=
  Equivalence.mkOfAdjointifyCounit (f := oneCell) (g := oneCell)
    (isoOfEq (by decide : (0 : ZMod 2) = 1 + 1)) (isoOfEq (by decide : (1 : ZMod 2) + 1 = 0))

end FurtherTheory.SkeletalComparison
