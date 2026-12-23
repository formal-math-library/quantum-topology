import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.RelatedAction
import Canon.Lemmas.TopologicalTheories.Fusion.CentreCellClosure
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Transposition of compatible 2-morphisms

Let the two 1-morphisms of an adjunction be passed by endomorphisms, compatibly with the unit or
the counit. Then the transpose of a 2-morphism that is compatible with the endomorphisms is
compatible with them. In a monoidal bicategory the unit and the counit of an adjunction, tensored
with an object, are compatible with the interchange.

## Main results

* `FurtherProofs.EmergentFermions.squareComm_homEquiv₁_symm`,
  `FurtherProofs.EmergentFermions.squareComm_homEquiv₂_symm`
* `FurtherProofs.EmergentFermions.squareComm_counit_tensorLeftBy`,
  `FurtherProofs.EmergentFermions.squareComm_unit_tensorRightBy`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {B : Type u} [Bicategory.{w, v} B] {a b c d : B} {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r)
  {p : a ⟶ a} {s : b ⟶ b} {t : c ⟶ c} {q : d ⟶ d} {nl : s ≫ l ≅ l ≫ t} {nr : t ≫ r ≅ r ≫ s}

/-- Transposition of the right adjoint preserves the modification law. -/
theorem squareComm_homEquiv₂_symm
    (hε : SquareComm (pasteNat nr nl) (idNat t) adj.counit adj.counit) {g : a ⟶ b} {h : a ⟶ c}
    {ng : p ≫ g ≅ g ≫ s} {nh : p ≫ h ≅ h ≫ t} {φ : g ⟶ h ≫ r}
    (hφ : SquareComm ng (pasteNat nh nr) φ φ) :
    SquareComm (pasteNat ng nl) nh (adj.homEquiv₂.symm φ) (adj.homEquiv₂.symm φ) := by
  rw [Adjunction.homEquiv₂_symm_apply]
  exact (hφ.whiskerRight nl).comp <| (SquareComm.associator_hom _ _ _).comp <|
    (hε.whiskerLeft nh).comp (SquareComm.rightUnitor_hom nh)

/-- Transposition of the left adjoint preserves the modification law. -/
theorem squareComm_homEquiv₁_symm
    (hη : SquareComm (idNat s) (pasteNat nl nr) adj.unit adj.unit) {g : b ⟶ d} {h : c ⟶ d}
    {ng : s ≫ g ≅ g ≫ q} {nh : t ≫ h ≅ h ≫ q} {φ : r ≫ g ⟶ h}
    (hφ : SquareComm (pasteNat nr ng) nh φ φ) :
    SquareComm ng (pasteNat nl nh) (adj.homEquiv₁.symm φ) (adj.homEquiv₁.symm φ) := by
  rw [Adjunction.homEquiv₁_symm_apply]
  exact (SquareComm.leftUnitor_inv ng).comp <| (hη.whiskerRight ng).comp <|
    (SquareComm.associator_hom _ _ _).comp (hφ.whiskerLeft nl)

end Plain

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {a b c x x' : M}

/-- The interchange with a composite on the right is pasted from those with its factors. -/
theorem leftComp_inv_interchange (p : x ⟶ x') (f : a ⟶ b) (g : b ⟶ c) :
    SquareComm (pasteNat (S.tensorInterchange p f) (S.tensorInterchange p g))
      (S.tensorInterchange p (f ≫ g)) (leftComp x f g).inv (leftComp x' f g).inv := by
  have h := leftComp_inv_squareComm (S := S) (p := p) (idNat f).symm (idNat g).symm
  rwa [pasteNat_idNat_symm, ← tensorInterchange_eq, ← tensorInterchange_eq,
    ← tensorInterchange_eq] at h

/-- The interchange with a composite on the left is pasted from those with its factors. -/
theorem rightComp_interchange (p : x ⟶ x') (f : a ⟶ b) (g : b ⟶ c) :
    SquareComm (S.tensorInterchange (f ≫ g) p).symm
      (pasteNat (S.tensorInterchange f p).symm (S.tensorInterchange g p).symm)
      (rightComp f g x).hom (rightComp f g x').hom := by
  have h := rightComp_squareComm (S := S) (p := p) (idNat f).symm (idNat g).symm
  rwa [pasteNat_idNat_symm, ← tensorInterchange_symm_eq, ← tensorInterchange_symm_eq,
    ← tensorInterchange_symm_eq] at h

/-- The counit of an adjunction, tensored with an object on the left, is compatible with the
interchange. -/
theorem squareComm_counit_tensorLeftBy (p : x ⟶ x) {q : a ⟶ b} {m : b ⟶ a} (adj : q ⊣ m) :
    SquareComm (pasteNat (S.tensorInterchange p m) (S.tensorInterchange p q))
      (idNat (S.tensorHom p (𝟙 b))) ((tensorLeftBy S x).mapAdjunction adj).counit
      ((tensorLeftBy S x).mapAdjunction adj).counit := by
  have e : (idNat (𝟙 b)).symm = idNat (𝟙 b) := by
    ext
    simp [idNat, unitors_equal, unitors_inv_equal]
  have h := S.tensorIdIso_squareComm (u := p) (v := 𝟙 b)
  rw [← e, ← tensorInterchange_eq] at h
  rw [Pseudofunctor.mapAdjunction_counit, tensorLeftBy_mapId]
  exact (leftComp_inv_interchange p m q).comp ((tensorInterchange_squareComm' p adj.counit).comp h)

/-- The unit of an adjunction, tensored with an object on the right, is compatible with the
interchange. -/
theorem squareComm_unit_tensorRightBy (p : x ⟶ x) {q : a ⟶ b} {m : b ⟶ a} (adj : q ⊣ m) :
    SquareComm (idNat (S.tensorHom (𝟙 a) p))
      (pasteNat (S.tensorInterchange q p).symm (S.tensorInterchange m p).symm)
      ((tensorRightBy S x).mapAdjunction adj).unit
      ((tensorRightBy S x).mapAdjunction adj).unit := by
  have e : (idNat (𝟙 a)).symm = idNat (𝟙 a) := by
    ext
    simp [idNat, unitors_equal, unitors_inv_equal]
  have h := S.tensorIdIso_inv_squareComm (u := 𝟙 a) (v := p)
  rw [← e, ← tensorInterchange_symm_eq] at h
  have hi : (tensorRightBy S x).mapId a = S.tensorIdIso a x := Iso.ext (tensorRightBy_mapId x a)
  rw [Pseudofunctor.mapAdjunction_unit, hi]
  exact h.comp ((tensorInterchange_squareComm p adj.unit).comp (rightComp_interchange p q m))

end FurtherProofs.EmergentFermions
