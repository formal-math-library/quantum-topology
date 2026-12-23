/-
The odd object among the marked objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Basic
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.FermionCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.NegativeCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.UnitBraided
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CellsOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.CentreUnit

/-!
# The odd object

Let `s` be an involution of the unit `I` with its half-braiding in a linear monoidal bicategory. The
unit has two marks, the unit mark and its negative. With the second one it is a half-braided object
`m` among the marked objects, and `m ⊗ m` is the unit.

* `FurtherProofs.EmergentFermions.oddObject`: the object `m`.
* `FurtherProofs.EmergentFermions.oddBraided`: `m` with its half-braiding.
-/

universe w v u

open CategoryTheory Bicategory FarTopology.Fusion

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D}

section Passing

variable [∀ a b : D, Preadditive (a ⟶ b)] {k : Type*} [Field k] [∀ a b : D, Linear k (a ⟶ b)]
  {X X' : HalfBraided MD} {s : X.obj ⟶ X'.obj} {x y : D}

/-- Tensor products with the negative of a mark on the left. -/
theorem passing_tensorMark_neg_left (hD : MD.IsLinear k) (γ : (passing X X' s).Mark x)
    (δ : (passing X X' s).Mark y) : (passing X X' s).tensorMark (negCell γ) δ =
      negCell ((passing X X' s).tensorMark γ δ) :=
  CellsPaste.unique (exists_cellsPaste _ _ _ _).choose_spec
    ((exists_cellsPaste _ _ _ _).choose_spec.neg_left hD)

/-- Tensor products with the negative of a mark on the right. -/
theorem passing_tensorMark_neg_right (hD : MD.IsLinear k) (γ : (passing X X' s).Mark x)
    (δ : (passing X X' s).Mark y) : (passing X X' s).tensorMark γ (negCell δ) =
      negCell ((passing X X' s).tensorMark γ δ) :=
  CellsPaste.unique (exists_cellsPaste _ _ _ _).choose_spec
    ((exists_cellsPaste _ _ _ _).choose_spec.neg_right hD)

end Passing

/-- The 1-morphisms between marked objects are closed under isomorphisms. -/
theorem isClosedUnderIsomorphisms_marked {X : HalfBraided MD} {s : X.obj ⟶ X.obj}
    {μ : s ≫ s ≅ 𝟙 X.obj} {a b : D} (p : (marked μ).Mark a) (q : (marked μ).Mark b) :
    ((marked μ).Mem p q).IsClosedUnderIsomorphisms :=
  ⟨CellsCommute.of_iso⟩

variable {U : CentreUnit MD} {s : (unitBraided U).obj ⟶ (unitBraided U).obj}
  (μ : s ≫ s ≅ 𝟙 (unitBraided U).obj)

/-- The half-braiding of the unit restricts to the marked objects. -/
theorem admits_unitBraiding : (marked μ).Admits (marked μ).unitObj U.braiding :=
  Restriction.admits_centreUnit U isClosedUnderIsomorphisms_marked fun p =>
    ⟨p, ⟨(marked μ).left_mem p, (marked μ).leftInv_mem p⟩, (marked μ).right_mem p,
      (marked μ).rightInv_mem p⟩

/-- The unit among the marked objects with its half-braiding. -/
def unitMarked : HalfBraided (marked μ).monoidal :=
  ⟨(marked μ).unitObj, Restriction.halfBraiding U.braiding (admits_unitBraiding μ)⟩

variable [∀ a b : D, Preadditive (a ⟶ b)] {k : Type*} [Field k] [∀ a b : D, Linear k (a ⟶ b)]
  (hD : MD.IsLinear k)

include hD in
/-- The negative of the unit mark is a mark. -/
theorem isInvolutive_neg :
    IsInvolutive μ (negCell (passing (unitBraided U) (unitBraided U) s).unitMark) :=
  have := hD.toLocallyLinear
  (isInvolutive_unitMark μ).neg (k := k)

/-- **The odd object.** -/
def oddObject : (marked μ).Obj :=
  ⟨MD.tensorUnit.unit, negCell (passing (unitBraided U) (unitBraided U) s).unitMark,
    isInvolutive_neg μ hD⟩

/-- The half-braiding of the unit restricts to one of the odd object. -/
theorem admits_oddObject : (marked μ).Admits (oddObject μ hD) U.braiding := by
  have := hD.toLocallyLinear
  let R := passing (unitBraided U) (unitBraided U) s
  refine Restriction.admits_centreUnit U isClosedUnderIsomorphisms_marked fun {a} p =>
    ⟨⟨negCell p.1, p.2.neg (k := k)⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · change R.Mem (R.tensorMark (negCell R.unitMark) p.1) (negCell p.1) (MD.tensorUnit.lApp a)
    rw [passing_tensorMark_neg_left hD]
    exact CellsCommute.neg (k := k) (R.left_mem p.1)
  · change R.Mem (negCell p.1) (R.tensorMark (negCell R.unitMark) p.1) _
    rw [passing_tensorMark_neg_left hD]
    exact CellsCommute.neg (k := k) (R.leftInv_mem p.1)
  · change R.Mem (R.tensorMark p.1 (negCell R.unitMark)) (negCell p.1) (MD.tensorUnit.rApp a)
    rw [passing_tensorMark_neg_right hD]
    exact CellsCommute.neg (k := k) (R.right_mem p.1)
  · change R.Mem (negCell p.1) (R.tensorMark p.1 (negCell R.unitMark)) _
    rw [passing_tensorMark_neg_right hD]
    exact CellsCommute.neg (k := k) (R.rightInv_mem p.1)

/-- **The odd object with its half-braiding.** -/
def oddBraided : HalfBraided (marked μ).monoidal :=
  ⟨oddObject μ hD, Restriction.halfBraiding U.braiding (admits_oddObject μ hD)⟩

variable (hs : ∀ θ, (MD.tensorUnit.endSwap θ s s).hom = -𝟙 (s ≫ s))

include hs in
/-- A fermion commutes with the unit mark. -/
theorem mem_unitMark : (marked μ).Mem (marked μ).unitMark (marked μ).unitMark s :=
  cellsCommute_of_endSwap hs _

end FurtherProofs.EmergentFermions
