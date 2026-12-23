/-
Involutive cells at an object with a cover.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.InvolutiveCommute
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CoveredCells

/-!
# Involutive cells at a covered object

Let `s` be an involution of an object with a half-braiding, and let `z` be an object with a cover. A
cell over `s` at `z` is involutive if the cells with which it commutes along the points of the cover
are.

## Main result

* `FurtherProofs.EmergentFermions.IsInvolutive.of_cover`
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {k : Type w₀} [Field k]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] {a : D}
  {h : BraidFamily MD.toTensorAssociator a} {n : FamilySquares MD.toTensorAssociator h}
  {s : a ⟶ a} {μ : s ≫ s ≅ 𝟙 a}

/-- **A cell at an object with a cover is involutive** if it commutes with the points of the cover
to involutive cells. -/
theorem IsInvolutive.of_cover (hD : MD.IsLinear k) {ι : Type*} {R : ι → D} {z : D}
    (c : ObjectCover R z) (hc : ∑ i, c.part i = 𝟙 (𝟙 z)) {r : CellAt h h s z}
    (hr : ∀ i, ∃ q : CellAt h h s (R (c.obj i)), IsInvolutive μ q ∧
      CellsCommute n n (c.point i) q r) : IsInvolutive μ r := by
  have := hD.toLocallyLinear
  refine c.hom_ext k (F := tensorLeftBy MD.toTensorAssociator a)
    (ObjectCover.Splits.tensorLeftBy hD hc a) fun i => ?_
  obtain ⟨q, hq, H⟩ := hr i
  have h₁ := (squareComm_compCellAt H H).comp
    ((tensorInterchange_squareComm' (c.point i) μ.hom).whiskerLeft (n (c.point i)))
  have h₂ := ((tensorInterchange_squareComm (c.point i) μ.hom).whiskerRight
    (n (c.point i))).comp (cellNatural_idCell n (c.point i))
  rw [IsInvolutive] at hq
  refine (cancel_mono (pasteNat (n (c.point i)) (MD.tensorInterchange (c.point i) (𝟙 a))).hom).1 ?_
  exact h₂.trans ((congrArg (fun t => _ ≫ t ▷ _) hq).trans h₁.symm)

end FurtherProofs.EmergentFermions
