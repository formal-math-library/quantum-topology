/-
Cells over a 1-morphism between half-braided objects at an object with a cover.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CoveredCells

/-!
# Cells at a covered object

Let `X` and `X'` be half-braided objects of a linear monoidal 2-category, and let `z` be covered by
some objects. Cells over a 1-morphism `X ⟶ X'` at these objects give one at `z` if they commute with
the 1-morphisms between them through `z`.

* `FurtherProofs.EmergentFermions.exists_cellAt_of_cover`: the cell at `z`.
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion Limits
open scoped Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {k : Type w₀} [Field k]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]

/-- Cells at the objects of a cover of `z` that commute with the 1-morphisms between them through
`z` give one at `z`. -/
theorem exists_cellAt_of_cover (hD : MD.IsLinear k) {X X' : HalfBraided MD} {s : X.obj ⟶ X'.obj}
    {ι : Type*} {R : ι → D} {z : D} (c : ObjectCover R z) (hc : ∑ i, c.part i = 𝟙 (𝟙 z))
    (q : ∀ i : c.index, CellAt X.braiding.app X'.braiding.app s (R (c.obj i)))
    (hq : ∀ i j, CellsCommute X.braiding.squares X'.braiding.squares (c.point i ≫ c.back j) (q i)
      (q j)) :
    ∃ r : CellAt X.braiding.app X'.braiding.app s z, ∀ i,
      CellsCommute X.braiding.squares X'.braiding.squares (c.point i) (q i) r ∧
        CellsCommute X.braiding.squares X'.braiding.squares (c.back i) r (q i) := by
  have := hD.toLocallyLinear
  let c' : ObjectCover (fun i : c.index => R (c.obj i)) z := { c with obj := id }
  have hc' : c'.Splits (tensorLeftBy MD.toTensorAssociator X.obj) :=
    ObjectCover.Splits.tensorLeftBy hD hc X.obj
  obtain ⟨r, hr⟩ := exists_iso_of_points k c' hc'
    (θ := tensorEndLeft (MC := MD) s ≫ X'.braiding.braid)
    (θ' := X.braiding.braid ≫ tensorEndRight (MC := MD) s) q
    fun i j => (cellsCommute_iff_naturality _ _ _).1 (hq i j)
  have h (i : c.index) := hr (c.point i) fun j => (cellsCommute_iff_naturality _ _ _).1 (hq i j)
  exact ⟨r, fun i => ⟨(cellsCommute_iff_naturality _ _ _).2 (h i),
    (cellsCommute_iff_naturality _ _ _).2 (commutes_of_points k c' hc' _ h fun j =>
      (cellsCommute_iff_naturality _ _ _).1 (hq j i))⟩⟩

/-- A zero 1-morphism commutes with all cells. -/
theorem cellsCommute_of_isZero (hD : MD.IsLinear k) {X X' : HalfBraided MD} {s : X.obj ⟶ X'.obj}
    {y z : D} {f : y ⟶ z} (hf : IsZero f) (γ : CellAt X.braiding.app X'.braiding.app s y)
    (δ : CellAt X.braiding.app X'.braiding.app s z) :
    CellsCommute X.braiding.squares X'.braiding.squares f γ δ :=
  (isZero_tensorHom_comp hD hf _ _).eq_of_src _ _

end FurtherProofs.EmergentFermions
