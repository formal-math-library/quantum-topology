/-
Cells of half-braidings lie over given ones if they do at objects that cover.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CellsOver

/-!
# Cells over cells, from objects that cover

Let `H` be a monoidal homomorphism that is an equivalence on every category of 1-cells, and let the
objects of the target be covered by a family of objects. Then natural cells of half-braidings lie
over natural cells along `H` if they do so at the objects of the family.

## Main results

* `FurtherProofs.EmergentFermions.cellAt_ext_of_cover`: cells at an object that commute with the
  points of a cover, and the same cells there, are equal.
* `FurtherProofs.EmergentFermions.cellsOver_of_cover`
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData

namespace FurtherProofs.EmergentFermions

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {MD : MonoidalBicategory D}
  [∀ a b : D, Preadditive (a ⟶ b)] (k : Type w) [Field k] [∀ a b : D, Linear k (a ⟶ b)]

/-- Cells at an object are equal if they commute with the points of a cover and the same cells. -/
theorem cellAt_ext_of_cover (hD : MD.IsLinear k) {ι : Type*} {R : ι → D} {z : D}
    {c : ObjectCover R z} (hc : ∑ i, c.part i = 𝟙 (𝟙 z)) {a a' : D}
    {h : BraidFamily MD.toTensorAssociator a} {h' : BraidFamily MD.toTensorAssociator a'}
    {n : FamilySquares MD.toTensorAssociator h} {n' : FamilySquares MD.toTensorAssociator h'}
    {f : a ⟶ a'} {γ γ' : CellAt h h' f z} (H : ∀ i, ∃ q : CellAt h h' f (R (c.obj i)),
      CellsCommute n n' (c.point i) q γ ∧ CellsCommute n n' (c.point i) q γ') : γ = γ' := by
  have := hD.toLocallyLinear
  refine Iso.ext <| c.hom_ext (F := tensorLeftBy MD.toTensorAssociator a) k
    (ObjectCover.Splits.tensorLeftBy hD hc a) fun i => ?_
  obtain ⟨q, h₁, h₂⟩ := H i
  exact (cancel_mono (pasteNat (n (c.point i)) (MD.tensorInterchange (c.point i) f)).hom).1
    (h₁.trans h₂.symm)

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {MB : MonoidalBicategory B}
  {H : MonoidalHomomorphismData MB.tensorUnit MD.tensorUnit}
  [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
  {P P' : D} {X X' : B} {e : P ⟶ H.obj X} {e' : P' ⟶ H.obj X'}
  {hA : BraidFamily MB.toTensorAssociator X} {hP : BraidFamily MD.toTensorAssociator P}
  {hA' : BraidFamily MB.toTensorAssociator X'} {hP' : BraidFamily MD.toTensorAssociator P'}
  {sq : BraidSquares H e hA hP} {sq' : BraidSquares H e' hA' hP'} {f : P ⟶ P'} {p : X ⟶ X'}
  {nf : f ≫ e' ≅ e ≫ H.map p}

/-- **Cells over cells, from objects that cover.** -/
theorem cellsOver_of_cover (hD : MD.IsLinear k) {ι : Type*} {R : ι → D}
    (hR : ∀ z : D, ∃ c : ObjectCover R z, ∑ i, c.part i = 𝟙 (𝟙 z))
    (he' : Bicategory.IsEquivalence e') {nA : FamilySquares MB.toTensorAssociator hA}
    {nA' : FamilySquares MB.toTensorAssociator hA'} {nP : FamilySquares MD.toTensorAssociator hP}
    {nP' : FamilySquares MD.toTensorAssociator hP'} (hn : SquaresNatural sq nA nP)
    (hn' : SquaresNatural sq' nA' nP') {γ : CellOver MB.toTensorAssociator hA hA' p}
    {δ : CellOver MD.toTensorAssociator hP hP' f} (hγ : CellNatural nA nA' γ)
    (hδ : CellNatural nP nP' δ) {r : ι → B} {j : ∀ c, R c ⟶ H.obj (r c)}
    (hj : ∀ c, Bicategory.IsEquivalence (j c))
    (h : ∀ c, CellAtOver sq sq' nf (j c) (δ (R c)) (γ (r c))) : CellsOver sq sq' nf γ δ := by
  intro z x i hi
  obtain ⟨c, hc⟩ := hR z
  obtain ⟨ε, hε⟩ := exists_cellAtOver sq sq' nf he' hi (γ x)
  have e : δ z = ε := cellAt_ext_of_cover k hD hc fun t => by
    obtain ⟨g, ⟨n⟩⟩ := H.toPseudofunctor.exists_over (hj (c.obj t)) (c.point t) i
    exact ⟨δ _, hδ _, (h _).cellsCommute he' hn hn' (hj _) hi n hε (hγ g)⟩
  exact e ▸ hε

end FurtherProofs.EmergentFermions
