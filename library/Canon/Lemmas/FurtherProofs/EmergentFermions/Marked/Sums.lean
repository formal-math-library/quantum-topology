/-
Marked objects have direct sums.
-/
import Canon.Lemmas.Bicategory.DirectSum.Inclusion
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.CoveredCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.InvolutiveCover
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Semisimple

/-!
# Direct sums of marked objects

Let `s` be an involution of a half-braided object of a linear monoidal 2-category. A direct sum of
objects is covered by its summands, so marks of the summands give one of the sum.

## Main result

* `FurtherProofs.EmergentFermions.hasFiniteDirectSums_marked`: the marked objects of a fusion
  2-category have finite direct sums.
-/

universe w₀ w v u

open CategoryTheory Bicategory Limits HigherFusion FarTopology.Fusion
open scoped Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {k : Type w₀} [Field k]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] {X : HalfBraided MD}
  {s : X.obj ⟶ X.obj} {μ : s ≫ s ≅ 𝟙 X.obj}

/-- A direct sum of marked objects is one as soon as their objects have one. -/
theorem nonempty_markedSum (hD : MD.IsLinear k) [IsLocallyAdditive D] {J : Type} [Fintype J]
    (y : J → (marked μ).Obj) (T : FamilyDirectSum fun j => (y j).obj) :
    Nonempty (FamilyDirectSum y) := by
  classical
  let c : ObjectCover (fun j => (y j).obj) T.pt :=
    { index := J
      obj := id
      point := T.incl
      back := T.π
      sec := T.split
      ret := T.merge }
  obtain ⟨r, hr⟩ := exists_cellAt_of_cover hD c T.total (fun j => (y j).mark.1) fun i j => by
    by_cases h : i = j
    · subst h
      exact CellsCommute.of_iso (T.unit i).symm (cellsCommute_id _)
    · exact cellsCommute_of_isZero hD (T.orth h) _ _
  have hr' : IsInvolutive μ r := .of_cover hD c T.total fun j => ⟨_, (y j).mark.2, (hr j).1⟩
  let φ : (𝟙 (⟨T.pt, r, hr'⟩ : (marked μ).Obj) ⟶ 𝟙 _) →+ (𝟙 T.pt ⟶ 𝟙 T.pt) :=
    { toFun := Restriction.Cell.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact ⟨{
    pt := ⟨T.pt, r, hr'⟩
    π := fun j => ⟨T.π j, (hr j).2⟩
    incl := fun j => ⟨T.incl j, (hr j).1⟩
    unit := fun j => Restriction.iso (T.unit j)
    orth := fun h => (IsZero.iff_id_eq_zero _).2 (Restriction.Cell.ext ((T.orth h).eq_of_src _ _))
    split := fun j => ⟨T.split j⟩
    merge := fun j => ⟨T.merge j⟩
    merge_split := fun j => Restriction.Cell.ext (T.merge_split j)
    total := Restriction.Cell.ext ((map_sum φ _ _).trans T.total) }⟩

variable (μ) in
/-- **Marked objects have direct sums.** -/
theorem hasFiniteDirectSums_marked (hD : IsFusionTwoCategory k MD) :
    HasFiniteDirectSums (marked μ).Obj := by
  have := hD.isLinear.toLocallyLinear
  have := hD.isFiniteSemisimpleTwoCategory.hasFiniteDirectSums
  have hA : IsLocallyAdditive (marked μ).Obj :=
    { homBiproducts := fun X Y => (isFiniteSemisimple_marked μ hD X Y).1.toHasFiniteBiproducts
      whiskerLeft_add := fun f _ _ η θ => LocallyLinear.whiskerLeft_add (k := k) f η θ
      add_whiskerRight := fun η θ h => LocallyLinear.add_whiskerRight (k := k) η θ h }
  refine { hA with
    exists_isZero := ?_
    nonempty_binaryDirectSum := fun X Y => ?_ }
  · let X : Empty → (marked μ).Obj := nofun
    obtain ⟨T⟩ := FamilyDirectSum.exists_of_hasFiniteDirectSums D Empty fun j => (X j).obj
    obtain ⟨S⟩ := nonempty_markedSum hD.isLinear X T
    exact ⟨S.pt, (IsZero.iff_id_eq_zero _).2 S.total.symm⟩
  · let X' : Bool → (marked μ).Obj := fun j => cond j X Y
    obtain ⟨T⟩ := FamilyDirectSum.exists_of_hasFiniteDirectSums D Bool fun j => (X' j).obj
    obtain ⟨S⟩ := nonempty_markedSum hD.isLinear X' T
    exact ⟨S.binary⟩

end FurtherProofs.EmergentFermions
