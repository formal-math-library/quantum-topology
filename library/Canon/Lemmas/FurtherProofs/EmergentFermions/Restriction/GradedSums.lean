/-
Direct sums of graded objects.
-/
import Canon.Lemmas.Bicategory.DirectSum.Inclusion
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.GradedLinear

/-!
# Direct sums of graded objects

The direct sum of graded objects of a fusion 2-category is covered by the labelled points of the
summands. So the graded objects have finite direct sums.

* `FurtherProofs.EmergentFermions.GradedMark.sum`: the cover of a direct sum.
* `FurtherProofs.EmergentFermions.gradedSum`: the direct sum.
* `FurtherProofs.EmergentFermions.hasFiniteDirectSums_graded`: there are finite direct sums.
-/

universe w₀ w w₁ v u

open CategoryTheory Bicategory Limits

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w₁, v} M] {MC : MonoidalBicategory M}
  [∀ a b : M, Preadditive (a ⟶ b)] {K : Type w} [Monoid K]

namespace GradedMark

variable {R : StepRelation (EndMonoidal MC.tensorUnit.unit) K} [R.IsAdditive]

/-- A zero object is a step between any labels. -/
theorem isStep_of_isZero {k l : K} {p : EndMonoidal MC.tensorUnit.unit} (hp : IsZero p) :
    R.IsStep k l p :=
  StepRelation.IsAdditive.of_sum (J := Empty) (Y := nofun) nofun nofun (hp.eq_of_src _ _) nofun

variable [IsLocallyAdditive M] {J : Type} [Fintype J] {x : J → M}

/-- The cover of a direct sum. -/
def sum (s : ∀ j, GradedMark R (x j)) (T : FamilyDirectSum x) : GradedMark R T.pt where
  index := Σ j, (s j).index
  label i := (s i.1).label i.2
  point i := (s i.1).point i.2 ≫ T.incl i.1
  back i := T.π i.1 ≫ (s i.1).back i.2
  isStep := by
    rintro ⟨a, i⟩ ⟨b, j⟩
    by_cases h : a = b
    · subst h
      exact isStep_of_homMk_eq ((s a).isStep i j) (Ho.homMk_congr (α_ _ _ _ ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (T.unit a) _ ≪≫ λ_ _)))
    · exact isStep_of_isZero ((isZero_comp_of_right _ (isZero_comp_of_left (T.orth h) _)).of_iso
        (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm))
  exists_adjunctions := by
    choose adj σ hσ using fun j => (s j).exists_adjunctions
    choose adj' σ' hσ' using T.exists_adjunction
    choose adj₂ σ₂ hσ₂ using fun j =>
      Bicategory.exists_adjunctions_comp (adj j) (hσ j) (adj' j) (σ' j)
    refine ⟨fun i => adj₂ i.1 i.2, fun i => σ₂ i.1 i.2, ?_⟩
    rw [Fintype.sum_sigma]
    exact (Finset.sum_congr rfl fun j _ => (hσ₂ j).trans (hσ' j)).trans T.total

end GradedMark

section Sum

variable {R : StepRelation (EndMonoidal MC.tensorUnit.unit) K} [R.IsAdditive]
  {k : Type w₀} [Field k] [∀ a b : M, Linear k (a ⟶ b)] (hC : MC.IsLinear k)
  [IsLocallyAdditive M] {J : Type} [Fintype J]

/-- The direct sum of graded objects. -/
def gradedSum (X : J → (graded R hC).Obj) (T : FamilyDirectSum fun j => (X j).obj) :
    FamilyDirectSum X where
  pt := ⟨T.pt, .sum (fun j => (X j).mark) T⟩
  π j := ⟨T.π j, fun i l => (GradedMark.sum (fun j => (X j).mark) T).isStep i ⟨j, l⟩⟩
  incl j := ⟨T.incl j, fun i l => GradedMark.isStep_of_homMk_eq
    ((GradedMark.sum (fun j => (X j).mark) T).isStep ⟨j, i⟩ l) (Ho.homMk_congr (α_ _ _ _).symm)⟩
  unit j := Restriction.iso (T.unit j)
  orth h := (IsZero.iff_id_eq_zero _).2 (Restriction.Cell.ext ((T.orth h).eq_of_src _ _))
  split j := ⟨T.split j⟩
  merge j := ⟨T.merge j⟩
  merge_split j := Restriction.Cell.ext (T.merge_split j)
  total := by
    let Y : (graded R hC).Obj := ⟨T.pt, .sum (fun j => (X j).mark) T⟩
    let φ : (𝟙 Y ⟶ 𝟙 Y) →+ (𝟙 T.pt ⟶ 𝟙 T.pt) :=
      { toFun := Restriction.Cell.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact Restriction.Cell.ext ((map_sum φ _ _).trans T.total)

end Sum

variable (R : StepRelation (EndMonoidal MC.tensorUnit.unit) K) [R.IsAdditive]
  {k : Type w₀} [Field k] [∀ a b : M, Linear k (a ⟶ b)] (hC : IsFusionTwoCategory k MC)

/-- **Graded objects have direct sums.** -/
theorem hasFiniteDirectSums_graded : HasFiniteDirectSums (graded R hC.isLinear).Obj := by
  have := hC.isLinear.toLocallyLinear
  have := hC.isFiniteSemisimpleTwoCategory.hasFiniteDirectSums
  have hA : IsLocallyAdditive (graded R hC.isLinear).Obj :=
    { homBiproducts := fun X Y => (isFiniteSemisimple_graded R hC X Y).1.toHasFiniteBiproducts
      whiskerLeft_add := fun f _ _ η θ => LocallyLinear.whiskerLeft_add (k := k) f η θ
      add_whiskerRight := fun η θ h => LocallyLinear.add_whiskerRight (k := k) η θ h }
  refine { hA with
    exists_isZero := ?_
    nonempty_binaryDirectSum := fun X Y => ?_ }
  · let X : Empty → (graded R hC.isLinear).Obj := nofun
    obtain ⟨T⟩ := FamilyDirectSum.exists_of_hasFiniteDirectSums M Empty fun j => (X j).obj
    exact ⟨(gradedSum hC.isLinear X T).pt,
      (IsZero.iff_id_eq_zero _).2 (gradedSum hC.isLinear X T).total.symm⟩
  · let X' : Bool → (graded R hC.isLinear).Obj := fun j => cond j X Y
    obtain ⟨T⟩ := FamilyDirectSum.exists_of_hasFiniteDirectSums M Bool fun j => (X' j).obj
    exact ⟨(gradedSum hC.isLinear X' T).binary⟩

end FurtherProofs.EmergentFermions
