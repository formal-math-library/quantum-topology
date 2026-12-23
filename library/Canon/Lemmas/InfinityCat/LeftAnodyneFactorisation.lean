import Canon.Lemmas.InfinityCat.LeftAnodyne
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# Left anodyne maps by the small object argument

The left horn inclusions form a small class of maps with finitely presentable sources. So the left
anodyne maps are monomorphisms, and every map factors as a left anodyne map followed by a left
fibration.

## Main results

* `SSet.leftAnodyne_le_monomorphisms`.
* `SSet.exists_leftAnodyne_comp_leftFibration`.
-/

universe u

open CategoryTheory Simplicial Limits Opposite MorphismProperty

namespace SSet

/-- The left horn inclusions as one family. -/
theorem leftHornInclusions_eq_ofHoms : leftHornInclusions.{u} = MorphismProperty.ofHoms
    fun i : Σ n : ℕ, {i : Fin (n + 2) // i < Fin.last (n + 1)} =>
      (Λ[i.1 + 1, i.2.1] : (Δ[i.1 + 1] : SSet.{u}).Subcomplex).ι := by
  refine le_antisymm ?_ ?_
  · rintro _ _ _ ⟨i, hi⟩
    rename_i n
    exact MorphismProperty.ofHoms.mk
      (ι := Σ n : ℕ, {i : Fin (n + 2) // i < Fin.last (n + 1)}) ⟨n, i, hi⟩
  · rintro _ _ _ ⟨⟨n, i, hi⟩⟩
    exact .intro i hi

attribute [local instance] Cardinal.fact_isRegular_aleph0
  Cardinal.orderBotAleph0OrdToType

instance isSmall_leftHornInclusions : MorphismProperty.IsSmall.{u} leftHornInclusions.{u} := by
  rw [leftHornInclusions_eq_ofHoms]
  exact isSmall_ofHoms ..

instance isCardinalForSmallObjectArgument_leftHornInclusions :
    IsCardinalForSmallObjectArgument leftHornInclusions.{u} Cardinal.aleph0.{u} where
  preservesColimit {A B X Y} i hi f hf := by
    have : IsFinitelyPresentable.{u} A := by
      cases hi
      infer_instance
    infer_instance

instance hasSmallObjectArgument_leftHornInclusions :
    HasSmallObjectArgument.{u} leftHornInclusions.{u} :=
  ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

/-- A left anodyne map is a monomorphism. -/
theorem leftAnodyne_le_monomorphisms : leftAnodyne.{u} ≤ monomorphisms SSet.{u} := by
  rw [leftAnodyne, leftFibrations,
    SmallObject.llp_rlp_of_isCardinalForSmallObjectArgument_aleph0]
  refine (retracts_monotone ?_).trans (retracts_le _)
  have h : (coproducts.{u} leftHornInclusions.{u}).pushouts ≤ monomorphisms SSet.{u} := by
    rw [pushouts_le_iff, coproducts_le_iff]
    rintro _ _ _ ⟨i, hi⟩
    exact inferInstanceAs (Mono _)
  exact (transfiniteCompositionsOfShape_monotone ℕ h).trans
    (transfiniteCompositionsOfShape_le _ _)

/-- Every map is a left anodyne monomorphism followed by a left fibration. -/
theorem exists_leftAnodyne_comp_leftFibration {X Y : SSet.{u}} (f : X ⟶ Y) :
    ∃ (Z : SSet.{u}) (i : X ⟶ Z) (p : Z ⟶ Y),
      Mono i ∧ leftAnodyne i ∧ leftFibrations p ∧ i ≫ p = f := by
  let d := factorizationData leftHornInclusions.{u}.rlp.llp leftHornInclusions.{u}.rlp f
  exact ⟨d.Z, d.i, d.p, leftAnodyne_le_monomorphisms _ d.hi, d.hi, d.hp, d.fac⟩

end SSet
