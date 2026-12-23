import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.TwistSupport
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.WeilConditions

/-!
# The weights of shifts and half twists

A shift by `d` adds `d` to the weights of a complex, and the half twist by `d` subtracts `d`.

## Main results

* `WebsterWilliamson.Adic.hasWeight_shift`, `WebsterWilliamson.Adic.hasWeight_halfTwist`
-/

open CategoryTheory DerivedCategory FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson

namespace WebsterWilliamson.Adic

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {K : RationalComplex S F E} {v : ℤ}

/-- A complex with a lattice that has the property `P`. -/
theorem hasLattice_iff {P : ObjectProperty (Plus (ModuleSystem S F E))} :
    HasLattice P K ↔ ∃ X : (constructibleComplex S F E).FullSubcategory,
      P X.obj ∧ Nonempty (Retract K ((ofLattice S F E).obj X)) :=
  ⟨fun ⟨_, ⟨X, hX, ⟨e⟩⟩, ⟨r⟩⟩ ↦ ⟨X, hX, ⟨r.trans (.ofIso e.symm)⟩⟩,
    fun ⟨_, hX, ⟨r⟩⟩ ↦ ⟨_, ObjectProperty.prop_map_obj _ _ hX, ⟨r⟩⟩⟩

/-- A shift adds to the weights. -/
theorem hasWeight_shift (d : ℤ) : (HasWeightLE v K → HasWeightLE (v + d) (K⟦d⟧)) ∧
    (HasWeightGE v K → HasWeightGE (v + d) (K⟦d⟧)) := by
  rw [hasWeightGE_iff, hasWeightGE_iff]
  constructor <;> intro h <;> obtain ⟨X, hX, ⟨r⟩⟩ := hasLattice_iff.1 h <;>
    refine hasLattice_iff.2 ⟨X⟦d⟧, ?_, ⟨(r.map (shiftFunctor _ d)).trans
      (.ofIso (((ofLattice S F E).commShiftIso d).symm.app X))⟩⟩ <;>
    let i := ((constructibleComplex S F E).ι.commShiftIso d).app X
  · exact fun j ↦ ((add_assoc v d j).symm ▸ hX (d + j)).of_iso ((adicι S F E).mapIso
      ((Plus.homologyFunctor _ j).mapIso i ≪≫ (homologyShiftIso _ d j).app X.obj))
  · exact (hasChartWeights_iff (X⟦d⟧).property).1 (ObjectProperty.prop_of_iso _
      ((adicι S F E).mapDerivedPlus.mapIso i ≪≫
        ((adicι S F E).mapDerivedPlus.commShiftIso d).app X.obj).symm
          (((hasChartWeights_iff X.property).2 hX).shift d))

/-- A half Tate twist lowers the weights. -/
theorem hasWeight_halfTwist (r : SquareRoot E k) (d : ℤ) :
    (HasWeightLE v K → HasWeightLE (v - d) ((halfTwist S F r d).obj K)) ∧
      (HasWeightGE v K → HasWeightGE (v - d) ((halfTwist S F r d).obj K)) := by
  rw [hasWeightGE_iff, hasWeightGE_iff]
  constructor <;> intro h <;> obtain ⟨X, hX, ⟨t⟩⟩ := hasLattice_iff.1 h <;>
    refine hasLattice_iff.2 ⟨(latticeTwist S F r d).obj X, ?_, ⟨(t.map _).trans
      (.ofIso ((ofLatticeTwistIso S F r d).app X))⟩⟩
  · exact fun j ↦ HasPointwiseWeights.of_iso
      ((hX j).unitTwist r.2 (d := -d) fun u (hu : u ≤ v + j) ↦ Set.mem_Iic.2 (by lia))
        ((adicι S F E).mapIso (((sheafTwist S F r d).mapDerivedPlusHomologyIso j).app X.obj))
  · let e := ((sheafTwist S F r d).mapDerivedPlusComp (adicι S F E)).symm ≪≫
      (adicι S F E).mapDerivedPlusComp (Weil.unitTwist S F (r.1 ^ (-d)))
    exact (hasChartWeights_iff ((latticeTwist S F r d).obj X).property).1
      (ObjectProperty.prop_of_iso _ (e.symm.app X.obj)
        (((hasChartWeights_iff X.property).2 hX).twist r.2 d))

end WebsterWilliamson.Adic
