import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ClosedConstants
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.StratumSheaf
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ConstantWeights
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.VerdierWeights

/-!
# The weights of shifted constant `ℓ`-adic sheaves on closed substacks

## Main results

* `FurtherNotions.WebsterWilliamson.hasPointwiseWeights_closedConstant`: the cohomology sheaves.
* `FurtherNotions.WebsterWilliamson.hasChartWeights_closedConstant`: the dual.
-/

open CategoryTheory DerivedCategory Opposite WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {u : (IntegerRing E)ˣ}

variable (F u) in
/-- The complex of Weil systems of a shifted constant sheaf. -/
theorem nonempty_closedConstant_iso (Z : Set (SemiInvariant S)) (d : ℤ) :
    Nonempty ((adicι S F E).mapDerivedPlus.obj ((⟨_, constructibleComplex_constant u Z⟩ :
        (Adic.constructibleComplex S F E).FullSubcategory)⟦d⟧).obj ≅
      (toSystem S F _).mapDerivedPlus.obj (((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) Z))⟦d⟧)) := by
  let K : (Adic.constructibleComplex S F E).FullSubcategory :=
    ⟨_, constructibleComplex_constant u Z⟩
  obtain ⟨e⟩ := Adic.nonempty_singleFunctor_iso (F := F) (V := closedConstant F u Z) (Iso.refl _)
  exact ⟨(adicι S F E).mapDerivedPlus.mapIso
    (((Adic.constructibleComplex S F E).ι.commShiftIso d).app K) ≪≫
      ((adicι S F E).mapDerivedPlus.commShiftIso d).app _ ≪≫ (shiftFunctor _ d).mapIso e ≪≫
        ((toSystem S F _).mapDerivedPlus.commShiftIso d).symm.app _⟩

variable {Z : Set (SemiInvariant S)} {v : ℤ} (hu : IsWeilNumber (Nat.card k) v
  (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u)) (d : ℤ)

include hu

/-- The weights of the cohomology sheaves of a shifted constant sheaf. -/
theorem hasPointwiseWeights_closedConstant (hZ : Z.Finite) {j : ℤ} {A : Set ℤ}
    (hA : j = -d → v ∈ A) :
    HasPointwiseWeights ((Plus.homologyFunctor _ j).obj ((⟨_, constructibleComplex_constant u Z⟩ :
      (Adic.constructibleComplex S F E).FullSubcategory)⟦d⟧).obj).obj A := by
  obtain ⟨e⟩ := nonempty_closedConstant_iso F u Z d
  refine HasPointwiseWeights.of_iso ?_ (((adicι S F E).mapDerivedPlusHomologyIso j).symm.app _ ≪≫
    (Plus.homologyFunctor _ j).mapIso e)
  obtain rfl | hj := eq_or_ne j (-d)
  · exact (hasStalkWeights_constant hZ hu d (-d)).hasPointwiseWeights (by simpa using hA rfl)
  · exact hasPointwiseWeights_of_isZero (isZero_homology ⟨mapDerivedPlusSingleShiftIso _ _ d⟩ hj) A

/-- A shifted constant sheaf on a smooth closed substack has a lower bound for its weights. -/
theorem hasChartWeights_closedConstant (hZ : HasSmoothZeros Z) :
    Weil.HasChartWeights ℓ (v + d) ((adicι S F E).mapDerivedPlus.obj
      ((⟨_, constructibleComplex_constant u Z⟩ :
        (Adic.constructibleComplex S F E).FullSubcategory)⟦d⟧).obj) := by
  obtain ⟨e⟩ := nonempty_closedConstant_iso F u Z d
  exact (Weil.HasChartWeights ℓ (v + d)).prop_of_iso (e ≪≫
    ((toSystem S F _).mapDerivedPlus.commShiftIso d).app _).symm
      ((hasChartWeights_constant hZ hu).shift d)

end FurtherNotions.WebsterWilliamson
