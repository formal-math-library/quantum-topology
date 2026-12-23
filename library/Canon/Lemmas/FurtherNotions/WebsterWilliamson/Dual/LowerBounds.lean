import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.Cross
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.DualRetracts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.OneEmbedding
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.VerdierWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DualComplex.LowerWeights

/-!
# Lower bounds for the weights of a lattice

A complex with coefficients in the algebraic closure has weights at least `v`, if one of its
lattices has. Any lattice will do. On a closed subscheme of a smooth affine scheme, the dual for this
embedding decides. The constant sheaf on the union of two lines shows that the bounds are finer on a
singular scheme than on a smooth one.

## Main results

* `WebsterWilliamson.Adic.hasWeightGE_ofLattice_iff`: the bounds do not depend on the lattice.
* `WebsterWilliamson.Adic.hasWeightGE_ofLattice_iff_identityPoint`: one embedding decides.
* `WebsterWilliamson.Adic.hasWeightGE_rankOneSheaf_axes_iff`: the union of two lines.
-/

open CategoryTheory DerivedCategory Limits MvPolynomial Opposite
open FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson

namespace WebsterWilliamson.Adic

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] {v : ℤ}

section

variable {S : QuotientStack k} [S.IsAlgebraic]

/-- The lower bounds for the weights of a complex do not depend on the lattice. -/
theorem hasWeightGE_ofLattice_iff {L : (constructibleComplex S F E).FullSubcategory} :
    HasWeightGE v ((ofLattice S F E).obj L) ↔
      ∀ (B : Type) [CommRing B] [Algebra k B] [Algebra.Smooth k B] (I : Ideal B)
        (x : S.Points (B ⧸ I)) (hx : IsSmooth x) (j : ℤ),
          HasPointwiseWeights ((verdierDual F E hx j).obj (op L.obj)) (Set.Iic (-v + j)) :=
  hasWeightGE_iff.trans ⟨fun ⟨_, ⟨_, hX, ⟨e⟩⟩, ⟨r⟩⟩ B _ _ _ I x hx j ↦
    hasPointwiseWeights_verdierDual_of_retract (r.trans (.ofIso e.symm)) (hX B I x hx j)
      Set.nonempty_Iic, fun h ↦ ⟨_, ⟨L, h, ⟨.refl _⟩⟩, ⟨.refl _⟩⟩⟩

/-- The lower bounds are those of the complex of Weil systems. -/
theorem hasWeightGE_ofLattice_iff_hasChartWeights
    {L : (constructibleComplex S F E).FullSubcategory} :
    HasWeightGE v ((ofLattice S F E).obj L) ↔
      Weil.HasChartWeights ℓ v ((adicι S F E).mapDerivedPlus.obj L.obj) :=
  hasWeightGE_ofLattice_iff.trans (hasChartWeights_iff L.property).symm

end

/-- On a closed subscheme of a smooth affine scheme, the Verdier dual for this embedding decides on
the lower bounds for the weights. -/
theorem hasWeightGE_ofLattice_iff_identityPoint {B : Type} [CommRing B] [Algebra k B]
    [Algebra.Smooth k B] {I : Ideal B}
    {L : (constructibleComplex (affineStack k (B ⧸ I)) F E).FullSubcategory} :
    HasWeightGE v ((ofLattice _ F E).obj L) ↔ ∀ j, HasPointwiseWeights
      ((verdierDual F E isSmooth_identityPoint j).obj (op L.obj)) (Set.Iic (-v + j)) := by
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ (IntegerRing E)
  rw [hasWeightGE_ofLattice_iff_hasChartWeights, RefinedNotions.hasChartWeights_iff_identityPoint
    (cohomologyProperty_cartesianSystem (latticeComplex_mapDerivedPlus _ F E L))]
  exact forall_congr' fun j ↦
    (hasPointwiseWeights_verdierDual_iff isSmooth_identityPoint L.property Set.nonempty_Iic).symm

/-- The constant sheaf of rank one and weight `w` on the union of two lines has weights at least
`w - 1` only, for the lines meet in a point. -/
theorem hasWeightGE_rankOneSheaf_axes_iff {u : (IntegerRing E)ˣ} {w : ℤ}
    (hu : IsWeilNumber (Nat.card k) w
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u)) :
    HasWeightGE v (rankOneSheaf (affineStack k (MvPolynomial (Fin 2) k ⧸ axesIdeal k)) F u) ↔
      v ≤ w - 1 := by
  rw [← hasChartWeights_axes_iff (F := F) hu]
  exact hasWeightGE_ofLattice_iff_hasChartWeights.trans ((Weil.HasChartWeights ℓ v).prop_iff_of_iso
    ((singlePlusIso (adicι _ F E)).app (rankOneSystem _ F u) ≪≫
      (Plus.singleFunctor _ 0).mapIso (toSystemConstantIso _).symm ≪≫
        ((singlePlusIso (toSystem _ F (IntegerRing E))).app _).symm))

end WebsterWilliamson.Adic
