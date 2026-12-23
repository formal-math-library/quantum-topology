import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.DerivedFunctors
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.RankOne
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.HypercohomologyExact
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.StackWeights
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.VerdierWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DualComplex.LowerWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MixedSheaves
import Canon.StatementNotions.WebsterWilliamson.Adic.Perverse
import Canon.StatementNotions.WebsterWilliamson.WeightsSystem

/-!
# Hypercohomology, weights and degrees of complexes of `ℓ`-adic systems and of Weil systems

A complex of `ℓ`-adic systems has the same hypercohomology as the complex of Weil systems. Its
weights and the degrees of a perverse complex carry over to the complex of Weil systems.

## Main definitions

* `FurtherNotions.WebsterWilliamson.HasPerverseDegrees`: the degrees of a perverse complex, for Weil
  systems.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_hypercohomology_iso`: the hypercohomology.
* `FurtherNotions.WebsterWilliamson.isPure_toWeilRational`: the weights.
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k]

section

variable {S : QuotientStack k} {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ}
  [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

variable (S F E) in
/-- The derived functors of the direct image to a point are those of Weil systems. -/
theorem nonempty_derivedPushforward_iso (j : ℤ) :
    Nonempty (Adic.derivedPushforward S F E j ≅
      (adicι S F E).mapDerivedPlus ⋙ Weil.derivedPushforward S F (IntegerRing E) j) := by
  let _ := HasDerivedCategory.standard (Rep.{1} (IntegerRing E) (Multiplicative ℤ))
  obtain ⟨e⟩ := nonempty_pushforward_iso (S := S) F E
  exact ⟨Functor.isoWhiskerRight e _ ≪≫ Functor.associator _ _ _⟩

variable (F E) (U V : OpenPart S) (j : ℤ)

/-- The cohomology sheaves of the restriction to a closed substack, on an open part. -/
theorem nonempty_homology_closedRestriction_iso :
    Nonempty ((Adic.closedRestriction F E U ⋙ Plus.homologyFunctor _ j ⋙ Adic.closedImage F E U ⋙
      Adic.restriction F E V) ⋙ adicι _ F E ≅ (adicι S F E).mapDerivedPlus ⋙
        Weil.closedPart F (IntegerRing E) U false ⋙ Plus.homologyFunctor _ j ⋙
          Weil.closedImage F (IntegerRing E) U ⋙ Weil.restriction F V (IntegerRing E)) := by
  obtain ⟨e⟩ := nonempty_closedRestriction_iso F E U
  let R := Weil.closedImage F (IntegerRing E) U ⋙ Weil.restriction F V (IntegerRing E)
  exact ⟨Functor.isoWhiskerLeft (Adic.closedRestriction F E U) (Functor.isoWhiskerRight
    ((closedι F E U).mapDerivedPlusHomologyIso j).symm R) ≪≫
      Functor.isoWhiskerRight (e ≪≫ Functor.isoWhiskerLeft _ (rightDerivedExactIso _).symm)
        (Plus.homologyFunctor _ j ⋙ R)⟩

/-- The cohomology sheaves of the sections with support in a closed substack, on an open part. -/
theorem nonempty_homology_closedSupport_iso :
    Nonempty ((Adic.closedSupport F E U ⋙ Plus.homologyFunctor _ j ⋙ Adic.closedImage F E U ⋙
      Adic.restriction F E V) ⋙ adicι _ F E ≅ (adicι S F E).mapDerivedPlus ⋙
        Weil.closedPart F (IntegerRing E) U true ⋙ Plus.homologyFunctor _ j ⋙
          Weil.closedImage F (IntegerRing E) U ⋙ Weil.restriction F V (IntegerRing E)) := by
  obtain ⟨e⟩ := nonempty_closedSupport_iso F E U
  let R := Weil.closedImage F (IntegerRing E) U ⋙ Weil.restriction F V (IntegerRing E)
  exact ⟨Functor.isoWhiskerLeft (Adic.closedSupport F E U) (Functor.isoWhiskerRight
    ((closedι F E U).mapDerivedPlusHomologyIso j).symm R) ≪≫
      Functor.isoWhiskerRight e (Plus.homologyFunctor _ j ⋙ R)⟩

end

/-- The degrees of a perverse complex: every irreducible closed substack, of dimension `d` in the
variety and with the inclusion `i`, has a nonempty open part where the cohomology sheaves of `i^* L`
in the degrees above `-d` are torsion, and so are those of `i^! L` in the degrees below `-d`. -/
def HasPerverseDegrees (ℓ : ℕ) {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
    [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] :
    ObjectProperty (Plus (WeilSystem S F R)) := fun L ↦
  ∀ (U : OpenPart S) (d : ℕ), Adic.IsIrreducibleComplement U → Adic.IsComplementDim U d →
    ∃ V : OpenPart S, ¬ V.1 ≤ U.1 ∧
      (∀ j > -(d : ℤ), IsTorsion ℓ ((Weil.closedPart F R U false ⋙ Plus.homologyFunctor _ j ⋙
        Weil.closedImage F R U ⋙ Weil.restriction F V R).obj L)) ∧
      ∀ j < -(d : ℤ), IsTorsion ℓ ((Weil.closedPart F R U true ⋙ Plus.homologyFunctor _ j ⋙
        Weil.closedImage F R U ⋙ Weil.restriction F V R).obj L)

variable (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
  [FiniteDimensional ℚ_[ℓ] E]

/-- The hypercohomology of a complex of `ℓ`-adic systems is that of the complex of Weil systems. -/
theorem nonempty_hypercohomology_iso (j : ℤ) : Nonempty (Adic.hypercohomology S F E j ≅
    toWeilRational S F E ⋙ Weil.hypercohomology S F E j) := by
  obtain ⟨e⟩ := nonempty_derivedPushforward_iso S F E j
  let L : (Adic.constructibleComplex S F E).FullSubcategory ⥤
    (Weil.latticeComplex S F E).FullSubcategory := toWeilLattice S F E
  exact ⟨ScalarExtension.karoubiNatIso (hypercohomologyLatticeIso S F E j ≪≫
    Functor.isoWhiskerLeft (Adic.constructibleComplex S F E).ι (Functor.isoWhiskerRight e
      (extendRep (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) (Multiplicative ℤ))) ≪≫
        Functor.isoWhiskerLeft L (Weil.hypercohomologyLatticeIso S F E j).symm ≪≫
          Functor.isoWhiskerRight (ofLatticeWeilIso S F).symm (Weil.hypercohomology S F E j))⟩

variable {S F E} {K : Adic.RationalComplex S F E}

/-- The complex of Weil systems has a lattice with a property, if the complexes of `ℓ`-adic systems
with another property have it. -/
theorem hasLattice_toWeilRational {P : ObjectProperty (Plus (Adic.ModuleSystem S F E))}
    {Q : ObjectProperty (Plus (WeilSystem S F (IntegerRing E)))}
    (h : ∀ L : (Adic.constructibleComplex S F E).FullSubcategory,
      P L.obj → Q ((adicι S F E).mapDerivedPlus.obj L.obj)) (hK : Adic.HasLattice P K) :
    Weil.HasLattice Q ((toWeilRational S F E).obj K) := by
  obtain ⟨_, ⟨L, hL, ⟨e⟩⟩, ⟨r⟩⟩ := hK
  exact ⟨_, ⟨(toWeilLattice S F E).obj L, h _ hL, ⟨(ofLatticeWeilIso S F).symm.app L ≪≫
    (toWeilRational S F E).mapIso e⟩⟩, ⟨r.map _⟩⟩

variable {v : ℤ}

/-- The complex of Weil systems has weights at most `v`, if the complex of `ℓ`-adic systems has. -/
theorem hasWeightLE_toWeilRational (h : Adic.HasWeightLE v K) :
    Weil.HasWeightLE v ((toWeilRational S F E).obj K) :=
  hasLattice_toWeilRational (fun L hL j ↦
    (hL j).of_iso (((adicι S F E).mapDerivedPlusHomologyIso j).app L.obj)) h

/-- The complex of Weil systems has weights at least `v` on the charts, if the complex of `ℓ`-adic
systems has weights at least `v`. -/
theorem hasChartWeights_toWeilRational (h : Adic.HasWeightGE v K) :
    Weil.HasLattice (Weil.HasChartWeights ℓ v) ((toWeilRational S F E).obj K) :=
  hasLattice_toWeilRational (fun L hL ↦ (Adic.hasChartWeights_iff L.property).2 hL)
    (Adic.hasWeightGE_iff.1 h)

variable [Fact S.HasSmoothSpace]

/-- The stalks of the dual of the complex of Weil systems have weights at most `-v`, if the complex
of `ℓ`-adic systems has weights at least `v`. -/
theorem hasDualWeights_toWeilRational (h : Adic.HasWeightGE v K) :
    HasDualWeights v ((toWeilRational S F E).obj K) :=
  hasDualWeights_of_hasChartWeights Fact.out (hasChartWeights_toWeilRational h)

/-- The weights of a pure complex of `ℓ`-adic systems are those of the complex of Weil systems. -/
theorem isPure_toWeilRational (h : Adic.IsPure v K) :
    (Weil.HasWeightLE v ⊓ HasDualWeights v) ((toWeilRational S F E).obj K) :=
  ⟨hasWeightLE_toWeilRational h.1, hasDualWeights_toWeilRational h.2⟩

end FurtherNotions.WebsterWilliamson
