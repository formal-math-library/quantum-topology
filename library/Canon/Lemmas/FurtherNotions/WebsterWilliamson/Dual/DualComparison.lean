import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.RankOneSystem
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.AdicChartExact
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ExtComparison
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.IsogenyWeights
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.UniformMaps
import Canon.StatementNotions.WebsterWilliamson.Adic.VerdierDual

/-!
# The Verdier dual for two rings of coefficients

The Verdier dual of a complex of `ℓ`-adic sheaves is taken over the rings `O / ℓ ^ m`. The dual of
the complex of Weil systems is taken over `O`. Up to a power of `ℓ` they are the same for
constructible complexes, so they have the same weights.

## Main results

* `WebsterWilliamson.Adic.exists_isogenies_verdierDual`: the Verdier dual on a chart.
* `WebsterWilliamson.Adic.hasPointwiseWeights_verdierDual_iff`: its weights.
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.WebsterWilliamson

namespace WebsterWilliamson.Adic

open QuotientStack FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} {j : ℤ} {U : Set ℤ}

/-- If one power of `ℓ` kills the kernels and the cokernels on the maps over all charts, then there
is an isogeny between the sheaves `Ext^j` over the rings `O / ℓ ^ m` and over `O`. -/
theorem exists_isogenies_extSystem {K L : Plus (ModuleSystem S F E)} {r : ℕ}
    (h : ∀ X : Chart S F,
      (∀ f : ((chartRestriction S F E).obj X).mapDerivedPlus.obj K ⟶ L⟦j⟧,
        (adicι S F E).mapDerivedPlus.map f = 0 → ℓ ^ r • f = 0) ∧
      ∀ g : (adicι S F E).mapDerivedPlus.obj (((chartRestriction S F E).obj
        X).mapDerivedPlus.obj K) ⟶ (adicι S F E).mapDerivedPlus.obj (L⟦j⟧),
          ∃ f, (adicι S F E).mapDerivedPlus.map f = ℓ ^ r • g) :
    ∃ φ : ((extSystem S F E j).obj (op K)).obj L ⟶ ((Weil.extSystem S F _ j).obj
      (op ((adicι S F E).mapDerivedPlus.obj K))).obj ((adicι S F E).mapDerivedPlus.obj L),
        MorphismProperty.isogenies _ ℓ φ := by
  obtain ⟨P, Q, φ, ⟨a⟩, ⟨b⟩, hφ⟩ := exists_presheaf_map_of_smul h
  exact exists_isogenies_of_iso ⟨_, isogenies_map (presheafToSheaf _ _ ⋙ toSystem S F _)
    (isogenies_of_forall (fun X ↦ (hφ X).1) fun X ↦ (hφ X).2)⟩ a.symm b.symm

variable [FiniteDimensional ℚ_[ℓ] E]

theorem isConstructible_constantSheaf :
    Weil.IsConstructible ℓ (constantSheaf S F E).obj.obj.a :=
  Weil.isConstructible_comp_constantSheaf S F (finite_quotient_span_pow ℓ (IntegerRing E))
    (fun m ↦ (surjective_quotients ℓ m.le_succ).1) fun m ↦ (surjective_quotients ℓ m.le_succ).2

variable [S.IsAlgebraic] [NeZero (ℓ : k)] {B : Type} [CommRing B] [Algebra k B] {I : Ideal B}
  {x : S.Points (B ⧸ I)} (hx : IsSmooth x)

/-- For a constructible complex, there is an isogeny between the cohomology sheaves of the Verdier
dual over the rings `O / ℓ ^ m` and over `O`. -/
theorem exists_isogenies_verdierDual {L : Plus (ModuleSystem S F E)}
    (hL : constructibleComplex S F E L) (j : ℤ) :
    ∃ φ : (verdierDual F E hx j).obj (op L) ⟶
      (Weil.dualHomology (affineStack k B) F (IntegerRing E) ℓ j).obj
        (op ((Weil.chartImage F hx _).mapDerivedPlus.obj ((adicι S F E).mapDerivedPlus.obj L))),
      MorphismProperty.isogenies _ ℓ φ := by
  obtain ⟨r, hr⟩ := exists_pow_smul_of_constructibleComplex (chartImage F E hx) hL
    isConstructible_constantSheaf
  let a := (((chartImage F E hx).mapDerivedPlusComp (adicι (affineStack k B) F E)).symm ≪≫
    (adicι S F E).mapDerivedPlusComp (Weil.chartImage F hx (IntegerRing E))).app L
  let b := (singlePlusIso (adicι (affineStack k B) F E)).app (constantSheaf (affineStack k B) F E)
  let c := ((extSystem (affineStack k B) F E j).mapIso
    ((rightDerivedExactIso (chartImage F E hx)).app L).op).app ((Plus.singleFunctor _ 0).obj
      (constantSheaf (affineStack k B) F E))
  let d := ((Weil.extSystem (affineStack k B) F (IntegerRing E) j).mapIso a.symm.op).app
    ((adicι (affineStack k B) F E).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj
      (constantSheaf (affineStack k B) F E))) ≪≫
        ((Weil.extSystem (affineStack k B) F (IntegerRing E) j).obj _).mapIso b
  exact exists_isogenies_of_iso (exists_isogenies_extSystem fun X ↦ hr X j) c d

/-- The Verdier dual of a constructible complex on a chart has the same weights over the rings
`O / ℓ ^ m` and over `O`. -/
theorem hasPointwiseWeights_verdierDual_iff {L : Plus (ModuleSystem S F E)}
    (hL : constructibleComplex S F E L) (hU : U.Nonempty) :
    HasPointwiseWeights ((verdierDual F E hx j).obj (op L)) U ↔
      HasPointwiseWeights ((Weil.dualHomology (affineStack k B) F (IntegerRing E) ℓ j).obj
        (op ((Weil.chartImage F hx _).mapDerivedPlus.obj
          ((adicι S F E).mapDerivedPlus.obj L)))) U :=
  have ⟨_, h⟩ := exists_isogenies_verdierDual hx hL j
  hasPointwiseWeights_iff_of_isogenies (Fact.out : ℓ.Prime).ne_zero h hU

end WebsterWilliamson.Adic
