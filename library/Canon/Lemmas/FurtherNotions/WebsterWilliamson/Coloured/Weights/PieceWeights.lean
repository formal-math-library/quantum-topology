import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PerverseDegrees
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.SupportedIsos
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.SumWeights

/-!
# Complexes with pure sections with support

A constructible complex is pure of weight `v`, if the stalks of its cohomology sheaf in degree `j`
have weight `v + j`. On an open part of every closed substack, let the sections of a complex with
support in it be a direct summand of the restriction of such a complex. This is the condition on the
complexes of this file.

## Main definitions

* `FurtherNotions.WebsterWilliamson.pureComplex S F E v`: the pure complexes.
* `FurtherNotions.WebsterWilliamson.HasPureSupports v K`: the condition on the sections with support.

## Main results

* `FurtherNotions.WebsterWilliamson.pureComplex_biproduct`: finite sums.
* `FurtherNotions.WebsterWilliamson.pureComplex_constant`: constant sheaves of rank one with a shift.
-/

open CategoryTheory DerivedCategory Functor Limits WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

attribute [local instance] Abelian.hasFiniteBiproducts

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

variable (S F E) in
/-- The constructible complexes whose cohomology sheaf in degree `j` has stalks of weight
`v + j`. -/
def pureComplex (v : ℤ) : ObjectProperty (Plus (Charts.WeilSheaf S F (IntegerRing E))) := fun X ↦
  Charts.constructibleComplex S F (IntegerRing E) ℓ X ∧ ∀ j, HasStalkWeights
    ((Plus.homologyFunctor _ j).obj ((toSystem S F _).mapDerivedPlus.obj X)) {v + j}

/-- Finite sums of pure complexes. -/
theorem pureComplex_biproduct {v : ℤ} {ι : Type} [Finite ι]
    {X : ι → Plus (Charts.WeilSheaf S F (IntegerRing E))} (h : ∀ i, pureComplex S F E v (X i)) :
    pureComplex S F E v (⨁ X) := by
  have := Fintype.ofFinite ι
  let P := Charts.constructibleComplex S F (IntegerRing E) ℓ
  refine ⟨P.prop_of_iso (biproduct.isoProduct _).symm (P.prop_pi _ fun i ↦ (h i).1), fun j ↦ ?_⟩
  let H := (toSystem S F (IntegerRing E)).mapDerivedPlus ⋙ Plus.homologyFunctor _ j
  refine HasStalkWeights.of_total (fun i ↦ H.map (biproduct.π X i))
    (fun i ↦ H.map (biproduct.ι X i)) ?_ fun i ↦ (h i).2 j
  refine Eq.trans ?_ (H.map_id _)
  rw [← biproduct.total, H.map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (H.map_comp _ _).symm

/-- A constant sheaf of rank one with a shift. -/
theorem pureComplex_constant [FiniteDimensional ℚ_[ℓ] E] {u : (IntegerRing E)ˣ} {v d : ℤ}
    (hu : IsWeilNumber (Nat.card k) (v - d)
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u)) :
    pureComplex S F E v (((Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) ∅))⟦d⟧) := by
  have h₁ : Charts.IsConstructible ℓ (locallyConstantSheaf (S := S) F
    (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) ∅) := isConstructible_quotients ℓ _ ∅
  have h₂ (j : ℤ) := hasStalkWeights_constant (S := S) (F := F) Set.finite_empty hu d j
  simp only [sub_add_cancel] at h₂
  exact ⟨(ObjectProperty.prop_shift_iff _ _ _).1 ((Charts.constructibleComplex S F _ ℓ).le_shift d _
    h₁.constructibleComplex), h₂⟩

/-- On an open part of every closed substack, the sections of `K` with support in it are a direct
summand of the restriction of a pure complex of weight `v`. -/
def HasPureSupports (v : ℤ) (K : Plus (Charts.WeilSheaf S F (IntegerRing E))) : Prop :=
  ∀ U : OpenPart S, U.1 ≠ ⊤ → ∃ V : OpenPart S, ¬ V.1 ≤ U.1 ∧ ∃ X, pureComplex S F E v X ∧
    Nonempty (Retract
      ((openRestriction F _ V).mapDerivedPlus.obj ((Charts.closedPart F _ U true).obj K))
      ((openRestriction F _ V).mapDerivedPlus.obj ((Charts.closedPart F _ U false).obj X)))

end FurtherNotions.WebsterWilliamson
