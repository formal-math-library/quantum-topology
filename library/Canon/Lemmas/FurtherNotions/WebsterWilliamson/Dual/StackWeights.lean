import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartWeights
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SchemePoints
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SmoothCharts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SmoothInverseImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StalkBounds

/-!
# The weights of the dual on a smooth stack, from those on the charts

A smooth map from an affine scheme to a smooth stack is the chart that is given by the zero ideal.
So the weights of the duals on the charts are those of the stalks of the dual on the stack, for the
Frobenius isomorphisms that come from schemes.

## Main results

* `FurtherNotions.WebsterWilliamson.hasPointwiseWeights_inverseImage_dualHomology`
* `FurtherNotions.WebsterWilliamson.hasDualWeights_of_hasChartWeights`
-/

open CategoryTheory DerivedCategory Opposite WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (hS : S.HasSmoothSpace) {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} {v : ℤ}

include hS

/-- The inverse image of the dual of a complex on an affine scheme over a smooth stack has the
weights of the duals on the charts. -/
theorem hasPointwiseWeights_inverseImage_dualHomology {O : Type} [CommRing O] [IsDomain O]
    [CharZero O] {K : Plus (WeilSystem S F O)} (hK : cohomologyProperty (cartesianSystem S F O) K)
    (h : Weil.HasChartWeights ℓ v K) {A : Type} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    {x : S.Points A} (hx : IsSmooth x) (j : ℤ) :
    HasPointwiseWeights ((Weil.inverseImage F (isSmooth_ofPoint hx) O).obj
      ((Weil.dualHomology S F O ℓ j).obj (op K))) (Set.Iic (-v + j)) := by
  have : Algebra.Smooth k A := hS.smooth hx
  have hx' : IsSmooth (mapPoint (Ideal.Quotient.mkₐ k (⊥ : Ideal A)) x) := hx.mapPoint _
    (RingHom.Etale.of_bijective ((Ideal.Quotient.mk_bijective_iff_eq_bot ⊥).2 rfl)).formallyEtale
  obtain ⟨e⟩ := nonempty_dualHomology_inverseImage_iso (isSmooth_ofPoint hx)
    ((Functor.const (Discrete Unit)).obj K) (fun _ ↦ hK) ℓ j
  exact (h A ⊥ _ hx' j).of_iso (e.app (op ⟨⟨⟩⟩) ≪≫
    (Weil.dualHomology (affineStack k A) F O ℓ j).mapIso
      ((NatIso.mapDerivedPlus (ofPointChartIso F hx O hx')).symm.app K).op)

variable [S.IsAlgebraic] [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- **The stalks of the dual** of a complex on a smooth stack have the weights of the duals on the
charts. -/
theorem hasDualWeights_of_hasChartWeights {X : Weil.RationalComplex S F E}
    (h : Weil.HasLattice (Weil.HasChartWeights ℓ v) X) : HasDualWeights v X where
  hasEigenvaluesIn {P r φ} hr hφ j := by
    obtain ⟨A, _, _, _, x, hx, Q, ψ, ⟨i⟩⟩ := hφ
    obtain ⟨L, hL, ⟨t⟩⟩ := Weil.hasLattice_iff.1 h
    have := flat_algebraicClosure (E := E)
    refine prop_largeDual t φ (hasEigenvaluesIn_productRep fun α hα ↦ ?_)
    have h₁ := (hasPointwiseWeights_inverseImage_dualHomology hS
      (cohomologyProperty_cartesianSystem L.property) hL hx j).hasStalkWeights
    exact h₁.exists_isWeilNumber ψ hr (((withEigenvalue α).prop_iff_of_iso
      ((mapEndomorphism Limits.lim).mapIso (i.app _))).2 hα)

end FurtherNotions.WebsterWilliamson
