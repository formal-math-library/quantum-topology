import Canon.Lemmas.KacMoody.Canonical.Gamma.CanonicalClasses
import Canon.Lemmas.KacMoody.Canonical.Gamma.Frame
import Canon.Lemmas.KLR.Positivity.SelfDual

/-!
# The canonical basis and the classes of `K₀(R)`: the first half of Webster's theorem

For an orientation of a graph of finite type there is a bijective homomorphism
`γ : A_f → K₀(R)`, linear over `ℤ[q, q⁻¹]`, sending products of divided powers to the classes of
their sequences and, in characteristic zero, the canonical basis onto the classes of the
self-dual indecomposable modules.  Every indecomposable module then has one self-dual shift.

## Main results

* `KLRAlgebra.exists_gamma_canonicalBasis`: the first half of Webster's theorem.
-/

universe u w

open scoped DirectSum

namespace KLRAlgebra

open QuantumGroup

/-- **The first half of Webster's theorem.** For an orientation of a graph of finite type and
a field of characteristic zero, a bijective `γ` takes the canonical basis onto the classes of the
self-dual indecomposable projective modules, and every indecomposable has one self-dual shift. -/
theorem exists_gamma_canonicalBasis {I : Type u} [Fintype I] [DecidableEq I] (D : Digraph I)
    [Fact (D.toSimpleGraphStrict = ⊥)]
    (hfin : (graphCartanDatum D.toSimpleGraphInclusive).IsFiniteType) (k : Type w) [Field k]
    [CharZero k] :
    ∃ γ : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive) →+*
        grothendieckAlgebra (graphForm D.toSimpleGraphInclusive)
          (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩),
      (∀ x y : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive),
        (y : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) =
          (RatFunc.X : RatFunc ℚ) •
            (x : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) →
        γ y = (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • γ x) ∧
      (∀ (w : List (I × ℕ))
          (x : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive)),
        (x : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) =
          (w.map fun p => dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (LusztigAlgebraB.theta (graphCartanDatum D.toSimpleGraphInclusive) p.1) p.2).prod →
        γ x = K0.divClass (graphForm D.toSimpleGraphInclusive)
          (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) w) ∧
      Function.Bijective γ ∧
      (∀ x : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive),
        (x : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) ∈
            LusztigAlgebraB.canonicalBasis (graphCartanDatum D.toSimpleGraphInclusive) ↔
          ∃ P : IndecomposableProjective (graphForm D.toSimpleGraphInclusive)
              (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩),
            P.IsSelfDualShift 0 ∧ γ x = P.k0) ∧
      ∀ P : IndecomposableProjective (graphForm D.toSimpleGraphInclusive)
          (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩),
        ∃! s : ℤ, P.IsSelfDualShift s := by
  obtain ⟨γ, h1, h2, h3, -, h5⟩ := exists_gamma_orientedDatum D hfin k
  have hframe := hasPositiveFrame_of_isFiniteType D hfin k
  refine ⟨γ, h1, h2, h3, canonicalBasis_iff_of_gamma D hfin k γ h1 h2 h3 h5
    (existsUnique_isSelfDualShift_of_hasPositiveFrame hframe) fun B hB P P' hP hP' => ?_,
    existsUnique_isSelfDualShift_of_hasPositiveFrame hframe⟩
  obtain ⟨hneg, hzero⟩ := coeff_pairing_of_isSelfDualShift hframe hB P P' hP hP'
  exact ⟨hneg, fun e => hzero.trans (if_pos e), fun e => hzero.trans (if_neg e)⟩

end KLRAlgebra
