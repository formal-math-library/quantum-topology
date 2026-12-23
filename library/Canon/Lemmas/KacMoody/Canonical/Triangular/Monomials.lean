import Canon.Lemmas.KacMoody.Canonical.Gamma.CanonicalClasses
import Canon.Lemmas.QuantumGroup.IdempotentedTensorCanonical

/-!
# The products of divided powers are positive in the canonical basis

If `γ : A_f → K₀(R)` is bijective, sends products of divided powers to the classes of their
sequences and the canonical basis onto the classes of the self-dual indecomposable modules, then
every product of divided powers is a sum of elements `q^n b` with `b` in the canonical basis.

## Main results

* `KLRAlgebra.divMonomial_mem_positiveSpan`: the positivity of the products of divided powers.
-/

universe u w

open CategoryTheory
open scoped DirectSum RatFunc

namespace KLRAlgebra

open QuantumGroup

/-- In the situation of the first half of Webster's theorem every product of divided powers lies in
the positive span of the canonical basis. -/
theorem divMonomial_mem_positiveSpan {I : Type u} [Fintype I] [DecidableEq I] (D : Digraph I)
    [Fact (D.toSimpleGraphStrict = ⊥)] (k : Type w) [Field k]
    (γ : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive) →+*
      grothendieckAlgebra (graphForm D.toSimpleGraphInclusive)
        (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩))
    (hγ1 : ∀ x y : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive),
      (y : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) =
        (RatFunc.X : RatFunc ℚ) •
          (x : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) →
      γ y = (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • γ x)
    (hγ2 : ∀ (w : List (I × ℕ))
        (x : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive)),
      (x : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) =
        (w.map fun p => dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (LusztigAlgebraB.theta (graphCartanDatum D.toSimpleGraphInclusive) p.1) p.2).prod →
      γ x = K0.divClass (graphForm D.toSimpleGraphInclusive)
        (orientedDatum ⟨fun i j => PLift (D.Adj i j)⟩) w)
    (hγ3 : Function.Bijective γ)
    (hiff : ∀ x : LusztigAlgebraB.integralForm (graphCartanDatum D.toSimpleGraphInclusive),
      (x : LusztigAlgebraB (graphCartanDatum D.toSimpleGraphInclusive)) ∈
          LusztigAlgebraB.canonicalBasis (graphCartanDatum D.toSimpleGraphInclusive) ↔
        ∃ P : IndecomposableProjective (graphForm D.toSimpleGraphInclusive)
            (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩),
          P.IsSelfDualShift 0 ∧ γ x = P.k0)
    (hex : ∀ P : IndecomposableProjective (graphForm D.toSimpleGraphInclusive)
        (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩),
      ∃! s : ℤ, P.IsSelfDualShift s)
    (w : List (I × ℕ)) :
    LusztigAlgebraB.mk (graphCartanDatum D.toSimpleGraphInclusive)
        (LusztigFree.divMonomial (graphCartanDatum D.toSimpleGraphInclusive) w) ∈
      LusztigAlgebraB.positiveSpan
        (LusztigAlgebraB.canonicalBasis (graphCartanDatum D.toSimpleGraphInclusive)) := by
  let C := graphCartanDatum D.toSimpleGraphInclusive
  let c := graphForm D.toSimpleGraphInclusive
  let Q := orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩
  have heff : ∀ u ∈ K0.effective c Q, ∀ y : LusztigAlgebraB.integralForm C, γ y = u →
      (y : LusztigAlgebraB C) ∈
        LusztigAlgebraB.positiveSpan (LusztigAlgebraB.canonicalBasis C) := by
    intro u hu
    induction hu using AddSubmonoid.closure_induction with
    | mem u hu =>
      obtain ⟨P, rfl⟩ := hu
      intro y hy
      obtain ⟨s, hs, -⟩ := hex P
      obtain ⟨P', hP', e⟩ := exists_isSelfDualShift_zero P hs
      obtain ⟨y', hy'⟩ := hγ3.2 P'.k0
      have hyy : y = laurentEquiv (LaurentPolynomial.T (-s)) • y' := hγ3.1 <| by
        rw [LusztigAlgebraB.map_laurent_smul_of_map_X_smul γ hγ1, hy', ← e]
        exact hy
      refine AddSubmonoid.subset_closure ⟨-s, _, (hiff y').2 ⟨P', hP', hy'⟩, ?_⟩
      rw [hyy, ← coe_laurentEquiv_T]
      rfl
    | zero =>
      intro y hy
      rw [hγ3.1 (hy.trans (map_zero γ).symm), ZeroMemClass.coe_zero]
      exact zero_mem _
    | add a b _ _ ha hb =>
      intro y hy
      obtain ⟨ya, hya⟩ := hγ3.2 a
      obtain ⟨yb, hyb⟩ := hγ3.2 b
      have hyy : y = ya + yb := hγ3.1 <| by
        rw [map_add, hya, hyb]
        exact hy
      rw [hyy, Subalgebra.coe_add]
      exact add_mem (ha ya hya) (hb yb hyb)
  have hmem : LusztigAlgebraB.mk C (LusztigFree.divMonomial C w) ∈
      LusztigAlgebraB.integralForm C := by
    rw [LusztigAlgebraB.mk_divMonomial]
    refine list_prod_mem fun y hy => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hy
    exact LusztigAlgebraB.dividedPower_theta_mem_integralForm C _ p.1 p.2
  refine heff (K0.divClass c Q w) (K0.of_mem_effective c Q _ _) ⟨_, hmem⟩ (hγ2 w _ ?_)
  show LusztigAlgebraB.mk C (LusztigFree.divMonomial C w) = _
  rw [LusztigAlgebraB.mk_divMonomial]
  refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
  exact congrArg (dividedPowerB · (LusztigAlgebraB.theta C p.1) p.2) (pow_one _)

end KLRAlgebra
