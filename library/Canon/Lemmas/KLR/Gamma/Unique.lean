/-
The homomorphism `γ` of Khovanov and Lauda is unique and respects the gradings.
-/
import Canon.Lemmas.KLR.Gamma.Defs
import Canon.Lemmas.QuantumGroup.WeightGrading
import Canon.Lemmas.Crystal.LusztigString

/-!
# Uniqueness and weights of the homomorphism `γ`

Let `γ` be a ring homomorphism from Lusztig's integral form `A_f` of the algebra `f` of a graph
to the Grothendieck ring `K₀(R) = ⨁_ν K₀(R(ν))` with the property `KLRAlgebra.IsGamma`: it
sends `q x` to `T γ(x)` and every product of divided powers to the class of the sequence.

## Main results

* `KLRAlgebra.IsGamma.unique`: there is at most one such homomorphism, because `A_f` is
  generated over `ℤ[q, q⁻¹]` by the divided powers.
* `KLRAlgebra.IsGamma.map_weightSpace`: `γ` sends the elements of `A_f` of weight `ν` into the
  summand `K₀(R(ν))`.
-/

universe u v

open scoped DirectSum

namespace KLRAlgebra

open QuantumGroup

variable {I : Type u} [DecidableEq I] (G : SimpleGraph I) (k : Type v) [Field k]

/-- The two properties of `KLRAlgebra.IsGamma` determine the homomorphism `γ`: two ring
homomorphisms from `A_f` to `K₀(R)` with these properties are equal. -/
theorem IsGamma.unique {γ γ' : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
    ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ)
    (hγ' : IsGamma G k γ') : γ' = γ := by
  have hT : IsUnit (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) := LaurentPolynomial.isUnit_T 1
  -- the two maps agree at `x` exactly when they agree at `q x`
  have hq : ∀ x y : LusztigAlgebraB.integralForm (graphCartanDatum G),
      y.1 = (RatFunc.X : RatFunc ℚ) • x.1 → (γ' x = γ x ↔ γ' y = γ y) := by
    intro x y hxy
    rw [hγ.1 x y hxy, hγ'.1 x y hxy]
    exact ⟨fun h => by rw [h], fun h => hT.smul_left_cancel.1 h⟩
  -- they agree on the scalars
  have hS : ∀ c : laurentSubalgebra ℤ ℚ,
      γ' (algebraMap _ (LusztigAlgebraB.integralForm (graphCartanDatum G)) c) =
        γ (algebraMap _ (LusztigAlgebraB.integralForm (graphCartanDatum G)) c) := by
    rintro ⟨c, hc⟩
    induction hc using Algebra.adjoin_induction with
    | mem c hc =>
      rcases hc with rfl | hc
      · refine (hq 1 _ ?_).1 (by rw [map_one, map_one])
        rw [Subalgebra.coe_algebraMap, Subalgebra.coe_one, Algebra.smul_def, mul_one]
        rfl
      · rw [Set.mem_singleton_iff] at hc
        subst hc
        refine (hq _ 1 ?_).2 (by rw [map_one, map_one])
        rw [Subalgebra.coe_algebraMap, Subalgebra.coe_one]
        show (1 : LusztigAlgebraB (graphCartanDatum G)) = (RatFunc.X : RatFunc ℚ) •
          algebraMap (RatFunc ℚ) (LusztigAlgebraB (graphCartanDatum G))
            ((RatFunc.X : RatFunc ℚ)⁻¹)
        rw [Algebra.smul_def, ← map_mul, mul_inv_cancel₀ RatFunc.X_ne_zero, map_one]
    | algebraMap n =>
      have h : (⟨algebraMap ℤ (RatFunc ℚ) n, Subalgebra.algebraMap_mem _ n⟩ :
          laurentSubalgebra ℤ ℚ) = ((n : ℤ) : laurentSubalgebra ℤ ℚ) := Subtype.ext (by simp)
      rw [h, map_intCast, map_intCast, map_intCast]
    | add a b ha hb iha ihb =>
      have h : (⟨a + b, add_mem ha hb⟩ : laurentSubalgebra ℤ ℚ) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
      rw [h, map_add, map_add, map_add, iha, ihb]
    | mul a b ha hb iha ihb =>
      have h : (⟨a * b, mul_mem ha hb⟩ : laurentSubalgebra ℤ ℚ) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
      rw [h, map_mul, map_mul, map_mul, iha, ihb]
  ext1 x
  obtain ⟨x, hx⟩ := x
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, n, rfl⟩ := hx
    have h : (⟨_, Algebra.subset_adjoin ⟨i, n, rfl⟩⟩ :
        LusztigAlgebraB.integralForm (graphCartanDatum G)).1 = ([(i, n)].map fun p =>
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (LusztigAlgebraB.theta (graphCartanDatum G) p.1) p.2).prod := by
      rw [List.map_singleton, List.prod_singleton]
      show dividedPowerB (_ ^ 1) _ _ = _
      rw [pow_one]
    rw [hγ.2 _ _ h, hγ'.2 _ _ h]
  | algebraMap c => exact hS c
  | add a b ha hb iha ihb =>
    have h : (⟨a + b, add_mem ha hb⟩ : LusztigAlgebraB.integralForm (graphCartanDatum G)) =
        ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [h, map_add, map_add, iha, ihb]
  | mul a b ha hb iha ihb =>
    have h : (⟨a * b, mul_mem ha hb⟩ : LusztigAlgebraB.integralForm (graphCartanDatum G)) =
        ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [h, map_mul, map_mul, iha, ihb]

/-- The homomorphism `γ` respects the gradings: it sends the elements of `A_f` of weight `ν`
into the summand `K₀(R(ν))` of the Grothendieck ring. -/
theorem IsGamma.map_weightSpace {γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
    ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (hγ : IsGamma G k γ) (ν : I →₀ ℕ)
    (x : LusztigAlgebraB.integralForm (graphCartanDatum G))
    (hx : (x : LusztigAlgebraB (graphCartanDatum G)) ∈
      LusztigAlgebraB.weightSpace (graphCartanDatum G) ν) :
    γ x ∈ LinearMap.range (DirectSum.lof (LaurentPolynomial ℤ) (Multiset I)
      (fun ν => KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν))
      (Finsupp.toMultiset ν)) := by
  classical
  -- the homogeneous elements that `γ` sends to the summand of their weight
  let H : Set (LusztigAlgebraB.integralForm (graphCartanDatum G)) := {y | ∃ μ : I →₀ ℕ,
    y.1 ∈ LusztigAlgebraB.weightSpace (graphCartanDatum G) μ ∧
    γ y ∈ LinearMap.range (DirectSum.lof (LaurentPolynomial ℤ) (Multiset I)
      (fun ν => KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν))
      (Finsupp.toMultiset μ))}
  have hone : (1 : LusztigAlgebraB.integralForm (graphCartanDatum G)) ∈ H := by
    refine ⟨0, LusztigAlgebraB.one_mem_weightSpace _, ?_⟩
    rw [map_one, map_zero]
    exact ⟨_, rfl⟩
  have hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H := by
    rintro a ⟨μ, ha, ⟨a', ha'⟩⟩ b ⟨μ', hb, ⟨b', hb'⟩⟩
    refine ⟨μ + μ', LusztigAlgebraB.mul_mem_weightSpace _ ha hb, ?_⟩
    rw [map_mul, ← ha', ← hb', map_add]
    exact ⟨GradedMonoid.GMul.mul (A := K₀ (graphForm G) (graphDatum (k := k) G)) a' b',
      (DirectSum.of_mul_of (A := K₀ (graphForm G) (graphDatum (k := k) G)) a' b').symm⟩
  have hX : ∀ y ∈ H, ∀ z : LusztigAlgebraB.integralForm (graphCartanDatum G),
      z.1 = (RatFunc.X : RatFunc ℚ) • y.1 → z ∈ H := by
    rintro y ⟨μ, hy, hy'⟩ z hz
    refine ⟨μ, ?_, ?_⟩
    · rw [hz]
      exact Submodule.smul_mem _ _ hy
    · rw [hγ.1 y z hz]
      exact Submodule.smul_mem _ _ hy'
  have hXinv : ∀ y ∈ H, ∀ z : LusztigAlgebraB.integralForm (graphCartanDatum G),
      y.1 = (RatFunc.X : RatFunc ℚ) • z.1 → z ∈ H := by
    rintro y ⟨μ, hy, hy'⟩ z hz
    refine ⟨μ, ?_, ?_⟩
    · have h : z.1 = (RatFunc.X : RatFunc ℚ)⁻¹ • y.1 := by
        rw [hz, smul_smul, inv_mul_cancel₀ RatFunc.X_ne_zero, one_smul]
      rw [h]
      exact Submodule.smul_mem _ _ hy
    · have h : γ z = (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) • γ y := by
        rw [hγ.1 z y hz, smul_smul, ← LaurentPolynomial.T_add, neg_add_cancel,
          LaurentPolynomial.T_zero, one_smul]
      rw [h]
      exact Submodule.smul_mem _ _ hy'
  have hsmul : ∀ c : laurentSubalgebra ℤ ℚ, ∀ y ∈ AddSubgroup.closure H,
      c • y ∈ AddSubgroup.closure H := by
    rintro ⟨c, hc⟩
    induction hc using Algebra.adjoin_induction with
    | mem c hc =>
      intro y hy
      rcases hc with rfl | hc
      · induction hy using AddSubgroup.closure_induction with
        | mem y hy => exact AddSubgroup.subset_closure (hX y hy _ rfl)
        | zero =>
          rw [smul_zero]
          exact zero_mem _
        | add a b _ _ iha ihb =>
          rw [smul_add]
          exact add_mem iha ihb
        | neg a _ iha =>
          rw [smul_neg]
          exact neg_mem iha
      · rw [Set.mem_singleton_iff] at hc
        subst hc
        induction hy using AddSubgroup.closure_induction with
        | mem y hy =>
          refine AddSubgroup.subset_closure (hXinv y hy _ ?_)
          show y.1 = (RatFunc.X : RatFunc ℚ) • ((RatFunc.X : RatFunc ℚ)⁻¹ • y.1)
          rw [smul_smul, mul_inv_cancel₀ RatFunc.X_ne_zero, one_smul]
        | zero =>
          rw [smul_zero]
          exact zero_mem _
        | add a b _ _ iha ihb =>
          rw [smul_add]
          exact add_mem iha ihb
        | neg a _ iha =>
          rw [smul_neg]
          exact neg_mem iha
    | algebraMap n =>
      intro y hy
      have h : (⟨algebraMap ℤ (RatFunc ℚ) n, Subalgebra.algebraMap_mem _ n⟩ :
          laurentSubalgebra ℤ ℚ) = ((n : ℤ) : laurentSubalgebra ℤ ℚ) := Subtype.ext (by simp)
      rw [h, Int.cast_smul_eq_zsmul]
      exact zsmul_mem hy n
    | add a b ha hb iha ihb =>
      intro y hy
      have h : (⟨a + b, add_mem ha hb⟩ : laurentSubalgebra ℤ ℚ) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
      rw [h, add_smul]
      exact add_mem (iha y hy) (ihb y hy)
    | mul a b ha hb iha ihb =>
      intro y hy
      have h : (⟨a * b, mul_mem ha hb⟩ : laurentSubalgebra ℤ ℚ) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
      rw [h, mul_smul]
      exact iha _ (ihb y hy)
  have hMmul : ∀ a ∈ AddSubgroup.closure H, ∀ b ∈ AddSubgroup.closure H,
      a * b ∈ AddSubgroup.closure H := by
    intro a ha b hb
    induction ha using AddSubgroup.closure_induction with
    | mem a ha =>
      induction hb using AddSubgroup.closure_induction with
      | mem b hb => exact AddSubgroup.subset_closure (hmul a ha b hb)
      | zero =>
        rw [mul_zero]
        exact zero_mem _
      | add c d _ _ ihc ihd =>
        rw [mul_add]
        exact add_mem ihc ihd
      | neg c _ ihc =>
        rw [show a * -c = -(a * c) from mul_neg a c]
        exact neg_mem ihc
    | zero =>
      rw [zero_mul]
      exact zero_mem _
    | add c d _ _ ihc ihd =>
      rw [add_mul]
      exact add_mem ihc ihd
    | neg c _ ihc =>
      rw [show -c * b = -(c * b) from neg_mul c b]
      exact neg_mem ihc
  have hall : ∀ (y : LusztigAlgebraB (graphCartanDatum G))
      (hy : y ∈ LusztigAlgebraB.integralForm (graphCartanDatum G)),
      (⟨y, hy⟩ : LusztigAlgebraB.integralForm (graphCartanDatum G)) ∈
        AddSubgroup.closure H := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, n, rfl⟩ := hy
      refine AddSubgroup.subset_closure ⟨Finsupp.single i n,
        LusztigAlgebraB.dividedPower_theta_mem_weightSpace _ _ i n, ?_⟩
      have h : (⟨_, Algebra.subset_adjoin ⟨i, n, rfl⟩⟩ :
          LusztigAlgebraB.integralForm (graphCartanDatum G)).1 = ([(i, n)].map fun p =>
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (LusztigAlgebraB.theta (graphCartanDatum G) p.1) p.2).prod := by
        rw [List.map_singleton, List.prod_singleton]
        show dividedPowerB (_ ^ 1) _ _ = _
        rw [pow_one]
      rw [hγ.2 _ _ h]
      have key : ∀ (m m' : Multiset I), m = m' → ∀ a,
          DirectSum.of (fun ν => KTheory.GradedK0
            (grading (graphForm G) (graphDatum (k := k) G) ν)) m a ∈
          LinearMap.range (DirectSum.lof (LaurentPolynomial ℤ) (Multiset I)
            (fun ν => KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν))
            m') := by
        rintro m _ rfl a
        exact ⟨a, rfl⟩
      refine key _ _ ?_ _
      rw [Finsupp.toMultiset_single]
      exact add_zero _
    | algebraMap c =>
      have h := hsmul c 1 (AddSubgroup.subset_closure hone)
      rwa [← Algebra.algebraMap_eq_smul_one] at h
    | add a b ha hb iha ihb => exact add_mem iha ihb
    | mul a b ha hb iha ihb => exact hMmul _ iha _ ihb
  have hfin : ∀ y ∈ AddSubgroup.closure H,
      ∃ z : LusztigAlgebraB.integralForm (graphCartanDatum G),
      z.1 ∈ LusztigAlgebraB.weightSpace (graphCartanDatum G) ν ∧
      γ z ∈ LinearMap.range (DirectSum.lof (LaurentPolynomial ℤ) (Multiset I)
        (fun ν => KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν))
        (Finsupp.toMultiset ν)) ∧
      y.1 - z.1 ∈ ⨆ (μ) (_ : μ ≠ ν),
        LusztigAlgebraB.weightSpace (graphCartanDatum G) μ := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨μ, hy, hy'⟩ := hy
      by_cases hμ : μ = ν
      · subst hμ
        refine ⟨y, hy, hy', ?_⟩
        rw [sub_self]
        exact zero_mem _
      · refine ⟨0, zero_mem _, ?_, ?_⟩
        · rw [map_zero]
          exact zero_mem _
        · rw [ZeroMemClass.coe_zero, sub_zero]
          exact Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hy)
    | zero =>
      refine ⟨0, zero_mem _, ?_, ?_⟩
      · rw [map_zero]
        exact zero_mem _
      · rw [sub_self]
        exact zero_mem _
    | add a b _ _ iha ihb =>
      obtain ⟨za, h1, h2, h3⟩ := iha
      obtain ⟨zb, h1', h2', h3'⟩ := ihb
      refine ⟨za + zb, add_mem h1 h1', ?_, ?_⟩
      · rw [map_add]
        exact add_mem h2 h2'
      · have h : (a + b).1 - (za + zb).1 = (a.1 - za.1) + (b.1 - zb.1) := by
          rw [Subalgebra.coe_add, Subalgebra.coe_add]
          abel
        rw [h]
        exact add_mem h3 h3'
    | neg a _ iha =>
      obtain ⟨za, h1, h2, h3⟩ := iha
      refine ⟨-za, neg_mem h1, ?_, ?_⟩
      · rw [map_neg]
        exact neg_mem h2
      · have h : (-a).1 - (-za).1 = -(a.1 - za.1) := by
          rw [Subalgebra.coe_neg, Subalgebra.coe_neg]
          abel
        rw [h]
        exact neg_mem h3
  obtain ⟨z, h1, h2, h3⟩ := hfin x (hall x.1 x.2)
  have h0 : x.1 - z.1 = 0 :=
    Submodule.disjoint_def.1 (LusztigAlgebraB.iSupIndep_weightSpace (graphCartanDatum G) ν) _
      (sub_mem hx h1) h3
  have hxz : x = z := Subtype.ext (sub_eq_zero.1 h0)
  rw [hxz]
  exact h2

end KLRAlgebra
