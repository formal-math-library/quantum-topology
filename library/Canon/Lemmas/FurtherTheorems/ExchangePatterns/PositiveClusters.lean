import Canon.Lemmas.RingTheory.ClusterAlgebra.RankTwoPattern
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Cluster variables of exchange patterns: positivity and examples

Cluster variables are quotients of polynomials whose coefficients have a positive sum, hence are
not zero. The cluster variables of type `A₂` three edges away from the initial cluster, and
elements of the field of rational functions that are not Laurent polynomials in the variables.
-/

open ClusterAlgebra MvPolynomial

namespace FurtherTheorems.ExchangePatternsModel

section Positive

variable {P I : Type*} [CommGroup P]

/-- The value of a polynomial when all variables and all elements of `P` are set to `1`. -/
noncomputable def augmentation : MvPolynomial I (MonoidAlgebra ℤ P) →+* ℤ :=
  eval₂Hom (MonoidAlgebra.lift ℤ ℤ P (1 : P →* ℤ)).toRingHom fun _ => 1

/-- The quotients of two polynomials of positive augmentation. -/
def IsPositive (z : AmbientField P I) : Prop :=
  ∃ f g : MvPolynomial I (MonoidAlgebra ℤ P), 0 < augmentation f ∧ 0 < augmentation g ∧
    z * algebraMap _ _ g = algebraMap _ _ f

/-- One is positive. -/
theorem IsPositive.one : IsPositive (1 : AmbientField P I) :=
  ⟨1, 1, by simp, by simp, one_mul _⟩

/-- The elements of the coefficient group are positive. -/
theorem IsPositive.coeff (p : P) :
    IsPositive (algebraMap (MonoidAlgebra ℤ P) (AmbientField P I) (.of ℤ P p)) :=
  ⟨C (.of ℤ P p), 1, by simp [augmentation], by simp, by
    rw [map_one, mul_one, ← algebraMap_eq, ← IsScalarTower.algebraMap_apply]⟩

/-- The variables are positive. -/
theorem IsPositive.var (i : I) : IsPositive (AmbientField.var i : AmbientField P I) :=
  ⟨X i, 1, by simp [augmentation], by simp, by simp [AmbientField.var]⟩

/-- Products of positive elements are positive. -/
theorem IsPositive.mul {z w : AmbientField P I} (hz : IsPositive z) (hw : IsPositive w) :
    IsPositive (z * w) := by
  obtain ⟨f, g, hf, hg, h⟩ := hz
  obtain ⟨f', g', hf', hg', h'⟩ := hw
  refine ⟨f * f', g * g', by rw [map_mul]; positivity, by rw [map_mul]; positivity, ?_⟩
  rw [map_mul, map_mul, ← h, ← h']
  ring

/-- Sums of positive elements are positive. -/
theorem IsPositive.add {z w : AmbientField P I} (hz : IsPositive z) (hw : IsPositive w) :
    IsPositive (z + w) := by
  obtain ⟨f, g, hf, hg, h⟩ := hz
  obtain ⟨f', g', hf', hg', h'⟩ := hw
  refine ⟨f * g' + f' * g, g * g', by rw [map_add, map_mul, map_mul]; positivity,
    by rw [map_mul]; positivity, ?_⟩
  rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']
  ring

/-- Positive elements are not zero. -/
theorem IsPositive.ne_zero {z : AmbientField P I} (hz : IsPositive z) : z ≠ 0 := by
  rintro rfl
  obtain ⟨f, g, hf, -, h⟩ := hz
  rw [zero_mul, eq_comm, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h
  simp [h] at hf

/-- Inverses of positive elements are positive. -/
theorem IsPositive.inv [IsDomain (MonoidAlgebra ℤ P)] {z : AmbientField P I} (hz : IsPositive z) :
    IsPositive z⁻¹ := by
  have hz0 := hz.ne_zero
  obtain ⟨f, g, hf, hg, h⟩ := hz
  exact ⟨g, f, hg, hf, by rw [← h]; field_simp⟩

/-- The value of an exchange monomial at positive elements is positive. -/
theorem IsPositive.aeval {x : I → AmbientField P I} (hx : ∀ i, IsPositive (x i))
    (m : ExchangeMonomial P I) : IsPositive (MvPolynomial.aeval x m.toMvPolynomial) := by
  rw [ExchangeMonomial.toMvPolynomial, aeval_monomial]
  refine (IsPositive.coeff _).mul ?_
  have hpow : ∀ i (n : ℕ), IsPositive (x i ^ n) := fun i n => by
    induction n with
    | zero => simpa using IsPositive.one
    | succ n ih => rw [pow_succ]; exact ih.mul (hx i)
  exact Finset.prod_induction _ _ (fun _ _ => IsPositive.mul) .one fun i _ => hpow i _

variable [DecidableEq I]

/-- The value of an exchange monomial without the variable `x_k` does not depend on that
variable. -/
theorem aeval_update (x : I → AmbientField P I) (k : I) (y : AmbientField P I)
    {m : ExchangeMonomial P I} (hm : m.exp k = 0) :
    aeval (Function.update x k y) m.toMvPolynomial = aeval x m.toMvPolynomial := by
  rw [ExchangeMonomial.toMvPolynomial, aeval_monomial, aeval_monomial]
  refine congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
  have hik : i ≠ k := by
    rintro rfl
    exact Finsupp.mem_support_iff.1 hi hm
  exact congrArg (· ^ m.exp i) (Function.update_of_ne hik _ _)

variable [IsDomain (MonoidAlgebra ℤ P)]

/-- Every cluster variable is positive. -/
theorem isPositive_cluster (M : ExchangePattern P I) (t : RegularTree I) (i : I) :
    IsPositive (M.cluster t i) := by
  obtain ⟨w, hw⟩ := t
  induction w generalizing i with
  | nil => exact .var i
  | cons k w ih =>
    have hx : ∀ i, IsPositive (M.clusterAux w hw.tail i) := fun i => ih i hw.tail
    change IsPositive (Function.update (M.clusterAux w hw.tail) k _ i)
    rcases eq_or_ne i k with rfl | hi
    · rw [Function.update_self, div_eq_mul_inv]
      refine IsPositive.mul ?_ (hx i).inv
      have h := (IsPositive.aeval hx (M.mono ⟨w, hw.tail⟩ i)).add
        (IsPositive.aeval hx (M.mono (.step i ⟨w, hw.tail⟩) i))
      rwa [← map_add] at h
    · rw [Function.update_of_ne hi]
      exact hx i

/-- The cluster variables are not zero. -/
theorem cluster_ne_zero (M : ExchangePattern P I) (t : RegularTree I) (i : I) :
    M.cluster t i ≠ 0 :=
  (isPositive_cluster M t i).ne_zero

end Positive

section TypeA₂

open GeometricA2Example

variable (P : Type*) [CommGroup P] [IsDomain (MonoidAlgebra ℤ P)]

/-- In type `A₂` the new variable after the mutation `0` is `(1 + x₁) / x₀`. -/
theorem a₂Pattern_cluster_one : (a₂Pattern P).cluster (RegularTree.root.step 0) 0 =
    (1 + AmbientField.var 1) / AmbientField.var 0 := by
  simp [ExchangePattern.cluster, RegularTree.root, RegularTree.step, ExchangePattern.clusterAux,
    ExchangePattern.exchangePolynomial, a₂Pattern, a₂Mono, ExchangeMonomial.toMvPolynomial,
    ← MonoidAlgebra.one_def, aeval_monomial, Finsupp.prod_single_index]

/-- In type `A₂`, after the mutations `0`, `1`, `0` the factor `1 + x₁` of the denominator of the
exchange relation cancels: the new variable is `(1 + x₀) / x₁`. -/
theorem a₂Pattern_cluster_three :
    (a₂Pattern P).cluster (((RegularTree.root.step 0).step 1).step 0) 0 =
      (1 + AmbientField.var 0) / AmbientField.var 1 := by
  have h0 : (AmbientField.var 0 : AmbientField P (Fin 2)) ≠ 0 := (IsPositive.var 0).ne_zero
  have h1 : (AmbientField.var 1 : AmbientField P (Fin 2)) ≠ 0 := (IsPositive.var 1).ne_zero
  have h2 : (1 + AmbientField.var 1 : AmbientField P (Fin 2)) ≠ 0 :=
    (IsPositive.one.add (.var 1)).ne_zero
  simp [ExchangePattern.cluster, RegularTree.root, RegularTree.step, ExchangePattern.clusterAux,
    ExchangePattern.exchangePolynomial, a₂Pattern, a₂Mono, ExchangeMonomial.toMvPolynomial,
    ← MonoidAlgebra.one_def, aeval_monomial, Finsupp.prod_single_index]
  field_simp
  ring

end TypeA₂

section Laurent

variable {P I : Type*} [CommGroup P] [IsDomain (MonoidAlgebra ℤ P)] [Fintype I]

/-- An element of the algebra generated by elements of a field and their inverses is a quotient of
a polynomial by a power of their product. -/
theorem mem_adjoin_iff {x : I → AmbientField P I} (hx : ∀ i, x i ≠ 0) (z : AmbientField P I) :
    z ∈ Algebra.adjoin (MonoidAlgebra ℤ P) (Set.range x ∪ Set.range fun i => (x i)⁻¹) ↔
      ∃ (N : ℕ) (p : MvPolynomial I (MonoidAlgebra ℤ P)), z = aeval x p / (∏ i, x i) ^ N := by
  classical
  have hX : ∏ i, x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx i
  constructor
  · intro hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨0, X i, by simp⟩
      · refine ⟨1, ∏ j ∈ Finset.univ.erase i, X j, ?_⟩
        rw [eq_div_iff (pow_ne_zero _ hX), pow_one, map_prod,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc,
          inv_mul_cancel₀ (hx i), one_mul]
        exact Finset.prod_congr rfl fun j _ => (aeval_X _ _).symm
    | algebraMap a => exact ⟨0, C a, by simp⟩
    | add z w _ _ hz hw =>
      obtain ⟨m, p, rfl⟩ := hz
      obtain ⟨n, q, rfl⟩ := hw
      refine ⟨m + n, p * (∏ i, X i) ^ n + q * (∏ i, X i) ^ m, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, map_prod, div_add_div _ _
        (pow_ne_zero _ hX) (pow_ne_zero _ hX), pow_add]
      simp only [aeval_X]
      ring
    | mul z w _ _ hz hw =>
      obtain ⟨m, p, rfl⟩ := hz
      obtain ⟨n, q, rfl⟩ := hw
      exact ⟨m + n, p * q, by rw [map_mul, pow_add, div_mul_div_comm]⟩
  · rintro ⟨N, p, rfl⟩
    rw [div_eq_mul_inv, ← inv_pow, ← Finset.prod_inv_distrib]
    have h : aeval x p ∈ Algebra.adjoin (MonoidAlgebra ℤ P) (Set.range x) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨p, rfl⟩
    have hinv : ∀ i, (x i)⁻¹ ∈ Algebra.adjoin (MonoidAlgebra ℤ P)
        (Set.range x ∪ Set.range fun i => (x i)⁻¹) := fun i => Algebra.subset_adjoin (.inr ⟨i, rfl⟩)
    exact mul_mem (Algebra.adjoin_mono Set.subset_union_left h)
      (pow_mem (prod_mem fun i _ => hinv i) N)

/-- A Laurent polynomial in the variables times a power of their product is a polynomial. -/
theorem exists_mul_pow_eq {z : AmbientField P I}
    (hz : z ∈ Algebra.adjoin (MonoidAlgebra ℤ P) (Set.range (AmbientField.var (P := P)) ∪
      Set.range fun i : I => (AmbientField.var i)⁻¹)) :
    ∃ (N : ℕ) (p : MvPolynomial I (MonoidAlgebra ℤ P)),
      z * algebraMap _ _ ((∏ i, X i : MvPolynomial I (MonoidAlgebra ℤ P)) ^ N) =
        algebraMap _ _ p := by
  obtain ⟨N, p, rfl⟩ := (mem_adjoin_iff (fun i => (IsPositive.var i).ne_zero) z).1 hz
  refine ⟨N, p, ?_⟩
  have hX : ∏ i, (AmbientField.var i : AmbientField P I) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => (IsPositive.var i).ne_zero
  rw [map_pow, map_prod]
  have hp : aeval (AmbientField.var (P := P)) p = algebraMap _ (AmbientField P I) p :=
    (aeval_algebraMap_apply (AmbientField P I) (X : I → MvPolynomial I (MonoidAlgebra ℤ P)) p).trans
      (congrArg _ (aeval_X_left_apply p))
  rw [hp]
  exact div_mul_cancel₀ _ (pow_ne_zero _ hX)

/-- `1 / (1 + x_i)` is not a Laurent polynomial in the variables. -/
theorem inv_one_add_var_notMem (i : I) :
    (1 + AmbientField.var i : AmbientField P I)⁻¹ ∉
      Algebra.adjoin (MonoidAlgebra ℤ P) (Set.range (AmbientField.var (P := P)) ∪
        Set.range fun i : I => (AmbientField.var i)⁻¹) := by
  classical
  intro h
  obtain ⟨N, p, hp⟩ := exists_mul_pow_eq h
  have h1 : (1 + AmbientField.var i : AmbientField P I) ≠ 0 :=
    (IsPositive.one.add (.var i)).ne_zero
  have h2 : (∏ i, X i : MvPolynomial I (MonoidAlgebra ℤ P)) ^ N = (1 + X i) * p := by
    refine IsFractionRing.injective _ (AmbientField P I) ?_
    rw [map_mul, ← hp, map_add, map_one, ← mul_assoc]
    exact (one_mul _).symm.trans (congrArg (· * _) (mul_inv_cancel₀ h1).symm)
  have h3 := congrArg (eval (Function.update (1 : I → MonoidAlgebra ℤ P) i (-1))) h2
  rw [map_pow, map_prod, map_mul, map_add, map_one, eval_X, Function.update_self,
    add_neg_cancel, zero_mul] at h3
  refine pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun j _ => ?_) h3
  rw [eval_X]
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

/-- `1 / 2` is not a Laurent polynomial in the variables. -/
theorem inv_two_notMem :
    (2 : AmbientField P I)⁻¹ ∉
      Algebra.adjoin (MonoidAlgebra ℤ P) (Set.range (AmbientField.var (P := P)) ∪
        Set.range fun i : I => (AmbientField.var i)⁻¹) := by
  intro h
  obtain ⟨N, p, hp⟩ := exists_mul_pow_eq h
  have h1 : (2 : AmbientField P I) ≠ 0 := by
    rw [← one_add_one_eq_two]
    exact (IsPositive.one.add .one).ne_zero
  have h2 : (∏ i, X i : MvPolynomial I (MonoidAlgebra ℤ P)) ^ N = 2 * p := by
    refine IsFractionRing.injective _ (AmbientField P I) ?_
    rw [map_mul, ← hp, map_ofNat, ← mul_assoc]
    exact (one_mul _).symm.trans (congrArg (· * _) (mul_inv_cancel₀ h1).symm)
  have h3 := congrArg augmentation h2
  rw [map_pow, map_prod, map_mul, map_ofNat] at h3
  have h4 : ∀ i : I, augmentation (X i : MvPolynomial I (MonoidAlgebra ℤ P)) = 1 := fun i => by
    simp [augmentation]
  simp only [h4, Finset.prod_const_one, one_pow] at h3
  omega

end Laurent

end FurtherTheorems.ExchangePatternsModel
