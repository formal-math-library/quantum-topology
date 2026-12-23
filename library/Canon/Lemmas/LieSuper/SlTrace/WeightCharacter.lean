/-
Weyl's character formula for the general linear Lie algebra.
-/
import Canon.Lemmas.LieSuper.SlTrace.Series
import Canon.Lemmas.LieSuper.SlTrace.WeightRecursion
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Weyl's character formula for `gl_n`

In the group algebra of the integer vectors the product of Weyl's denominator and the character
of an irreducible module of highest weight `ν` is, by Freudenthal's formula, an eigenvector of
the operator `e^d ↦ |ν - c + d|² e^d` (`c` the mean of `0, …, n - 1`).  It is anti-invariant
under permutations and lies below its leading term, hence it is the alternant of `ν + ρ`.

## Main definitions and results

* `SlTrace.weighted`, `SlTrace.denominator`, `SlTrace.weightCharacter`
* `SlTrace.denominator_mul_weightCharacter`: Weyl's character formula.
-/

noncomputable section

open Finset Module Matrix

namespace SlTrace

variable {n : ℕ}

/-- The group algebra of the integer vectors. -/
abbrev WeightAlgebra (n : ℕ) : Type := AddMonoidAlgebra ℂ (Fin n → ℤ)

/-- The exponential of an integer vector. -/
abbrev expWeight (d : Fin n → ℤ) : WeightAlgebra n := AddMonoidAlgebra.single d 1

/-- The multiplication of the coefficients by a function of the exponent. -/
def weighted (φ : (Fin n → ℤ) → ℂ) : WeightAlgebra n →ₗ[ℂ] WeightAlgebra n where
  toFun f := AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (fun d => φ d * f.coeff d)
    (f.coeff.support.finite_toSet.subset fun _ h => Finsupp.mem_support_iff.2
      (right_ne_zero_of_mul h)))
  map_add' f g := AddMonoidAlgebra.ext (Finsupp.ext fun d => by
    simp [Finsupp.ofSupportFinite_coe, mul_add])
  map_smul' r f := AddMonoidAlgebra.ext (Finsupp.ext fun d => by
    simp [Finsupp.ofSupportFinite_coe, mul_left_comm])

/-- The coefficients of the weighted element. -/
theorem coeff_weighted (φ : (Fin n → ℤ) → ℂ) (f : WeightAlgebra n) (d : Fin n → ℤ) :
    (weighted φ f).coeff d = φ d * f.coeff d := rfl

/-- The weighted exponential. -/
theorem weighted_single (φ : (Fin n → ℤ) → ℂ) (d : Fin n → ℤ) (r : ℂ) :
    weighted φ (AddMonoidAlgebra.single d r) = AddMonoidAlgebra.single d (φ d * r) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
  rw [coeff_weighted, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
  rcases eq_or_ne d e with rfl | h <;> simp [*]

/-- The derivation in a coordinate shifted by `u`. -/
abbrev coordWeight (u : Fin n → ℂ) (a : Fin n) : WeightAlgebra n →ₗ[ℂ] WeightAlgebra n :=
  weighted fun d => u a + d a

/-- The multiplication by the square norm of the exponent shifted by `u`. -/
abbrev normWeight (u : Fin n → ℂ) : WeightAlgebra n →ₗ[ℂ] WeightAlgebra n :=
  weighted fun d => ∑ a, (u a + d a) ^ 2

/-- The product rule for an additive weight. -/
theorem weighted_mul {φ φ₁ φ₂ : (Fin n → ℤ) → ℂ} (h : ∀ d e, φ (d + e) = φ₁ d + φ₂ e)
    (f g : WeightAlgebra n) :
    weighted φ (f * g) = weighted φ₁ f * g + f * weighted φ₂ g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]; ring
  | single d r =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; ring
    | single e s =>
      simp only [weighted_single, AddMonoidAlgebra.single_mul_single,
        ← AddMonoidAlgebra.single_add, h]
      congr 1
      ring

/-- The product rule for the square norm. -/
theorem normWeight_mul (u w : Fin n → ℂ) (f g : WeightAlgebra n) :
    normWeight (u + w) (f * g) =
      normWeight u f * g + (2 * ∑ a, coordWeight u a f * coordWeight w a g) +
        f * normWeight w g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂, sum_add_distrib]; ring
  | single d r =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂, sum_add_distrib]; ring
    | single e s =>
      simp only [weighted_single, AddMonoidAlgebra.single_mul_single, two_mul,
        ← sum_add_distrib, ← AddMonoidAlgebra.single_add]
      simp only [← AddMonoidAlgebra.singleAddHom_apply, ← map_sum, ← map_add]
      congr 1
      simp only [sum_mul, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      simp only [Pi.add_apply, Int.cast_add]
      ring

variable (n) in
/-- The vector `0, 1, …, n - 1`. -/
def weylVector : Fin n → ℤ := fun i => (i : ℕ)

variable (n) in
/-- The mean of `0, 1, …, n - 1`, with the opposite sign. -/
def centre : Fin n → ℂ := fun _ => -(((n : ℂ) - 1) / 2)

/-- The shifted exponent of the denominator is the Weyl vector. -/
theorem centre_add_weylVector (i : Fin n) :
    centre n i + (weylVector n i : ℂ) = rhoVector n i := by
  simp [centre, weylVector, rhoVector]
  ring

variable (n) in
/-- The product over the positive roots in Weyl's denominator. -/
def rootProduct (s : Finset (Fin n × Fin n)) : WeightAlgebra n :=
  expWeight (weylVector n) * ∏ p ∈ s, (1 - expWeight (root p.1 p.2))

variable (n) in
/-- Weyl's denominator. -/
def denominator : WeightAlgebra n :=
  rootProduct n (orderedPairs n)

/-- The sum of the larger ends of the pairs is the vector `0, 1, …, n - 1`. -/
theorem sum_single_snd_orderedPairs :
    ∑ p ∈ orderedPairs n, Pi.single p.2 (1 : ℤ) = weylVector n := by
  funext i
  rw [Finset.sum_apply, orderedPairs, sum_filter, Fintype.sum_prod_type]
  have h : ∀ a : Fin n, ∑ b : Fin n, (if a < b then (Pi.single b (1 : ℤ) : Fin n → ℤ) i else 0) =
      if a < i then 1 else 0 := fun a => by
    rw [Fintype.sum_eq_single i fun b hb => by simp [hb.symm]]
    simp
  simp only [h, sum_boole]
  rw [show (univ.filter fun a : Fin n => a < i) = Iio i by ext; simp, Fin.card_Iio]
  rfl

/-- The positive roots sum to twice the Weyl vector. -/
theorem sum_orderedPairs_sub {R : Type*} [CommRing R] (x : Fin n → R) :
    ∑ p ∈ orderedPairs n, (x p.2 - x p.1) =
      ∑ i : Fin n, (2 * ((i : ℕ) : R) - ((n : R) - 1)) * x i := by
  rw [orderedPairs, sum_filter, Fintype.sum_prod_type]
  have e : ∀ a b : Fin n, (if a < b then x b - x a else 0) =
      (if a < b then x b else 0) - if a < b then x a else 0 := fun a b => by split_ifs <;> simp
  simp only [e, sum_sub_distrib]
  rw [sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    show (univ.filter fun a : Fin n => a < i) = Iio i by ext; simp,
    show (univ.filter fun a : Fin n => i < a) = Ioi i by ext; simp, Fin.card_Iio, Fin.card_Ioi,
    Nat.cast_sub (by omega : (i : ℕ) ≤ n - 1), Nat.cast_sub (show 1 ≤ n from i.pos)]
  simp
  ring

/-- Weyl's denominator formula in the group algebra. -/
theorem denominator_eq_sum :
    denominator n = ∑ σ : Equiv.Perm (Fin n),
      AddMonoidAlgebra.single (weylVector n ∘ σ) ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
  have hd := Matrix.det_vandermonde
    (fun i : Fin n => expWeight (Pi.single i (1 : ℤ) : Fin n → ℤ))
  have hL : denominator n = ∏ i : Fin n, ∏ j ∈ Ioi i,
      (expWeight (Pi.single j (1 : ℤ) : Fin n → ℤ) - expWeight (Pi.single i (1 : ℤ))) := by
    have e : ∀ i : Fin n, Ioi i = univ.filter (i < ·) := fun i => by ext; simp
    simp only [e, prod_filter]
    have he : expWeight (weylVector n) =
        ∏ p ∈ orderedPairs n, expWeight (Pi.single p.2 (1 : ℤ) : Fin n → ℤ) := by
      rw [AddMonoidAlgebra.prod_single, prod_const_one, sum_single_snd_orderedPairs]
    rw [← Fintype.prod_prod_type', ← prod_filter, denominator, rootProduct, he,
      ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    simp [mul_sub, AddMonoidAlgebra.single_mul_single, root]
  rw [hL, ← hd, ← Matrix.det_transpose, Matrix.det_apply']
  refine Fintype.sum_congr _ _ fun σ => ?_
  simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, AddMonoidAlgebra.single_pow,
    one_pow, AddMonoidAlgebra.prod_single, prod_const_one]
  rw [← zsmul_eq_mul, AddMonoidAlgebra.smul_single, zsmul_eq_mul, mul_one]
  congr 1
  funext i
  rw [Finset.sum_apply, Fintype.sum_eq_single i]
  · simp [weylVector]
  · intro b hb
    simp [hb.symm]

/-- The denominator is an eigenvector of the square norm. -/
theorem normWeight_denominator :
    normWeight (centre n) (denominator n) = (∑ i, rhoVector n i ^ 2) • denominator n := by
  rw [denominator_eq_sum, map_sum, smul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [weighted_single, AddMonoidAlgebra.smul_single, smul_eq_mul,
    ← Equiv.sum_comp σ fun i => rhoVector n i ^ 2]
  refine congrArg (fun r : ℂ => AddMonoidAlgebra.single _ (r * _)) (sum_congr rfl fun i _ => ?_)
  rw [← centre_add_weylVector]
  rfl

/-- The derivative of the product over a set of roots. -/
theorem coordWeight_rootProduct (u : Fin n → ℂ) (a : Fin n) (s : Finset (Fin n × Fin n)) :
    coordWeight u a (rootProduct n s) = (u a + weylVector n a) • rootProduct n s -
      ∑ p ∈ s, (root p.1 p.2 a : ℂ) • (expWeight (root p.1 p.2) * rootProduct n (s.erase p)) := by
  induction s using Finset.induction_on with
  | empty => simp [rootProduct, weighted_single, AddMonoidAlgebra.smul_single]
  | insert p s hp ih =>
    have hins : rootProduct n (insert p s) = rootProduct n s * (1 - expWeight (root p.1 p.2)) := by
      rw [rootProduct, rootProduct, prod_insert hp]
      ring
    have hone : weighted (fun d : Fin n → ℤ => (d a : ℂ)) (1 - expWeight (root p.1 p.2)) =
        -((root p.1 p.2 a : ℂ) • expWeight (root p.1 p.2)) := by
      rw [map_sub, AddMonoidAlgebra.one_def, weighted_single, weighted_single,
        AddMonoidAlgebra.smul_single]
      simp
    have herase : ∀ q ∈ s, rootProduct n ((insert p s).erase q) =
        rootProduct n (s.erase q) * (1 - expWeight (root p.1 p.2)) := fun q hq => by
      rw [erase_insert_of_ne fun e : p = q => hp (e ▸ hq), rootProduct, rootProduct,
        prod_insert fun h => hp (mem_of_mem_erase h)]
      ring
    rw [hins, weighted_mul (φ₁ := fun d => u a + d a) (φ₂ := fun d => (d a : ℂ))
      (fun d e => by simp [add_assoc]), hone, ih, sum_insert hp, erase_insert hp]
    have hs : ∑ q ∈ s, (root q.1 q.2 a : ℂ) •
        (expWeight (root q.1 q.2) * rootProduct n ((insert p s).erase q)) =
          (∑ q ∈ s, (root q.1 q.2 a : ℂ) • (expWeight (root q.1 q.2) *
            rootProduct n (s.erase q))) * (1 - expWeight (root p.1 p.2)) := by
      rw [sum_mul]
      exact sum_congr rfl fun q hq => by rw [herase q hq, smul_mul_assoc, mul_assoc]
    rw [hs, mul_neg, mul_smul_comm, mul_comm (expWeight (root p.1 p.2)) (rootProduct n s),
      sub_mul, smul_mul_assoc]
    abel

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ V) (ν : Fin n → ℂ)
  (hρ : ∀ x y, ρ (x * y - y * x) = ρ x * ρ y - ρ y * ρ x)

/-- A function vanishing where the weight spaces do has finite support. -/
theorem finite_support_of_weightSpace (hρ : ∀ x y, ρ (x * y - y * x) = ρ x * ρ y - ρ y * ρ x)
    {f : (Fin n → ℤ) → ℂ} (hf : ∀ d, weightSpace ρ ν d = ⊥ → f d = 0) :
    (Function.support f).Finite :=
  (finite_setOf_weightSpace_ne_bot ρ ν hρ).subset fun d hd h => hd (hf d h)

/-- The character: the multiplicities in the group algebra. -/
def weightCharacter : WeightAlgebra n :=
  AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (fun d => (finrank ℂ (weightSpace ρ ν d) : ℂ))
    (finite_support_of_weightSpace ρ ν hρ fun d hd => by simp [hd]))

/-- The coefficients of the character. -/
theorem coeff_weightCharacter (d : Fin n → ℤ) :
    (weightCharacter ρ ν hρ).coeff d = finrank ℂ (weightSpace ρ ν d) := rfl

/-- The traces of a pair of opposite units in the group algebra. -/
def unitsSeries (a b : Fin n) : WeightAlgebra n :=
  AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (unitsTrace ρ ν hρ a b)
    (finite_support_of_weightSpace ρ ν hρ fun _ hd => unitsTrace_eq_zero ρ ν hρ hd))

/-- The derivative along a root. -/
def rootDeriv (p : Fin n × Fin n) : WeightAlgebra n :=
  weighted (fun d => ν p.2 + d p.2 - (ν p.1 + d p.1)) (weightCharacter ρ ν hρ)

/-- The recursion along the strings of a root in the group algebra. -/
theorem one_sub_mul_unitsSeries (p : Fin n × Fin n) :
    (1 - expWeight (root p.1 p.2)) * unitsSeries ρ ν hρ p.2 p.1 = rootDeriv ρ ν hρ p := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun d => ?_)
  rw [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul, rootDeriv, coeff_weighted,
    coeff_weightCharacter, eq_neg_of_add_eq_zero_left (root_add_root p.1 p.2), neg_neg,
    add_comm (root p.2 p.1)]
  exact unitsTrace_sub ρ ν hρ p.2 p.1 d

/-- The derivative along a root in coordinates. -/
theorem rootDeriv_eq_sum (p : Fin n × Fin n) :
    rootDeriv ρ ν hρ p =
      -∑ a, (root p.1 p.2 a : ℂ) • coordWeight ν a (weightCharacter ρ ν hρ) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun d => ?_)
  simp only [rootDeriv, coeff_weighted, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, ← mul_assoc, ← sum_mul, ← neg_mul]
  refine congrArg (· * _) ?_
  simp [root, sub_mul, sum_sub_distrib, Pi.single_apply]

variable (hirr : ∀ W : Submodule ℂ V, (∀ x, ∀ w ∈ W, ρ x w ∈ W) → W = ⊥ ∨ W = ⊤)
  {v : V} (hv : v ≠ 0) (hup : ∀ a b, b < a → ρ (Matrix.single a b 1) v = 0)
  (hwt : v ∈ weightSpace ρ ν 0)
include hirr hv hup hwt

/-- The Casimir element in the group algebra: Freudenthal's formula. -/
theorem normWeight_weightCharacter :
    normWeight ν (weightCharacter ρ ν hρ) +
        ∑ p ∈ orderedPairs n, (2 * unitsSeries ρ ν hρ p.2 p.1 - rootDeriv ρ ν hρ p) =
      casimirValue ν • weightCharacter ρ ν hρ := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun d => ?_)
  simp only [two_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_weighted,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_sub,
    Finsupp.sub_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, rootDeriv,
    coeff_weightCharacter]
  rw [← sum_unitsTrace ρ ν hρ hirr hv hup hwt d]
  have hp : ∀ p : Fin n × Fin n, unitsTrace ρ ν hρ p.2 p.1 d + unitsTrace ρ ν hρ p.2 p.1 d -
      (ν p.2 + d p.2 - (ν p.1 + d p.1)) * finrank ℂ (weightSpace ρ ν d) =
        unitsTrace ρ ν hρ p.2 p.1 d + unitsTrace ρ ν hρ p.1 p.2 d := fun p => by
    rw [← unitsTrace_sub ρ ν hρ, unitsTrace_comm ρ ν hρ p.1 p.2 d]
    ring
  change _ + ∑ p ∈ orderedPairs n, (unitsTrace ρ ν hρ p.2 p.1 d + unitsTrace ρ ν hρ p.2 p.1 d -
    (ν p.2 + d p.2 - (ν p.1 + d p.1)) * finrank ℂ (weightSpace ρ ν d)) = _
  simp only [hp]
  have hab : ∀ a b : Fin n, unitsTrace ρ ν hρ a b d =
      (if a = b then unitsTrace ρ ν hρ a a d else 0) +
        ((if a < b then unitsTrace ρ ν hρ a b d else 0) +
          if b < a then unitsTrace ρ ν hρ a b d else 0) := fun a b => by
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp
    · simp [h, h.ne', h.not_gt]
  conv_rhs => enter [2, a, 2, b]; rw [hab]
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, unitsTrace_self, sum_mul]
  rw [orderedPairs, sum_filter, sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type,
    add_comm (∑ a, ∑ b, if a < b then unitsTrace ρ ν hρ a b d else 0)]
  congr 2
  exact sum_comm

/-- The product of the denominator and the character is an eigenvector of the square norm. -/
theorem normWeight_denominator_mul :
    normWeight (centre n + ν) (denominator n * weightCharacter ρ ν hρ) =
      (∑ i, (ν i + rhoVector n i) ^ 2) • (denominator n * weightCharacter ρ ν hρ) := by
  have hone : ∀ p ∈ orderedPairs n, denominator n =
      rootProduct n ((orderedPairs n).erase p) * (1 - expWeight (root p.1 p.2)) := fun p hp => by
    rw [denominator, rootProduct, rootProduct, ← mul_prod_erase _ _ hp]
    ring
  have hlin : ∀ a, 2 * (centre n a + (weylVector n a : ℂ)) =
      -∑ p ∈ orderedPairs n, (root p.1 p.2 a : ℂ) := fun a => by
    have h := sum_orderedPairs_sub fun i => if i = a then (1 : ℂ) else 0
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at h
    rw [centre_add_weylVector, rhoVector, ← sum_neg_distrib]
    refine (Eq.trans ?_ h.symm).trans (sum_congr rfl fun p _ => ?_)
    · ring
    · simp [root, Pi.single_apply, eq_comm (a := a)]
  set χ := weightCharacter ρ ν hρ
  have hderiv : ∀ a, 2 * coordWeight (centre n) a (denominator n) =
      -∑ p ∈ orderedPairs n, (root p.1 p.2 a : ℂ) •
        ((1 + expWeight (root p.1 p.2)) * rootProduct n ((orderedPairs n).erase p)) := fun a => by
    rw [denominator, coordWeight_rootProduct, mul_sub, mul_smul_comm, two_mul (rootProduct _ _),
      ← two_smul ℂ (rootProduct _ _), smul_smul, mul_comm _ (2 : ℂ), hlin, neg_smul, sum_smul,
      mul_sum, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun p hp => ?_
    have h1 := hone p hp
    rw [denominator] at h1
    rw [mul_smul_comm, ← neg_add', ← smul_add, h1]
    congr 2
    ring
  have hgrad : 2 * ∑ a, coordWeight (centre n) a (denominator n) * coordWeight ν a χ =
      ∑ p ∈ orderedPairs n, (1 + expWeight (root p.1 p.2)) *
        rootProduct n ((orderedPairs n).erase p) * rootDeriv ρ ν hρ p := by
    simp only [mul_sum, ← mul_assoc, hderiv, rootDeriv_eq_sum, neg_mul, sum_mul, mul_neg,
      sum_neg_distrib, smul_mul_assoc, mul_smul_comm]
    exact congrArg Neg.neg sum_comm
  have hcas : ∑ p ∈ orderedPairs n, (1 + expWeight (root p.1 p.2)) *
        rootProduct n ((orderedPairs n).erase p) * rootDeriv ρ ν hρ p =
      denominator n * (casimirValue ν • χ) - denominator n * normWeight ν χ := by
    rw [← normWeight_weightCharacter ρ ν hρ hirr hv hup hwt, ← mul_sub, add_sub_cancel_left,
      mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [hone p hp, ← one_sub_mul_unitsSeries]
    ring
  have hsq : ∑ i, rhoVector n i ^ 2 + casimirValue ν = ∑ i, (ν i + rhoVector n i) ^ 2 := by
    rw [casimirValue, sum_orderedPairs_sub, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [rhoVector]
    ring
  rw [normWeight_mul, normWeight_denominator, hgrad, hcas, ← hsq, add_smul, smul_mul_assoc,
    mul_smul_comm]
  abel

omit hirr hv hup hwt in
/-- The product as an alternating sum of multiplicities. -/
theorem coeff_denominator_mul (e : Fin n → ℤ) :
    (denominator n * weightCharacter ρ ν hρ).coeff e = ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (finrank ℂ (weightSpace ρ ν (e - weylVector n ∘ σ)) : ℂ) := by
  rw [denominator_eq_sum, sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine sum_congr rfl fun σ _ => ?_
  rw [AddMonoidAlgebra.coeff_single_mul_apply, coeff_weightCharacter, neg_add_eq_sub]

omit hirr hv hup hwt in
/-- A reflection of the shifted weight changes the sign of the product. -/
theorem coeff_denominator_mul_reflect {a b : Fin n} (hab : a ≠ b) (e : Fin n → ℤ) (k : ℤ)
    (hk : ν a + e a - (ν b + e b) = k) :
    (denominator n * weightCharacter ρ ν hρ).coeff (e - k • root a b) =
      -(denominator n * weightCharacter ρ ν hρ).coeff e := by
  rw [coeff_denominator_mul, coeff_denominator_mul, ← sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap a b)) _ _ fun σ => ?_
  rw [Equiv.coe_mulRight, map_mul, Equiv.Perm.sign_swap hab, Units.val_mul, Units.val_neg,
    Units.val_one, mul_neg, mul_one, Int.cast_neg, neg_mul, neg_neg]
  have h := finrank_weightSpace_eq ρ ν hρ hab (e - weylVector n ∘ ⇑(σ * Equiv.swap a b))
    (k - (weylVector n (σ b) - weylVector n (σ a))) (by
      simp only [Pi.sub_apply, Function.comp_apply, Equiv.Perm.coe_mul, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      push_cast
      linear_combination hk)
  rw [show e - k • root a b - weylVector n ∘ ⇑σ = e - weylVector n ∘ ⇑(σ * Equiv.swap a b) -
      (k - (weylVector n (σ b) - weylVector n (σ a))) • root a b by
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, Equiv.Perm.coe_mul, root,
      smul_eq_mul]
    rcases eq_or_ne i a with rfl | ha
    · simp [hab]
      ring
    rcases eq_or_ne i b with rfl | hb
    · simp [ha]
      ring
    · simp [ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb], h]

/-- The exponents of the product lie below the vector `0, 1, …, n - 1`. -/
theorem sub_mem_lowerCone_of_coeff_ne_zero {e : Fin n → ℤ}
    (he : (denominator n * weightCharacter ρ ν hρ).coeff e ≠ 0) :
    e - weylVector n ∈ lowerCone n := by
  rw [coeff_denominator_mul] at he
  obtain ⟨σ, -, hσ⟩ := exists_ne_zero_of_sum_ne_zero he
  have hd := mem_lowerCone_of_weightSpace_ne_bot ρ ν hρ hirr hv hup hwt (d := e - weylVector n ∘ σ)
    fun h => right_ne_zero_of_mul hσ (by simp [h])
  have hs : weylVector n ∘ σ - weylVector n ∈ lowerCone n := by
    have hne : (denominator n).coeff (weylVector n ∘ σ) ≠ 0 := by
      rw [denominator_eq_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      simp only [AddMonoidAlgebra.coeff_single]
      rw [Fintype.sum_eq_single σ fun τ hτ => Finsupp.single_eq_of_ne fun h => hτ (Equiv.ext
          fun i => Fin.ext (by simpa [weylVector] using congrFun h.symm i))]
      simp
    by_contra hcon
    refine hne ?_
    have hP : ∏ p ∈ orderedPairs n, (1 - expWeight (root p.1 p.2)) =
        AddMonoidAlgebra.mapDomainRingHom ℂ (lowerCone n).subtype
          (∏ p ∈ (orderedPairs n).attach, (1 - AddMonoidAlgebra.single
            (⟨_, root_mem_lowerCone (mem_filter.1 p.2).2⟩ : lowerCone n) 1)) := by
      rw [map_prod, ← prod_attach]
      refine prod_congr rfl fun p _ => ?_
      rw [map_sub, map_one]
      simp
    rw [denominator, rootProduct, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, hP,
      neg_add_eq_sub]
    exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨x, hx⟩ => hcon (by rw [← hx]; exact x.2)
  have h := add_mem hd hs
  rwa [sub_add_sub_cancel] at h

/-- The leading coefficient of the product is one. -/
theorem coeff_denominator_mul_weylVector :
    (denominator n * weightCharacter ρ ν hρ).coeff (weylVector n) = 1 := by
  rw [coeff_denominator_mul, Fintype.sum_eq_single 1]
  · rw [Equiv.Perm.coe_one, Function.comp_id, sub_self,
      weightSpace_zero_eq_span ρ ν hρ hirr hv hup hwt, finrank_span_singleton hv]
    simp
  intro σ hσ
  have hbot : weightSpace ρ ν (weylVector n - weylVector n ∘ σ) = ⊥ := by
    by_contra hbot
    have hd := mem_lowerCone_of_weightSpace_ne_bot ρ ν hρ hirr hv hup hwt hbot
    have hs : StrictMono (weylVector n) := fun i j h => by simpa [weylVector] using h
    obtain ⟨h1, h2⟩ := pairing_of_mem_lowerCone hs hd
    have h3 : ∑ i, (weylVector n - weylVector n ∘ σ) i * weylVector n i =
        ∑ i, (weylVector n i - weylVector n (σ i)) * weylVector n i := rfl
    have h4 : 2 * ∑ i, (weylVector n i - weylVector n (σ i)) * weylVector n i =
        ∑ i, (weylVector n i - weylVector n (σ i)) ^ 2 := by
      have h5 := Equiv.sum_comp σ fun i => weylVector n i ^ 2
      simp only [sub_sq, sub_mul, sum_sub_distrib, sum_add_distrib] at h5 ⊢
      rw [h5, sum_congr rfl fun i _ => mul_comm (weylVector n (σ i)) (weylVector n i)]
      simp only [mul_assoc, ← mul_sum, sq]
      ring
    have h6 : 0 ≤ ∑ i, (weylVector n i - weylVector n (σ i)) ^ 2 :=
      sum_nonneg fun i _ => sq_nonneg _
    have h7 := h2 (by omega)
    exact hσ (Equiv.ext fun i => Fin.ext (by
      have h := congrFun h7 i
      simp [weylVector] at h ⊢
      omega))
  rw [hbot, finrank_bot, Nat.cast_zero, mul_zero]

/-- **Weyl's character formula**: for `ν + rhoVector n = c + l` with `l` strictly increasing the
product of the denominator and the character is the alternant of `l`. -/
theorem denominator_mul_weightCharacter {c : ℂ} {l : Fin n → ℤ} (hl : StrictMono l)
    (hc : ∀ i, ν i + rhoVector n i = c + l i) :
    denominator n * weightCharacter ρ ν hρ = ∑ σ : Equiv.Perm (Fin n),
      AddMonoidAlgebra.single (l ∘ σ - l + weylVector n) ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
  set G : (Fin n → ℤ) → ℂ := fun y =>
    (denominator n * weightCharacter ρ ν hρ).coeff (y - l + weylVector n) with hG
  have hswap : ∀ (y : Fin n → ℤ) {a b}, a ≠ b → G (y ∘ Equiv.swap a b) = -G y := by
    intro y a b hab
    rw [hG]
    dsimp only
    rw [← coeff_denominator_mul_reflect ρ ν hρ hab (y - l + weylVector n) (y a - y b) (by
      have ha := hc a
      have hb := hc b
      rw [← centre_add_weylVector] at ha hb
      simp only [centre] at ha hb
      simp only [Pi.add_apply, Pi.sub_apply]
      push_cast
      linear_combination ha - hb)]
    refine congrArg _ (funext fun i => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Function.comp_apply, root, smul_eq_mul]
    rcases eq_or_ne i a with rfl | ha
    · simp [hab]
      ring
    rcases eq_or_ne i b with rfl | hb
    · simp [ha]
      ring
    · simp [ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]
  have hperm : ∀ (σ : Equiv.Perm (Fin n)) y, G (y ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * G y := by
    intro σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul f a b hab ih =>
      intro y
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ih, hswap y hab, map_mul,
        Equiv.Perm.sign_swap hab]
      simp
  have hlead : ∀ y, Monotone y → G y ≠ 0 → y = l := by
    intro y hy hne
    have hsy : StrictMono y := hy.strictMono_of_injective fun a b hab => by
      by_contra h
      have h1 := hswap y h
      rw [show y ∘ Equiv.swap a b = y from funext fun i => by
        simp only [Function.comp_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all] at h1
      exact hne (self_eq_neg.1 h1)
    have hz : y - l ∈ lowerCone n := by
      have h := sub_mem_lowerCone_of_coeff_ne_zero ρ ν hρ hirr hv hup hwt hne
      rwa [add_sub_cancel_right] at h
    have hnorm : ∑ i, (c + y i) ^ 2 = ∑ i, (c + l i) ^ 2 := by
      have h := congrArg (fun f : WeightAlgebra n => f.coeff (y - l + weylVector n))
        (normWeight_denominator_mul ρ ν hρ hirr hv hup hwt)
      rw [coeff_weighted, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at h
      refine Eq.trans ?_ ((mul_right_cancel₀ hne h).trans (sum_congr rfl fun i _ => by rw [hc]))
      refine sum_congr rfl fun i _ => ?_
      have hi := hc i
      rw [← centre_add_weylVector] at hi
      simp only [Pi.add_apply, Pi.sub_apply]
      push_cast
      linear_combination (c + y i + (centre n i + ν i + (y i - l i + weylVector n i))) * (-hi)
    have h0 := sum_eq_zero_of_mem_lowerCone hz
    have h1 : ((∑ i, (y - l) i * (y + l) i : ℤ) : ℂ) = 0 := by
      have h0' : ∑ i, ((y i : ℂ) - l i) = 0 := by exact_mod_cast h0
      have hdiff : ∑ i, ((c + y i) ^ 2 - (c + l i) ^ 2) =
          2 * c * ∑ i, ((y i : ℂ) - l i) + ∑ i, ((y i : ℂ) - l i) * (y i + l i) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      rw [sum_sub_distrib, hnorm, sub_self, h0', mul_zero, zero_add] at hdiff
      push_cast [Pi.sub_apply, Pi.add_apply]
      exact hdiff.symm
    exact sub_eq_zero.1 ((pairing_of_mem_lowerCone (hsy.add hl) hz).2 (Int.cast_eq_zero.1 h1))
  refine AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single]
  obtain ⟨y, rfl⟩ : ∃ y, e = y - l + weylVector n := ⟨e + l - weylVector n, by abel⟩
  change G y = _
  have hinj : ∀ σ : Equiv.Perm (Fin n), y - l + weylVector n = l ∘ σ - l + weylVector n →
      y = l ∘ σ := fun σ h => sub_left_injective (add_left_injective _ h)
  have hsort : G y ≠ 0 → y = l ∘ ⇑(Tuple.sort y)⁻¹ := fun h => by
    have h1 := hperm (Tuple.sort y) y
    have h2 := hlead _ (Tuple.monotone_sort y) fun h0 => h (by
      rw [h1] at h0
      exact (mul_eq_zero.1 h0).resolve_left (Int.cast_ne_zero.2 (Units.ne_zero _)))
    funext i
    simpa using congrFun h2 ((Tuple.sort y)⁻¹ i)
  by_cases hex : ∃ σ : Equiv.Perm (Fin n), y = l ∘ σ
  · obtain ⟨σ, rfl⟩ := hex
    rw [hperm, Fintype.sum_eq_single σ fun τ hτ => Finsupp.single_eq_of_ne fun h =>
      hτ (Equiv.ext fun i => hl.injective (congrFun (hinj τ h).symm i))]
    rw [show G l = 1 from by
      simp only [hG, sub_self, zero_add]
      exact coeff_denominator_mul_weylVector ρ ν hρ hirr hv hup hwt]
    simp
  · rw [Fintype.sum_eq_zero _ fun σ => Finsupp.single_eq_of_ne fun h => hex ⟨σ, hinj σ h⟩]
    by_contra h
    exact hex ⟨_, hsort h⟩

end SlTrace

end
