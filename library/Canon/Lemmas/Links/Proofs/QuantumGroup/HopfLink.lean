/-
The values of the Hopf link and of the chains of unknots at a level of SU(n).
-/
import Canon.Lemmas.Links.Proofs.QuantumGroup.AlternatingCharacter
import Canon.Lemmas.Links.Proofs.QuantumGroup.ConnectionIndex
import Canon.Lemmas.Links.Proofs.QuantumGroup.LevelWeights
import Canon.Lemmas.QuantumInvariant.TypeACabling.Weights
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.LevelDictionary
import Canon.Published.QuantumGroup.HopfLink

/-!
# The Hopf link and the chains of unknots at a level of `SU(n)`

`Canon.CartanDatum.suHopfValue` and `Canon.CartanDatum.suChainValue` are the values of the Hopf link
and of a chain of unknots for `SU(n)` at the level `k`. They are built from the characters and the
quantum dimensions of the Weyl modules. `Published.QuantumGroup.hopfLinkValue` and
`Published.QuantumGroup.chainLinkValue` are given by alternating sums over the Weyl group, for any
Cartan datum and any root `s` of the parameter. By Weyl's character formula the first are the second
for the Cartan datum of type `A_(n-1)` and `s = exp (πi / (n (k + n)))`.

## Main results

* `Published.Links.HopfLink.hopfLinkValue_eq`: the values of the Hopf link agree, for all `n`.
* `Published.Links.HopfLink.chainLinkValue_eq`: the values of the chains agree, for `n ≥ 2`.
* `Published.Links.HopfLink.chainLinkValue_of_le_one`: for `n ≤ 1`, where no simple Lie algebra is
  meant, the two values of a chain of several unknots are `0` and `1`.
-/

open QuantumGroup Canon.LusztigSpecialisation

namespace Published.Links.HopfLink

open QuantumGroup.CartanDatum (typeA isFiniteType_typeA index_typeA)
open Canon.CartanDatum (levelRoot suLevelRoot suHopfValue suTwistValue suChainValue
  suQuantumDimension levelCharacter kirbyLevelRoot alternatingCharacter weylVector)

/-- In type `A` the denominator of the invariant form on the weights is the index of the root
lattice. -/
theorem weightDenominator_eq_connectionIndex (m : ℕ) :
    (Canon.CartanDatum.typeA m).weightDenominator =
      (Canon.CartanDatum.typeA m).connectionIndex := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h : (Canon.CartanDatum.typeA 0).connectionIndex = 1 :=
      (ConnectionIndex.connectionIndex_eq_natAbs (typeA 0)).trans (by
        rw [CartanDatum.index, Matrix.det_isEmpty, Int.natAbs_one])
    exact (Nat.dvd_one.1 (h ▸ (Canon.CartanDatum.TypeA.isFiniteType
      (m := 0)).weightDenominator_dvd_connectionIndex)).trans h.symm
  · have : NeZero m := ⟨hm.ne'⟩
    exact Canon.CartanDatum.TypeA.weightDenominator_eq_connectionIndex

/-- In type `A` the denominator of the invariant form on the weights is the determinant of the
Cartan matrix. -/
theorem weightDenominator_eq_index (m : ℕ) :
    ((Canon.CartanDatum.typeA m).weightDenominator : ℤ) = (typeA m).index := by
  rw [← ConnectionIndex.connectionIndex_eq_of_isFiniteType _ (isFiniteType_typeA m)]
  exact congrArg Nat.cast (weightDenominator_eq_connectionIndex m)

/-- The quotient of the two numbers is `1`. -/
theorem index_div_weightDenominator (m : ℕ) :
    (typeA m).index / ((typeA m).toOther.weightDenominator : ℤ) = 1 := by
  refine (congrArg _ (weightDenominator_eq_index m)).trans (Int.ediv_self ?_)
  exact ((typeA m).index_pos (isFiniteType_typeA m)).ne'

variable {n k : ℕ}

/-- The root of the level `k` of `SU(n)` is `exp (πi / (n (k + n)))`. -/
theorem val_suLevelRoot (hn : 1 ≤ n) :
    (suLevelRoot n k : ℂ) = Complex.exp (Real.pi * Complex.I / (n * (k + n))) := by
  have h : ((Canon.CartanDatum.typeA (n - 1)).weightDenominator : ℤ) = n := by
    rw [weightDenominator_eq_index, index_typeA]
    omega
  rw [suLevelRoot, levelRoot, Units.val_mk0, Nat.cast_injective h, Nat.cast_add, mul_comm (n : ℂ)]

/-- The root of the `R`-matrix at the root of the level is that root itself. -/
theorem rMatrixRoot_suLevelRoot :
    (Canon.CartanDatum.typeA (n - 1)).rMatrixRoot (suLevelRoot n k) = suLevelRoot n k := by
  rw [Canon.CartanDatum.rMatrixRoot, ← weightDenominator_eq_connectionIndex,
    Nat.div_self Canon.CartanDatum.weightDenominator_pos, pow_one]

/-- The two roots of a level agree in type `A`. -/
theorem kirbyLevelRoot_eq :
    (Canon.CartanDatum.typeA (n - 1)).kirbyLevelRoot (k + n) = suLevelRoot n k :=
  Units.ext (by
    rw [suLevelRoot, kirbyLevelRoot, levelRoot, Units.val_mk0, Units.val_mk0,
      weightDenominator_eq_connectionIndex])

/-- The alternating sums over the Weyl group of type `A` agree, with the same root. -/
theorem alternatingCharacter_eq (s : ℂˣ) (x y : Fin (n - 1) → ℤ) :
    (Canon.CartanDatum.typeA (n - 1)).alternatingCharacter s x y =
      QuantumGroup.sMatrixNumerator (typeA (n - 1)) s x y := by
  rw [← AlternatingCharacter.alternatingCharacter_eq_sMatrixNumerator, index_div_weightDenominator,
    zpow_one]
  rfl

/-- The alternating sum at `ρ` and `ρ` is not zero at the root of a level. -/
theorem alternatingCharacter_weylVector_ne_zero :
    (Canon.CartanDatum.typeA (n - 1)).alternatingCharacter (suLevelRoot n k)
      (Canon.CartanDatum.typeA (n - 1)).weylVector
      (Canon.CartanDatum.typeA (n - 1)).weylVector ≠ 0 := by
  rcases le_or_gt n 1 with hn | hn
  · have : IsEmpty (Fin (n - 1)) := by
      rw [Nat.sub_eq_zero_of_le hn]
      infer_instance
    have : Subsingleton (Canon.CartanDatum.typeA (n - 1)).weightLattice.weylGroup :=
      ⟨fun v w => Subtype.ext (LinearEquiv.ext fun _ => Subsingleton.elim _ _)⟩
    rw [alternatingCharacter, finsum_eq_single _ 1 fun w hw => absurd (Subsingleton.elim w 1) hw]
    refine mul_ne_zero ?_ ((Group.isUnit _).map _).ne_zero
    rw [OneMemClass.coe_one, map_one, Units.val_one, Int.cast_one]
    exact one_ne_zero
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    have : NeZero (1 + m) := ⟨by omega⟩
    have h := Canon.CartanDatum.alternatingCharacter_proj (m := 1 + m) (k := k)
      (Canon.staircaseWeight (1 + m + 1)) (Canon.staircaseWeight (1 + m + 1))
    rw [Canon.CartanDatum.proj_staircaseWeight, Canon.levelPairing_neg_staircase] at h
    rw [← rMatrixRoot_suLevelRoot]
    exact fun h0 => mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _))
      Canon.CartanDatum.levelPairing_staircase_self_ne_zero (h.symm.trans h0)

/-- The quantum dimension is a quotient of two alternating sums. -/
theorem suQuantumDimension_mul (b : Fin (n - 1) → ℕ) :
    suQuantumDimension n k b * (Canon.CartanDatum.typeA (n - 1)).alternatingCharacter
        (suLevelRoot n k) (Canon.CartanDatum.typeA (n - 1)).weylVector
        (Canon.CartanDatum.typeA (n - 1)).weylVector =
      (Canon.CartanDatum.typeA (n - 1)).alternatingCharacter (suLevelRoot n k)
        (Canon.CartanDatum.typeA (n - 1)).weylVector
        ((fun i => (b i : ℤ)) + (Canon.CartanDatum.typeA (n - 1)).weylVector) := by
  have hfin : (Canon.CartanDatum.typeA (n - 1)).IsFiniteType :=
    Canon.CartanDatum.TypeA.isFiniteType
  have := finite_weylModule_of_isFiniteType
    (ζ := (Canon.CartanDatum.typeA (n - 1)).quantumParameter (suLevelRoot n k)) hfin b
  have h := trace_pivotalElement_eq_weightedCharacterSum hfin (hfin.rMatrixRoot_pow
    (suLevelRoot n k)) (isTypeOne_weylModule (Canon.CartanDatum.typeA (n - 1)) _ b)
  rw [rMatrixRoot_suLevelRoot] at h
  rw [← weightedCharacterSum_mul_alternatingCharacter hfin b _ _, ← h]
  rfl

/-- **The Hopf link.**  For all `n`, `k`, `a` and `b` the value `Canon.CartanDatum.suHopfValue` of
the Hopf link with the weights `a` and `b` at the level `k` of `SU(n)` is the value
`Published.QuantumGroup.hopfLinkValue` for the Cartan datum of type `A_(n-1)` at the root of the
level. -/
theorem hopfLinkValue_eq (a b : Fin (n - 1) → ℕ) :
    QuantumGroup.hopfLinkValue (typeA (n - 1)) (suLevelRoot n k) (fun i => (a i : ℤ))
      (fun i => (b i : ℤ)) = suHopfValue n k a b := by
  have hfin : (Canon.CartanDatum.typeA (n - 1)).IsFiniteType :=
    Canon.CartanDatum.TypeA.isFiniteType
  have h := weightedCharacterSum_mul_alternatingCharacter
    (ζ := (Canon.CartanDatum.typeA (n - 1)).quantumParameter
      ((Canon.CartanDatum.typeA (n - 1)).kirbyLevelRoot (k + n))) hfin a
    ((Canon.CartanDatum.typeA (n - 1)).rMatrixRoot
      ((Canon.CartanDatum.typeA (n - 1)).kirbyLevelRoot (k + n)))
    ((fun i => (b i : ℤ)) + (Canon.CartanDatum.typeA (n - 1)).weylVector)
  rw [hfin.rMatrixRoot_kirbyLevelRoot] at h
  rw [QuantumGroup.hopfLinkValue, ← alternatingCharacter_eq, ← alternatingCharacter_eq]
  refine (div_eq_iff alternatingCharacter_weylVector_ne_zero).2 ?_
  rw [suHopfValue, mul_assoc, suQuantumDimension_mul, levelCharacter,
    hfin.rMatrixRoot_kirbyLevelRoot, hfin.alternatingCharacter_comm (weylVector _)]
  exact (hfin.alternatingCharacter_comm _ _).trans h.symm

/-- The value of the Hopf link is symmetric in the two weights. -/
theorem suHopfValue_comm (a b : Fin (n - 1) → ℕ) :
    suHopfValue n k a b = suHopfValue n k b a := by
  rw [← hopfLinkValue_eq, ← hopfLinkValue_eq, QuantumGroup.hopfLinkValue,
    QuantumGroup.hopfLinkValue, ← alternatingCharacter_eq,
    Canon.CartanDatum.IsFiniteType.alternatingCharacter_comm Canon.CartanDatum.TypeA.isFiniteType,
    alternatingCharacter_eq]

/-- If one of the weights is zero, the value of the Hopf link is the quantum dimension of the
other. -/
theorem hopfLinkValue_zero (b : Fin (n - 1) → ℕ) :
    QuantumGroup.hopfLinkValue (typeA (n - 1)) (suLevelRoot n k) (fun i => (b i : ℤ)) 0 =
      suQuantumDimension n k b := by
  rw [QuantumGroup.hopfLinkValue, zero_add, ← alternatingCharacter_eq, ← alternatingCharacter_eq]
  refine (div_eq_iff alternatingCharacter_weylVector_ne_zero).2 ?_
  rw [suQuantumDimension_mul]
  exact Canon.CartanDatum.TypeA.isFiniteType.alternatingCharacter_comm _ _

/-- The twist `Canon.CartanDatum.suTwistValue` of a weight at the level `k` of `SU(n)` is the twist
`QuantumGroup.CartanDatum.twistScalar` at the root of the level. -/
theorem twistScalar_eq (a : Fin (n - 1) → ℕ) :
    (CartanDatum.twistScalar (typeA (n - 1)) (suLevelRoot n k) fun i => (a i : ℤ) : ℂ) =
      suTwistValue n k a := by
  have h := AlternatingCharacter.index_div_mul_weightExponent (isFiniteType_typeA (n - 1))
    (fun i => (a i : ℤ)) ((fun i => (a i : ℤ)) + 2 • (typeA (n - 1)).rho)
  rw [index_div_weightDenominator, one_mul] at h
  rw [suTwistValue, rMatrixRoot_suLevelRoot, CartanDatum.twistScalar, ← h, weylTwistExponent,
    ← two_mul_weightExponent_weylVector Canon.CartanDatum.TypeA.isFiniteType]
  congr 2
  show ((Canon.CartanDatum.typeA (n - 1)).symmetriserGcd : ℤ) *
    (Canon.CartanDatum.typeA (n - 1)).weightExponent _
      (_ + 2 • (Canon.CartanDatum.typeA (n - 1)).weylVector) = _
  rw [two_nsmul, Canon.CartanDatum.weightExponent_add_right,
    Canon.CartanDatum.weightExponent_add_right]
  ring

/-- The square of the parameter has the order `k + n`. -/
theorem orderOf_suLevelRoot (hn : 1 ≤ n) :
    orderOf (suLevelRoot n k ^ (2 * (typeA (n - 1)).index)) = k + n := by
  have hfin : (Canon.CartanDatum.typeA (n - 1)).IsFiniteType :=
    Canon.CartanDatum.TypeA.isFiniteType
  have h := Canon.CartanDatum.orderOf_kirbyLevelRoot_pow (ℓ := k + n)
    hfin.connectionIndex_pos.ne' (by omega)
  rw [kirbyLevelRoot_eq, ← weightDenominator_eq_connectionIndex] at h
  rw [← weightDenominator_eq_index]
  exact h

/-- For `n ≥ 2` the weights of the alcove are the weights of level at most `k`. -/
theorem alcove_eq (hn : 2 ≤ n) :
    (typeA (n - 1)).alcove (orderOf (suLevelRoot n k ^ (2 * (typeA (n - 1)).index))) =
      (fun w i => (w i : ℤ)) '' (Canon.CartanDatum.levelWeights n k : Set (Fin (n - 1) → ℕ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h : (typeA (m + 2 - 1)).lacingNumber = 1 :=
    CartanDatum.lacingNumber_of_cartan_eq_A (C := typeA (m + 1)) rfl
  rw [orderOf_suLevelRoot (by omega), ← LevelWeights.levelWeights_eq hn,
    CartanDatum.levelWeights_eq_alcoveLong, CartanDatum.alcove, h, if_pos (one_dvd _), Nat.div_one,
    CartanDatum.alcoveLong, CartanDatum.typeA_dualCoxeterNumber]
  rfl

/-- **Chains of unknots.**  For `n ≥ 2`, all `k`, all framings `l` and all `b` the value
`Canon.CartanDatum.suChainValue` of a chain hanging from a component of weight `b` at the level `k`
of `SU(n)` is the value `Published.QuantumGroup.chainLinkValue` for the Cartan datum of type
`A_(n-1)` at the root of the level. -/
theorem chainLinkValue_eq (hn : 2 ≤ n) (l : List ℤ) (b : Fin (n - 1) → ℕ) :
    QuantumGroup.chainLinkValue (typeA (n - 1)) (suLevelRoot n k) l (fun i => (b i : ℤ)) =
      suChainValue n k l b := by
  induction l generalizing b with
  | nil => rw [QuantumGroup.chainLinkValue, suChainValue, hopfLinkValue_zero]
  | cons a l ih =>
    rw [QuantumGroup.chainLinkValue, suChainValue, alcove_eq hn, finsum_mem_image,
      finsum_mem_coe_finset]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [ih, hopfLinkValue_eq, suHopfValue_comm, Units.val_zpow_eq_zpow_val, twistScalar_eq,
        mul_comm (suTwistValue n k c ^ a)]
    · exact fun v _ w _ h => funext fun i => Nat.cast_injective (congrFun h i)

/-- For `n ≤ 1` the Cartan datum of type `A_(n-1)` has no simple root. Then
`Published.QuantumGroup.chainLinkValue` is a sum over the empty set as soon as the chain has two
unknots, and `Canon.CartanDatum.suChainValue` has the single summand `1`. -/
theorem chainLinkValue_of_le_one (hn : n ≤ 1) (a : ℤ) (l : List ℤ) (b : Fin (n - 1) → ℕ) :
    QuantumGroup.chainLinkValue (typeA (n - 1)) (suLevelRoot n k) (a :: l) (fun i => (b i : ℤ)) =
        0 ∧ suChainValue n k (a :: l) b = 1 := by
  have hI : IsEmpty (Fin (n - 1)) := by
    rw [Nat.sub_eq_zero_of_le hn]
    infer_instance
  have hdim (c : Fin (n - 1) → ℕ) : suQuantumDimension n k c = 1 := by
    refine mul_right_cancel₀ alternatingCharacter_weylVector_ne_zero
      ((suQuantumDimension_mul c).trans ?_)
    rw [one_mul]
    exact congrArg _ (Subsingleton.elim _ _)
  have hhopf (c d : Fin (n - 1) → ℕ) : suHopfValue n k c d = 1 := by
    rw [← hopfLinkValue_eq, Subsingleton.elim (fun i => (d i : ℤ)) 0, hopfLinkValue_zero, hdim]
  have htwist (c : Fin (n - 1) → ℕ) : suTwistValue n k c = 1 := by
    rw [← twistScalar_eq, CartanDatum.twistScalar, CartanDatum.scaledWeightForm_eq_sum]
    simp
  refine ⟨?_, ?_⟩
  · have h (m : ℕ) : (typeA (n - 1)).alcove m = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx => ?_
      rw [CartanDatum.alcove] at hx
      split_ifs at hx <;> exact hI.elim (Classical.choice hx.2.1.1)
    rw [QuantumGroup.chainLinkValue, h, finsum_mem_empty]
  · suffices h : ∀ l c, suChainValue n k l c = 1 from h _ _
    intro l
    induction l with
    | nil => exact hdim
    | cons a l ih =>
      intro c
      rw [suChainValue, LevelWeights.levelWeights_eq_singleton hn, Finset.sum_singleton, ih, hhopf,
        htwist, one_zpow, mul_one, mul_one]

end Published.Links.HopfLink
