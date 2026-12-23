/-
Symmetric pairs of `sl₂`, `sl₃` and `sl₄`.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.NaturalModule
import Canon.Lemmas.QuantumGroup.KMatrix.Xi
import Canon.Lemmas.QuantumGroup.SymmetricPair.LongestWord
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.QuantumGroup.SymmetricPair

/-!
# Small symmetric pairs

The data of the symmetric pairs of `sl₂` with `X` empty and with `X = I`, of the pair of `sl₃` with
`X` empty and the exchange of the nodes, and of the pair of `sl₄` with `X` the middle node and the
exchange of the ends.

* `FurtherTheorems.SmallPairs.longestWordOf_empty`,
  `FurtherTheorems.SmallPairs.longestWordOf_singleton`: the words of `w_X`.
* `FurtherTheorems.SmallPairs.isTwistingCharacter_empty`,
  `FurtherTheorems.SmallPairs.isTwistingCharacter_full`,
  `FurtherTheorems.SmallPairs.isTwistingCharacter_two`,
  `FurtherTheorems.SmallPairs.isTwistingCharacter_three`: twisting characters.
* `FurtherTheorems.SmallPairs.scaledWeightForm_empty`,
  `FurtherTheorems.SmallPairs.scaledWeightForm_full`: the form in the functional equation of `ξ`.
* `FurtherTheorems.SmallPairs.pairing_satakeTheta`,
  `FurtherTheorems.SmallPairs.pairing_satakeTheta_two`,
  `FurtherTheorems.SmallPairs.pairing_satakeTheta_three`: the numbers `(α_i, Θ α_i)`.
* `FurtherTheorems.SmallPairs.ratTwo_index_pow_ne_one`,
  `FurtherTheorems.SmallPairs.exists_transcendental`: parameters that are no roots of unity.
-/

namespace FurtherTheorems.SmallPairs

open QuantumGroup CartanDatum

section General

variable {I : Type*} {C : CartanDatum I}

/-- The empty word is the longest word in the empty set. -/
theorem isLongestWordIn_empty : C.IsLongestWordIn ∅ [] :=
  ⟨by simp, C.isReducedWord_nil, fun w hw _ => by
    rw [List.eq_nil_iff_forall_not_mem.2 fun i hi => hw i hi]⟩

/-- The one-letter word is the longest word in the set of one index. -/
theorem isLongestWordIn_singleton (i : I) : C.IsLongestWordIn {i} [i] := by
  refine ⟨by simp, C.isReducedWord_singleton i, fun w hw hred => ?_⟩
  rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩
  · exact Nat.zero_le _
  · exact le_rfl
  · obtain rfl : a = i := hw a (by simp)
    obtain rfl : b = a := hw b (by simp)
    exact absurd hred (C.not_isReducedWord_of_adjacent [] _ _)

/-- The word of `w_X` for `X = ∅`. -/
theorem longestWordOf_empty : C.longestWordOf ∅ = [] :=
  List.eq_nil_iff_forall_not_mem.2
    (C.isLongestWordIn_longestWordOf ⟨_, isLongestWordIn_empty⟩).1

/-- The word of `w_X` for `X` one index. -/
theorem longestWordOf_singleton (i : I) : C.longestWordOf {i} = [i] := by
  have h := C.isLongestWordIn_longestWordOf ⟨_, isLongestWordIn_singleton i⟩
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (h.length_eq (isLongestWordIn_singleton i))
  rw [ha, show a = i from h.1 a (by simp [ha])]

/-- `Θ α_i = -α_(τ i)` for `X = ∅`. -/
theorem satakeTheta_empty (τ : Equiv.Perm I) (i : I) :
    C.satakeTheta ∅ τ (Finsupp.single i 1) = -Finsupp.single (τ i) 1 := by
  simp [satakeTheta, thetaWord, longestWordOf_empty]

end General

/-- The constant `1` is a twisting character for `X = ∅`. -/
theorem isTwistingCharacter_empty {k : Type*} [Field k] :
    (typeA 1).IsTwistingCharacter ∅ 1 fun _ => (1 : k) :=
  ⟨⟨⟨fun _ _ => rfl⟩, fun _ => rfl, fun _ => Iff.rfl, ⟨_, isLongestWordIn_empty⟩,
    fun _ _ _ h => absurd h (Set.notMem_empty _), fun w hw i _ _ => by
      rw [List.eq_nil_iff_forall_not_mem.2 hw.1]
      exact ⟨0, rfl⟩⟩, fun _ => one_ne_zero, fun _ _ => rfl, fun _ _ h => absurd rfl h⟩

/-- The constant `1` is a twisting character for `X = I`. -/
theorem isTwistingCharacter_full {k : Type*} [Field k] :
    (typeA 1).IsTwistingCharacter {0} 1 fun _ => (1 : k) := by
  refine ⟨⟨⟨fun _ _ => rfl⟩, fun _ => rfl, fun _ => Iff.rfl, ⟨_, isLongestWordIn_singleton 0⟩,
    fun w hw j hj => ?_, fun _ _ i hi => absurd (Subsingleton.elim i 0) hi⟩,
    fun _ => one_ne_zero, fun _ _ => rfl, fun i hi => absurd (Subsingleton.elim i 0) hi⟩
  obtain rfl : j = 0 := hj
  rw [hw.wordProd_eq (isLongestWordIn_singleton 0), ← Finsupp.single_neg]
  exact (typeA 1).rootLatticeReflection_single_self 0 1

/-- For `X = I` the map `Θ` is the identity on the weights. -/
theorem satakeThetaWeight_full (x : Fin 1 → ℤ) :
    (typeA 1).satakeThetaWeight 1 ((typeA 1).longestWordOf {0}) x = x := by
  rw [longestWordOf_singleton]
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  change -(x 0 - x 0 * 2) = x 0
  ring

/-- For `X = I` the map `Θ` is the identity on the roots. -/
theorem satakeTheta_full :
    (typeA 1).satakeTheta {0} 1 (Finsupp.single 0 1) = Finsupp.single 0 1 := by
  have h := isTwistingCharacter_full (k := ℚ)
  exact h.1.thetaWord_single_of_mem
    (isLongestWordIn_longestWordOf _ h.1.exists_isLongestWordIn) rfl

/-- For `X = I` the map `Θ` is the identity, and `D (x, y) = x y`. -/
theorem scaledWeightForm_full (x y : Fin 1 → ℤ) :
    (typeA 1).scaledWeightForm (x + (typeA 1).satakeThetaWeight 1
      ((typeA 1).longestWordOf {0}) x) y = 2 * x 0 * y 0 := by
  rw [satakeThetaWeight_full]
  simp [scaledWeightForm, typeA, ofSymm, dotProduct, two_mul]

/-- For `X = ∅` the map `Θ` is `-1`, and the form in the functional equation vanishes. -/
theorem scaledWeightForm_empty (x y : Fin 1 → ℤ) :
    (typeA 1).scaledWeightForm (x + (typeA 1).satakeThetaWeight 1
      ((typeA 1).longestWordOf ∅) x) y = 0 := by
  have h : x + (typeA 1).satakeThetaWeight 1 ((typeA 1).longestWordOf ∅) x = 0 := by
    rw [longestWordOf_empty]
    exact add_neg_cancel x
  rw [h, scaledWeightForm, zero_dotProduct]

/-- `(α, Θ α)` is `-2` for `X = ∅` and `2` for `X = I`. -/
theorem pairing_satakeTheta :
    (RootDatum.rootLattice (typeA 1)).pairing 0
        ((typeA 1).satakeTheta ∅ 1 (Finsupp.single 0 1)) = -2 ∧
      (RootDatum.rootLattice (typeA 1)).pairing 0
        ((typeA 1).satakeTheta {0} 1 (Finsupp.single 0 1)) = 2 := by
  rw [satakeTheta_empty, satakeTheta_full]
  simp [RootDatum.rootLattice, typeA, ofSymm, CartanMatrix.A, map_neg]

/-- For `sl₃` and the exchange of the nodes the constant `1` is a twisting character for `X = ∅`. -/
theorem isTwistingCharacter_two {k : Type*} [Field k] :
    (typeA 2).IsTwistingCharacter ∅ (Equiv.swap 0 1) fun _ => (1 : k) := by
  refine ⟨⟨⟨fun i j => by fin_cases i <;> fin_cases j <;> decide⟩, Equiv.swap_apply_self 0 1,
    fun _ => Iff.rfl, ⟨_, isLongestWordIn_empty⟩, fun _ _ _ h => absurd h (Set.notMem_empty _),
    fun w hw i _ _ => ?_⟩, fun _ => one_ne_zero, fun _ _ => rfl, fun i _ _ => ?_⟩
  · rw [List.eq_nil_iff_forall_not_mem.2 hw.1]
    exact ⟨0, rfl⟩
  · rw [longestWordOf_empty]
    simp [corootSum]

/-- For `sl₃` with `X = ∅` and the exchange of the nodes `(α_1, Θ α_1) = 1`. -/
theorem pairing_satakeTheta_two : (RootDatum.rootLattice (typeA 2)).pairing 1
    ((typeA 2).satakeTheta ∅ (Equiv.swap 0 1) (Finsupp.single 1 1)) = 1 := by
  simp [satakeTheta_empty, RootDatum.rootLattice, typeA, ofSymm, CartanMatrix.A, map_neg]

/-- For `sl₄` with `X` the middle node and the exchange of the ends `(1, 1, -1)` is a twisting
character. -/
theorem isTwistingCharacter_three {k : Type*} [Field k] :
    (typeA 3).IsTwistingCharacter {1} (Equiv.swap 0 2) ![(1 : k), 1, -1] := by
  have hsum (i : Fin 3) : (typeA 3).corootSum [1] i = (typeA 3).cartan 1 i := by
    fin_cases i <;> simp [corootSum, wordRoot, wordProd_nil, corootPairing, rootNorm,
      CartanDatum.form, toWeight, simpleRoot, typeA, ofSymm, CartanMatrix.A, Fin.sum_univ_three]
  refine ⟨⟨⟨fun i j => by fin_cases i <;> fin_cases j <;> decide⟩, Equiv.swap_apply_self 0 2,
    fun i => by fin_cases i <;> decide, ⟨_, isLongestWordIn_singleton 1⟩, fun w hw j hj => ?_,
    fun w hw i hi hfix => ?_⟩, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · obtain rfl : j = 1 := hj
    rw [hw.wordProd_eq (isLongestWordIn_singleton 1), Equiv.swap_apply_of_ne_of_ne (by decide)
      (by decide), ← Finsupp.single_neg]
    exact (typeA 3).rootLatticeReflection_single_self 1 1
  · fin_cases i <;> first | exact absurd rfl hi | exact absurd hfix (by decide)
  · fin_cases i <;> simp
  · fin_cases i <;> simp [Equiv.swap_apply_def]
  · rw [longestWordOf_singleton, hsum]
    fin_cases i <;> simp [Equiv.swap_apply_def, typeA, ofSymm, CartanMatrix.A]

/-- For `sl₄` with `X` the middle node and the exchange of the ends `(α_2, Θ α_2) = 1`. -/
theorem pairing_satakeTheta_three : (RootDatum.rootLattice (typeA 3)).pairing 2
    ((typeA 3).satakeTheta {1} (Equiv.swap 0 2) (Finsupp.single 2 1)) = 1 := by
  have h : (typeA 3).satakeTheta {1} (Equiv.swap 0 2) (Finsupp.single 2 1) =
      -(typeA 3).wordProd [1] (Finsupp.single 0 1) := by
    simp [satakeTheta, thetaWord, longestWordOf_singleton]
  rw [h, map_neg, wordProd_cons, wordProd_nil]
  simp [rootLatticeReflection_single, RootDatum.rootLattice, typeA, ofSymm, CartanMatrix.A]

/-- Over `ℚ` the parameter `2 ^ D` is no root of unity. -/
theorem ratTwo_index_pow_ne_one (m : ℕ) (hm : m ≠ 0) :
    (Sl2Braiding.ratTwo ^ (typeA 1).index) ^ m ≠ 1 := fun h => by
  rw [show (typeA 1).index = (2 : ℕ) by decide, zpow_natCast, ← pow_mul] at h
  exact Sl2Braiding.ratTwo_pow_ne_one _ (mul_ne_zero two_ne_zero hm) h

/-- Some field of characteristic zero has a transcendental parameter, and it is no root of unity. -/
theorem exists_transcendental : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (q : Kˣ),
    Transcendental ℚ (q : K) ∧ ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1 := by
  obtain ⟨q, hq⟩ := Sl2Braiding.exists_transcendentalUnit
  refine ⟨AlgebraicClosure (RatFunc ℚ), inferInstance, inferInstance, q, hq, fun m hm h => hq
    ⟨Polynomial.X ^ m - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hm) 1,
      ?_⟩⟩
  rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, ← Units.val_pow_eq_pow_val,
    h, Units.val_one, sub_self]

end FurtherTheorems.SmallPairs
