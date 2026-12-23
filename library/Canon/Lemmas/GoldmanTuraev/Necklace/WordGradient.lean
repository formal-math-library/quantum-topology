/-
The cyclic gradient of a word and of the value of a derivation of a cyclic gradient on a word.
-/
import Canon.Lemmas.GoldmanTuraev.Bridge.Necklace

/-!
# The gradient of a bracket of words

The cyclic gradient of a word is the sum, over the occurrences `w = p xⱼ q`, of `q p`.  For
words `z`, `w` with gradients `v`, `u`, the gradient of `D_v w` is
`D_v u - D_u v + [v, u]`, componentwise: the tuple of the commutator of the two derivations.

## Main results

* `GoldmanTuraev.cyclicGradient_word`: the gradient of a word.
* `GoldmanTuraev.cyclicGradient_tupleDer_word`: the gradient of a bracket of words.
-/

open Finset

noncomputable section

namespace GoldmanTuraev

open KV

variable {X : Type*} [DecidableEq X] {M : Type*} [AddCommMonoid M]

/-- The sum of `F p q` over the occurrences `w = p k q` of the letter `k`. -/
def splitSum (k : X) : List X → (List X → List X → M) → M
  | [], _ => 0
  | i :: w, F => (if i = k then F [] w else 0) + splitSum k w fun p q => F (i :: p) q

theorem splitSum_congr (k : X) (w : List X) {F G : List X → List X → M}
    (h : ∀ p q, F p q = G p q) : splitSum k w F = splitSum k w G := by
  rw [funext fun p => funext (h p)]

theorem map_splitSum {N : Type*} [AddCommMonoid N] {Φ : Type*} [FunLike Φ M N]
    [AddMonoidHomClass Φ M N] (φ : Φ) (k : X) : ∀ (w : List X) (F : List X → List X → M),
    φ (splitSum k w F) = splitSum k w fun p q => φ (F p q)
  | [], _ => map_zero φ
  | i :: w, F => by
    rw [splitSum, splitSum, map_add, map_splitSum φ k w, apply_ite φ, map_zero]

theorem splitSum_add (k : X) : ∀ (w : List X) (F G : List X → List X → M),
    (splitSum k w fun p q => F p q + G p q) = splitSum k w F + splitSum k w G
  | [], _, _ => (add_zero 0).symm
  | i :: w, F, G => by
    rw [splitSum, splitSum, splitSum, splitSum_add k w]
    split_ifs <;> abel

theorem splitSum_sub {M : Type*} [AddCommGroup M] (k : X) : ∀ (w : List X)
    (F G : List X → List X → M),
    (splitSum k w fun p q => F p q - G p q) = splitSum k w F - splitSum k w G
  | [], _, _ => (sub_zero 0).symm
  | i :: w, F, G => by
    rw [splitSum, splitSum, splitSum, splitSum_sub k w]
    split_ifs <;> abel

theorem splitSum_finset_sum {ι : Type*} (k : X) : ∀ (w : List X) (s : Finset ι)
    (F : ι → List X → List X → M),
    (splitSum k w fun p q => ∑ x ∈ s, F x p q) = ∑ x ∈ s, splitSum k w (F x)
  | [], s, F => by simp [splitSum]
  | i :: w, s, F => by
    simp only [splitSum, sum_add_distrib, splitSum_finset_sum k w]
    split_ifs <;> simp

theorem splitSum_append (k : X) : ∀ (a b : List X) (F : List X → List X → M),
    splitSum k (a ++ b) F =
      (splitSum k a fun p q => F p (q ++ b)) + splitSum k b fun p q => F (a ++ p) q
  | [], b, F => by simp [splitSum]
  | i :: a, b, F => by
    rw [List.cons_append, splitSum, splitSum, splitSum_append k a b, add_assoc]
    rfl

theorem splitSum_zero (k : X) : ∀ w : List X, (splitSum k w fun _ _ => (0 : M)) = 0
  | [] => rfl
  | i :: w => by rw [splitSum, splitSum_zero k w, ite_self, add_zero]

theorem mul_splitSum {R : Type*} [NonUnitalNonAssocSemiring R] (r : R) (k : X) (w : List X)
    (F : List X → List X → R) : r * splitSum k w F = splitSum k w fun p q => r * F p q :=
  map_splitSum (AddMonoidHom.mulLeft r) k w F

theorem splitSum_mul {R : Type*} [NonUnitalNonAssocSemiring R] (r : R) (k : X) (w : List X)
    (F : List X → List X → R) : splitSum k w F * r = splitSum k w fun p q => F p q * r :=
  map_splitSum (AddMonoidHom.mulRight r) k w F

/-- Two sums over splits of two words can be exchanged. -/
theorem splitSum_comm (k j : X) : ∀ (z w : List X) (G : List X → List X → List X → List X → M),
    (splitSum k z fun a b => splitSum j w (G a b)) =
      splitSum j w fun p q => splitSum k z fun a b => G a b p q
  | [], w, _ => (splitSum_zero j w).symm
  | i :: z, w, G => by
    simp only [splitSum, splitSum_add, splitSum_comm k j z w]
    split_ifs <;> simp [splitSum_zero]

/-- A split on the right of a split on `k` is a split on the left of the other. -/
theorem splitSum_splitSum (k j : X) : ∀ (w : List X) (G : List X → List X → List X → M),
    (splitSum k w fun p q => splitSum j q (G p)) =
      splitSum j w fun a b => splitSum k a fun p q => G p q b
  | [], _ => rfl
  | i :: w, G => by
    simp only [splitSum]
    rw [splitSum_splitSum k j w, splitSum_add]
    split_ifs <;> simp [splitSum_zero]

variable {K : Type*} [Field K] {n : ℕ}

theorem word_append {X : Type*} (a b : List X) : (word (a ++ b) : Ass K X) = word a * word b := by
  simp [word]

theorem word_cons {X : Type*} (i : X) (a : List X) :
    (word (i :: a) : Ass K X) = Ass.gen i * word a := by
  simp [word]

theorem sum_rotate_eq_splitSum (j : Fin n) (B : List (Fin n)) : ∀ W Q : List (Fin n),
    (∑ i ∈ range W.length, if (W ++ Q).rotate i = j :: B then (1 : K) else 0) =
      splitSum j W fun p q => if q ++ Q ++ p = B then 1 else 0
  | [], _ => rfl
  | x :: W, Q => by
    rw [List.length_cons, sum_range_succ', splitSum, add_comm]
    congr 1
    · simp only [List.rotate_zero, List.cons_append, List.cons.injEq, List.append_nil, ite_and]
    · rw [sum_congr rfl fun i _ => by
        rw [List.cons_append, List.rotate_cons_succ, List.append_assoc],
        sum_rotate_eq_splitSum j B W (Q ++ [x])]
      exact splitSum_congr j W fun p q => by simp

/-- **The cyclic gradient of a word**: the sum of `q p` over its occurrences `p xⱼ q`. -/
theorem cyclicGradient_word (j : Fin n) (W : List (Fin n)) :
    cyclicGradient (Ass.cyclicClass (word W : Ass K (Fin n))) j =
      splitSum j W fun p q => word (q ++ p) := by
  refine Ass.ext fun B => ?_
  rw [coeff_cyclicGradient, map_splitSum]
  have hR : (splitSum j W fun p q => Ass.coeff B (word (q ++ p) : Ass K (Fin n))) =
      ∑ i ∈ range W.length, if W.rotate i = j :: B then (1 : K) else 0 := by
    have h := sum_rotate_eq_splitSum (K := K) j B W []
    simp only [List.append_nil] at h
    rw [h]
    exact splitSum_congr j W fun p q => by
      rw [word, Ass.coeff_prod_map_gen]
      simp only [eq_comm]
  rw [hR, word, Ass.cyclicClass_prod_gen]
  by_cases h : (↑W : Cycle (Fin n)) = ↑(j :: B)
  · rw [if_pos h, mul_one, sum_boole, card_rotate_eq h.symm]
    obtain ⟨i, hi⟩ := Cycle.coe_eq_coe.1 h
    rw [← hi, rotationCount_rotate]
  · rw [if_neg h, mul_zero]
    refine (sum_eq_zero fun i _ => if_neg fun e => h ?_).symm
    rw [← e, coe_rotate]

/-- The value of a derivation on a word: one term for each letter. -/
theorem tupleDer_word (a : Fin n → Ass K (Fin n)) : ∀ w : List (Fin n),
    tupleDer a (word w) = ∑ k, splitSum k w fun p q =>
      word p * (Ass.gen k * a k - a k * Ass.gen k) * word q
  | [] => by simp [splitSum, word, tupleDer_one]
  | i :: w => by
    rw [word_cons, tupleDer_mul, tupleDer_gen, tupleDer_word a w, add_comm]
    simp only [splitSum, sum_add_distrib]
    congr 1
    · rw [sum_ite_eq Finset.univ i, if_pos (mem_univ _)]
      simp [word]
    · rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [← LinearMap.mulLeft_apply (R := K) (Ass.gen i), map_splitSum]
      exact splitSum_congr k w fun p q => by simp [word_cons, mul_assoc]

/-- The cyclic gradient, as a linear map. -/
theorem cyclicGradient_cyclicClass_eq (j : Fin n) :
    (fun a : Ass K (Fin n) => cyclicGradient (Ass.cyclicClass a) j) =
      (forgetExtra ∘ₗ extraGradient j : Ass K (Fin n) →ₗ[K] Ass K (Fin n)) :=
  funext fun a => cyclicGradient_cyclicClass a j

/-- A derivation on the gradient of a word: the second letter is before or after the first. -/
theorem tupleDer_splitSum (a : Fin n → Ass K (Fin n)) (j : Fin n) (W : List (Fin n)) :
    tupleDer a (splitSum j W fun p q => word (q ++ p)) = ∑ k,
      ((splitSum k W fun P Q => splitSum j P fun A B =>
          word B * (Ass.gen k * a k - a k * Ass.gen k) * word (Q ++ A)) +
        splitSum k W fun P Q => splitSum j Q fun A B =>
          word (B ++ P) * (Ass.gen k * a k - a k * Ass.gen k) * word A) := by
  simp only [map_splitSum, tupleDer_word, splitSum_append, splitSum_finset_sum, splitSum_add,
    sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    rw [splitSum_splitSum j k W fun p a b => word a * _ * word (b ++ p)]
  · refine sum_congr rfl fun k _ => ?_
    rw [splitSum_splitSum k j W fun p a b => word (b ++ p) * _ * word a]

/-- **The gradient of a bracket of words.** -/
theorem cyclicGradient_tupleDer_word (z w : List (Fin n)) (j : Fin n) :
    let v := fun k => cyclicGradient (Ass.cyclicClass (word z : Ass K (Fin n))) k
    let u := fun k => cyclicGradient (Ass.cyclicClass (word w : Ass K (Fin n))) k
    cyclicGradient (Ass.cyclicClass (tupleDer v (word w))) j =
      tupleDer v (u j) - tupleDer u (v j) + (v j * u j - u j * v j) := by
  intro v u
  let L : Ass K (Fin n) →ₗ[K] Ass K (Fin n) := forgetExtra ∘ₗ extraGradient j
  have hL : ∀ a, cyclicGradient (Ass.cyclicClass a) j = L a :=
    congrFun (cyclicGradient_cyclicClass_eq j)
  have hword : ∀ W, L (word W) = splitSum j W fun p q => word (q ++ p) := fun W => by
    rw [← hL, cyclicGradient_word]
  have hv : ∀ k, v k = splitSum k z fun R S => word (S ++ R) := fun k => cyclicGradient_word k z
  have hu : ∀ k, u k = splitSum k w fun P Q => word (Q ++ P) := fun k => cyclicGradient_word k w
  -- the value on a pair of occurrences
  have hone : ∀ (k : Fin n) (P Q R S : List (Fin n)),
      L (word P * (Ass.gen k * word (S ++ R) - word (S ++ R) * Ass.gen k) * word Q) =
        (if k = j then word (S ++ R) * word (Q ++ P) - word (Q ++ P) * word (S ++ R) else 0) +
          ((splitSum j P fun A B => word B *
              (Ass.gen k * word (S ++ R) - word (S ++ R) * Ass.gen k) * word (Q ++ A)) +
            splitSum j Q fun A B => word (B ++ P) *
              (Ass.gen k * word (S ++ R) - word (S ++ R) * Ass.gen k) * word A) -
          ((splitSum j S fun A B => word (B ++ R) *
              (Ass.gen k * word (Q ++ P) - word (Q ++ P) * Ass.gen k) * word A) +
            splitSum j R fun A B => word B *
              (Ass.gen k * word (Q ++ P) - word (Q ++ P) * Ass.gen k) * word (S ++ A)) := by
    intro k P Q R S
    have e : word P * (Ass.gen k * word (S ++ R) - word (S ++ R) * Ass.gen k) * word Q =
        (word (P ++ ([k] ++ (S ++ (R ++ Q)))) : Ass K (Fin n)) -
          word (P ++ (S ++ (R ++ ([k] ++ Q)))) := by
      simp [word, mul_sub, sub_mul, mul_assoc]
    rw [e, map_sub, hword, hword]
    simp only [splitSum_append, splitSum, List.nil_append, List.append_nil,
      List.cons_append, List.append_assoc]
    simp only [mul_sub, sub_mul, splitSum_sub, word_append, word_cons, mul_assoc]
    split_ifs <;> abel
  have hC : ∀ (k : Fin n) (P Q : List (Fin n)),
      L (word P * (Ass.gen k * v k - v k * Ass.gen k) * word Q) = splitSum k z fun R S =>
        L (word P * (Ass.gen k * word (S ++ R) - word (S ++ R) * Ass.gen k) * word Q) :=
            fun k P Q => by
    rw [← map_splitSum L, hv k]
    simp only [mul_splitSum, splitSum_mul, ← splitSum_sub]
  rw [hL, tupleDer_word, map_sum]
  simp only [map_splitSum L, hC, hone, splitSum_sub, splitSum_add, sum_sub_distrib,
    sum_add_distrib]
  have hA : (∑ k, splitSum k w fun P Q => splitSum k z fun R S =>
      if k = j then word (S ++ R) * word (Q ++ P) - word (Q ++ P) * word (S ++ R) else 0) =
      v j * u j - u j * v j := by
    rw [sum_eq_single_of_mem j (mem_univ j) fun k _ hk => by
      simp only [if_neg hk, splitSum_zero]]
    simp only [if_true, splitSum_sub, hu, hv, mul_splitSum, splitSum_mul]
    rw [splitSum_comm j j z w]
  have hV : ∀ k, Ass.gen k * v k - v k * Ass.gen k = splitSum k z fun R S =>
      Ass.gen k * word (S ++ R) - word (S ++ R) * Ass.gen k := fun k => by
    rw [hv, mul_splitSum, splitSum_mul, ← splitSum_sub]
  have hU : ∀ k, Ass.gen k * u k - u k * Ass.gen k = splitSum k w fun P Q =>
      Ass.gen k * word (Q ++ P) - word (Q ++ P) * Ass.gen k := fun k => by
    rw [hu, mul_splitSum, splitSum_mul, ← splitSum_sub]
  rw [hA, ← sum_add_distrib, ← sum_add_distrib]
  have hD₁ : tupleDer v (u j) = _ := (congrArg (tupleDer v) (hu j)).trans (tupleDer_splitSum v j w)
  have hD₂ : tupleDer u (v j) = _ := (congrArg (tupleDer u) (hv j)).trans (tupleDer_splitSum u j z)
  rw [hD₁, hD₂]
  simp only [hV, hU, mul_splitSum, splitSum_mul]
  have e₁ : ∀ k, (splitSum k w fun P Q => splitSum j P fun A B => splitSum k z fun R S =>
        word B * (Ass.gen k * word (S ++ R) - word (S ++ R) * Ass.gen k) * word (Q ++ A)) =
      splitSum k w fun P Q => splitSum k z fun R S => splitSum j P fun A B =>
        word B * (Ass.gen (K := K) k * word (S ++ R) - word (S ++ R) * Ass.gen k) * word (Q ++ A) :=
    fun k => splitSum_congr k w fun P Q => splitSum_comm j k P z _
  have e₂ : ∀ k, (splitSum k w fun P Q => splitSum j Q fun A B => splitSum k z fun R S =>
        word (B ++ P) * (Ass.gen k * word (S ++ R) - word (S ++ R) * Ass.gen k) * word A) =
      splitSum k w fun P Q => splitSum k z fun R S => splitSum j Q fun A B =>
        word (B ++ P) * (Ass.gen (K := K) k * word (S ++ R) - word (S ++ R) * Ass.gen k) * word A :=
    fun k => splitSum_congr k w fun P Q => splitSum_comm j k Q z _
  have e₃ : ∀ k, (splitSum k z fun R S => splitSum j R fun A B => splitSum k w fun P Q =>
        word B * (Ass.gen k * word (Q ++ P) - word (Q ++ P) * Ass.gen k) * word (S ++ A)) =
      splitSum k w fun P Q => splitSum k z fun R S => splitSum j R fun A B =>
        word B * (Ass.gen (K := K) k * word (Q ++ P) - word (Q ++ P) * Ass.gen k) * word (S ++ A) :=
    fun k => (splitSum_congr k z fun R S => splitSum_comm j k R w _).trans
      (splitSum_comm k k z w _)
  have e₄ : ∀ k, (splitSum k z fun R S => splitSum j S fun A B => splitSum k w fun P Q =>
        word (B ++ R) * (Ass.gen k * word (Q ++ P) - word (Q ++ P) * Ass.gen k) * word A) =
      splitSum k w fun P Q => splitSum k z fun R S => splitSum j S fun A B =>
        word (B ++ R) * (Ass.gen (K := K) k * word (Q ++ P) - word (Q ++ P) * Ass.gen k) * word A :=
    fun k => (splitSum_congr k z fun R S => splitSum_comm j k S w _).trans
      (splitSum_comm k k z w _)
  simp only [sum_add_distrib, e₁, e₂, e₃, e₄]
  abel

end GoldmanTuraev

end
