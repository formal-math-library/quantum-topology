import Canon.Cluster.TriangulationQuiver
import Canon.Cluster.XMutationRun
import Canon.Lemmas.Cluster.LaurentPhenomenon.Semifield
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Mutations and amalgamation

Let a map glue some vertices of a quiver and let the mutated vertices stay alone in their classes.
If at every step two glued vertices are joined to the mutated one with arrows in the same
direction, then the mutations commute with the amalgamation: the matrix of the glued quiver
changes as the amalgamated one and the coordinates of a class as the product over it, a fixed
rest added to the matrix and a fixed factor to the coordinates.

## Main statements

* `GarsideBaxter.DonaldsonThomas.IsAmalgam.foldl`: the matrix along a run.
* `GarsideBaxter.DonaldsonThomas.IsAmalgam.xMutationRun_eq`: the coordinates along a run.
* `GarsideBaxter.DonaldsonThomas.foldl_matrixMutation_injective`,
  `GarsideBaxter.DonaldsonThomas.xMutationRun_injective`: runs among some of the vertices.
-/

open Cluster Finset

namespace GarsideBaxter.DonaldsonThomas

variable {I J : Type*} [DecidableEq I] (g : I → J)

/-- Two glued vertices are not joined to `k` in opposite directions. -/
def IsCoherentAt (W : Matrix I I ℤ) (k : I) : Prop :=
  ∀ i j, g i = g j → 0 ≤ W i k * W j k ∧ 0 ≤ W k i * W k j

/-- The vertices of the list are coherent when their turns come. -/
def IsCoherentRun (W : Matrix I I ℤ) : List I → Prop
  | [] => True
  | k :: ks => IsCoherentAt g W k ∧ IsCoherentRun (matrixMutation id W k) ks

variable [Fintype I] [DecidableEq J]

/-- The matrix `ε` is the amalgamation of `W` and a rest that does not see the vertices in `U`,
each of which is alone in its class. -/
structure IsAmalgam (U : Set I) (R : Matrix J J ℤ) (W : Matrix I I ℤ) (ε : Matrix J J ℤ) :
    Prop where
  /-- A vertex of `U` is alone in its class. -/
  alone : ∀ u ∈ U, ∀ i, g i = g u → i = u
  /-- The rest does not see the vertices of `U`. -/
  rest : ∀ u ∈ U, ∀ a, R a (g u) = 0 ∧ R (g u) a = 0
  /-- The matrix is the sum of the rest and the amalgamation. -/
  eq_add : ∀ a b, ε a b = R a b + amalgamate g W a b

omit [DecidableEq I] [Fintype I] [DecidableEq J] in
/-- Integers of which no two have opposite signs have a common sign. -/
theorem exists_sign_of_mul_nonneg {s : Finset I} {f : I → ℤ}
    (h : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ f i * f j) :
    (∀ i ∈ s, 0 ≤ f i) ∨ ∀ i ∈ s, f i ≤ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨i, hi, hi'⟩, j, hj, hj'⟩ := hc
  exact (h i hi j hj).not_gt (mul_neg_of_neg_of_pos hi' hj')

omit [DecidableEq I] [Fintype I] [DecidableEq J] in
/-- The positive part is additive on integers with a common sign. -/
theorem max_sum_of_mul_nonneg {s : Finset I} {f : I → ℤ}
    (h : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ f i * f j) :
    max (∑ i ∈ s, f i) 0 = ∑ i ∈ s, max (f i) 0 := by
  rcases exists_sign_of_mul_nonneg h with h | h
  · rw [max_eq_left (sum_nonneg h)]
    exact sum_congr rfl fun i hi => (max_eq_left (h i hi)).symm
  · rw [max_eq_right (sum_nonpos h)]
    exact (sum_eq_zero fun i hi => max_eq_right (h i hi)).symm

omit [DecidableEq I] [Fintype I] [DecidableEq J] in
/-- The factor of a mutation is multiplicative on exponents with a common sign. -/
theorem prod_mutation_factor {K : Type*} [Field K] (y : K) {s : Finset I} {f : I → ℤ}
    (h : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ f i * f j) :
    ∏ i ∈ s, (1 + y ^ (-Int.sign (f i))) ^ (-f i) =
      (1 + y ^ (-Int.sign (∑ i ∈ s, f i))) ^ (-∑ i ∈ s, f i) := by
  have key : ∀ n : ℤ, (0 ≤ n → (1 + y ^ (-Int.sign n)) ^ (-n) = ((1 + y⁻¹)⁻¹) ^ n.natAbs) ∧
      (n ≤ 0 → (1 + y ^ (-Int.sign n)) ^ (-n) = (1 + y) ^ n.natAbs) := by
    intro n
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · refine ⟨fun h => absurd h (not_le.2 hn), fun _ => ?_⟩
      rw [Int.sign_eq_neg_one_of_neg hn, neg_neg, zpow_one, ← zpow_natCast,
        show ((n.natAbs : ℕ) : ℤ) = -n by omega]
    · simp
    · refine ⟨fun _ => ?_, fun h => absurd h (not_le.2 hn)⟩
      rw [Int.sign_eq_one_of_pos hn, zpow_neg_one, zpow_neg, inv_pow, ← zpow_natCast,
        show ((n.natAbs : ℕ) : ℤ) = n by omega]
  rcases exists_sign_of_mul_nonneg h with h | h
  · rw [prod_congr rfl fun i hi => (key (f i)).1 (h i hi), prod_pow_eq_pow_sum,
      (key _).1 (sum_nonneg h)]
    congr 1
    zify
    rw [abs_of_nonneg (sum_nonneg h)]
    exact sum_congr rfl fun i hi => abs_of_nonneg (h i hi)
  · rw [prod_congr rfl fun i hi => (key (f i)).2 (h i hi), prod_pow_eq_pow_sum,
      (key _).2 (sum_nonpos h)]
    congr 1
    zify
    rw [abs_of_nonpos (sum_nonpos h), ← sum_neg_distrib]
    exact sum_congr rfl fun i hi => abs_of_nonpos (h i hi)

variable {g} {U : Set I} {R : Matrix J J ℤ} {W : Matrix I I ℤ} {ε : Matrix J J ℤ}

omit [DecidableEq I] in
/-- The column of a vertex that is alone in its class. -/
theorem IsAmalgam.apply_alone (h : IsAmalgam g U R W ε) {u : I} (hu : u ∈ U) (a : J) :
    ε a (g u) = ∑ i with g i = a, W i u ∧ ε (g u) a = ∑ i with g i = a, W u i := by
  have hs : ({i | g i = g u} : Finset I) = {u} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨h.alone u hu i, fun e => e ▸ rfl⟩
  constructor
  · simp [h.eq_add, (h.rest u hu a).1, amalgamate, hs]
  · simp [h.eq_add, (h.rest u hu a).2, amalgamate, hs]

/-- A coherent mutation keeps an amalgam. -/
theorem IsAmalgam.mutation (h : IsAmalgam g U R W ε) {k : I} (hk : k ∈ U)
    (hc : IsCoherentAt g W k) :
    IsAmalgam g U R (matrixMutation id W k) (matrixMutation id ε (g k)) := by
  refine ⟨h.alone, h.rest, fun a b => ?_⟩
  have hne : ∀ {c : J} {i : I}, i ∈ ({i | g i = c} : Finset I) → c ≠ g k → i ≠ k :=
    fun hi hc e => hc (by rw [← (mem_filter.1 hi).2, e])
  by_cases hab : a = g k ∨ b = g k
  · have hR : R a b = 0 := by
      rcases hab with rfl | rfl
      exacts [(h.rest k hk b).2, (h.rest k hk a).1]
    simp only [amalgamate, matrixMutation, id, Matrix.of_apply, if_pos hab, h.eq_add a b, hR,
      zero_add, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => (if_pos ?_).symm
    rcases hab with rfl | rfl
    exacts [Or.inl (h.alone k hk i (mem_filter.1 hi).2),
      Or.inr (h.alone k hk j (mem_filter.1 hj).2)]
  · rw [not_or] at hab
    simp only [amalgamate, matrixMutation, id, Matrix.of_apply,
      if_neg (not_or.2 hab), h.eq_add a b]
    rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => if_neg
      (not_or.2 ⟨hne hi hab.1, hne hj hab.2⟩)]
    simp only [sum_add_distrib, ← add_assoc, abs_mul_add_mul_abs_ediv_two_eq]
    congr 1
    rw [(h.apply_alone hk a).1, (h.apply_alone hk b).2, ← sum_neg_distrib, ← sum_neg_distrib,
      max_sum_of_mul_nonneg, max_sum_of_mul_nonneg, max_sum_of_mul_nonneg, max_sum_of_mul_nonneg]
    · simp only [sum_mul_sum, ← sum_sub_distrib]
    all_goals
      intro i hi j hj
      have := hc i j ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm)
      try rw [neg_mul_neg]
      first | exact this.1 | exact this.2

/-- A coherent run of mutations keeps an amalgam. -/
theorem IsAmalgam.foldl (h : IsAmalgam g U R W ε) :
    ∀ {ks : List I}, (∀ k ∈ ks, k ∈ U) → IsCoherentRun g W ks →
      IsAmalgam g U R (ks.foldl (matrixMutation id) W)
        ((ks.map g).foldl (matrixMutation id) ε) := by
  intro ks
  induction ks generalizing W ε with
  | nil => exact fun _ _ => h
  | cons k ks ih =>
    intro hU hc
    exact ih (h.mutation (hU k (by simp)) hc.1) (fun l hl => hU l (by simp [hl])) hc.2

variable {K : Type*} [Field K]

/-- A coherent mutation of the coordinates of the classes. -/
theorem IsAmalgam.xMutationValue_eq (h : IsAmalgam g U R W ε) {k : I} (hk : k ∈ U)
    (hc : IsCoherentAt g W k) {x : J → K} {r : J → K} {y : I → K}
    (hx : ∀ a, x a = r a * ∏ i with g i = a, y i) (hr : ∀ u ∈ U, r (g u) = 1) (a : J) :
    xMutationValue ε (g k) x a = r a * ∏ i with g i = a, xMutationValue W k y i := by
  have hs : ({i | g i = g k} : Finset I) = {k} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨h.alone k hk i, fun e => e ▸ rfl⟩
  have hxk : x (g k) = y k := by rw [hx, hs, prod_singleton, hr k hk, one_mul]
  by_cases ha : a = g k
  · subst ha
    simp [xMutationValue, hs, hr k hk, hxk]
  · rw [xMutationValue, if_neg ha]
    have hi : ∀ i ∈ ({i | g i = a} : Finset I), xMutationValue W k y i =
        y i * (1 + y k ^ (-Int.sign (W i k))) ^ (-W i k) := fun i hi =>
      if_neg fun e => ha (by rw [← (mem_filter.1 hi).2, e])
    rw [prod_congr rfl hi, prod_mul_distrib, prod_mutation_factor _ fun i hi j hj =>
      (hc i j ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm)).1, hxk, hx,
      (h.apply_alone hk a).1, mul_assoc]

/-- **A coherent run commutes with amalgamation** on coordinates. -/
theorem IsAmalgam.xMutationRun_eq (h : IsAmalgam g U R W ε) {r : J → K}
    (hr : ∀ u ∈ U, r (g u) = 1) :
    ∀ {ks : List I}, (∀ k ∈ ks, k ∈ U) → IsCoherentRun g W ks →
      ∀ {x : J → K} {y : I → K}, (∀ a, x a = r a * ∏ i with g i = a, y i) →
        ∀ a, xMutationRun ε (ks.map g) x a = r a * ∏ i with g i = a, xMutationRun W ks y i := by
  intro ks
  induction ks generalizing W ε with
  | nil => exact fun _ _ x y hx => hx
  | cons k ks ih =>
    intro hU hc x y hx a
    exact ih (h.mutation (hU k (by simp)) hc.1) (fun l hl => hU l (by simp [hl])) hc.2
      (h.xMutationValue_eq (hU k (by simp)) hc.1 hx hr) a

omit [Fintype I] [DecidableEq J] in
/-- Coherence along two lists. -/
theorem isCoherentRun_append {ks ls : List I} :
    IsCoherentRun g W (ks ++ ls) ↔
      IsCoherentRun g W ks ∧ IsCoherentRun g (ks.foldl (matrixMutation id) W) ls := by
  induction ks generalizing W with
  | nil => simp [IsCoherentRun]
  | cons k ks ih => simp [IsCoherentRun, ih, and_assoc]

section Injective

variable {A B : Type*} [DecidableEq A] [DecidableEq B] {e : A → B} (he : Function.Injective e)
include he

/-- A run among some of the vertices only sees the matrix between them. -/
theorem foldl_matrixMutation_injective (ks : List A) :
    ∀ {η : Matrix B B ℤ} {ε' : Matrix A A ℤ}, (∀ a b, η (e a) (e b) = ε' a b) →
      ∀ a b, (ks.map e).foldl (matrixMutation id) η (e a) (e b) =
        ks.foldl (matrixMutation id) ε' a b := by
  induction ks with
  | nil => exact fun h => h
  | cons k ks ih =>
    intro η ε' h
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    exact ih fun a b => by simp [matrixMutation, h, he.eq_iff]

/-- The coordinates of some vertices along a run among them only see these vertices. -/
theorem xMutationRun_injective (ks : List A) :
    ∀ {η : Matrix B B ℤ} {ε' : Matrix A A ℤ}, (∀ a b, η (e a) (e b) = ε' a b) →
      ∀ (x : B → K) (a : A),
        xMutationRun η (ks.map e) x (e a) = xMutationRun ε' ks (fun c => x (e c)) a := by
  induction ks with
  | nil => exact fun _ _ _ => rfl
  | cons k ks ih =>
    intro η ε' h x a
    rw [List.map_cons, xMutationRun, xMutationRun,
      ih (ε' := matrixMutation id ε' k) fun a b => by simp [matrixMutation, h, he.eq_iff]]
    congr 1
    funext c
    simp [xMutationValue, h, he.eq_iff]

end Injective

end GarsideBaxter.DonaldsonThomas
