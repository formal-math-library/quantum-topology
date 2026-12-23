/-
The Jacobi identity for the bracket of the gap formulas.
-/
import Canon.Lemmas.GoldmanTuraev.Gap.BasedCobracket

/-!
# The Jacobi identity for the bracket of classes

The double bracket of the gap formulas, with its two entries interchanged, has a triple bracket
that is a fixed combination of the eight ways of multiplying its arguments.  Multiplied out, these
cancel, so the bracket of classes satisfies the Jacobi identity.

## Main results

* `GoldmanTuraev.Gap.tripleDefect_eq_zero`: the value of the triple bracket.
* `GoldmanTuraev.Gap.classBracketLinear_jacobi`: the Jacobi identity.
* `GoldmanTuraev.Gap.classBracket_one_left`: the trivial class is central.
-/

open FreeGroup (of mk)

noncomputable section

namespace GoldmanTuraev.Gap

variable {n : ℕ} {K : Type*} [Field K]

variable (K) in
/-- The double bracket with its two entries interchanged. -/
def swappedBracket (a b : FreeGroup (Fin n)) : Pairs K n :=
  push K Prod.swap (doubleBracket K a b)

/-- The interchanged double bracket is minus that with the arguments interchanged. -/
theorem swappedBracket_eq_neg (a b : FreeGroup (Fin n)) :
    swappedBracket K a b = -doubleBracket K b a := by
  rw [swappedBracket, doubleBracket_swap a b, neg_neg]

/-- The interchanged double bracket is skew. -/
theorem swappedBracket_swap (a b : FreeGroup (Fin n)) :
    swappedBracket K b a = -push K Prod.swap (swappedBracket K a b) := by
  rw [swappedBracket, swappedBracket, doubleBracket_swap a b, map_neg]

/-- The interchanged double bracket of a product on the right. -/
theorem swappedBracket_mul_right (a b c : FreeGroup (Fin n)) :
    swappedBracket K a (b * c) = push K (outR c) (swappedBracket K a b) +
      push K (outL b) (swappedBracket K a c) := by
  simp only [swappedBracket_eq_neg, doubleBracket_mul_left, map_neg, neg_add]

/-- The interchanged double bracket of a product on the left. -/
theorem swappedBracket_mul_left (a b c : FreeGroup (Fin n)) :
    swappedBracket K (a * b) c = push K (inR b) (swappedBracket K a c) +
      push K (inL a) (swappedBracket K b c) := by
  simp only [swappedBracket_eq_neg, doubleBracket_mul_right, map_neg, neg_add]

/-- The interchanged double bracket with the identity is zero. -/
theorem swappedBracket_one_right (a : FreeGroup (Fin n)) : swappedBracket K a 1 = 0 := by
  rw [swappedBracket_eq_neg, doubleBracket_one_left, neg_zero]

/-- Formal sums of triples of elements. -/
abbrev Triples (K : Type*) [Field K] (n : ℕ) : Type _ :=
  FreeGroup (Fin n) × FreeGroup (Fin n) × FreeGroup (Fin n) →₀ K

/-- A third entry beside a pair. -/
def appendEntry {G : Type*} (y : G) : G × G → G × G × G :=
  fun z => (z.1, z.2, y)

/-- Multiplication of the first of three entries from the left. -/
def firstL {G : Type*} [Mul G] (a : G) : G × G × G → G × G × G :=
  fun z => (a * z.1, z.2.1, z.2.2)

/-- Multiplication of the last of three entries from the right. -/
def lastR {G : Type*} [Mul G] (a : G) : G × G × G → G × G × G :=
  fun z => (z.1, z.2.1, z.2.2 * a)

/-- The cyclic permutation of three entries. -/
def cycleEntries {G : Type*} : G × G × G → G × G × G :=
  fun z => (z.2.2, z.1, z.2.1)

variable (K) in
/-- The bracket of an element with the first entry of a pair, the second entry beside it. -/
def bracketFirst (a : FreeGroup (Fin n)) : Pairs K n →ₗ[K] Triples K n :=
  Finsupp.linearCombination K fun z => push K (appendEntry z.2) (swappedBracket K a z.1)

/-- The value on a single pair. -/
theorem bracketFirst_single (a : FreeGroup (Fin n)) (z : FreeGroup (Fin n) × FreeGroup (Fin n))
    (r : K) :
    bracketFirst K a (Finsupp.single z r) =
      r • push K (appendEntry z.2) (swappedBracket K a z.1) :=
  Finsupp.linearCombination_single _ _ _

variable (K) in
/-- The triple bracket: the cyclic sum of the bracket of one argument with the first entry of the
bracket of the two others. -/
def tripleBracket (a b c : FreeGroup (Fin n)) : Triples K n :=
  bracketFirst K a (swappedBracket K b c) +
    push K cycleEntries (bracketFirst K b (swappedBracket K c a)) +
      push K cycleEntries (push K cycleEntries (bracketFirst K c (swappedBracket K a b)))

variable (K) in
/-- The eight ways of multiplying three arguments in cyclic order. -/
def eightTerms (a b c : FreeGroup (Fin n)) : Triples K n :=
  Finsupp.single (c * a, b, 1) 1 - Finsupp.single (c * a, 1, b) 1 -
    Finsupp.single (c, a * b, 1) 1 + Finsupp.single (c, a, b) 1 - Finsupp.single (a, b, c) 1 +
    Finsupp.single (a, 1, b * c) 1 + Finsupp.single (1, a * b, c) 1 -
    Finsupp.single (1, a, b * c) 1

variable (K) in
/-- The triple bracket less a quarter of the eight terms. -/
def tripleDefect (a b c : FreeGroup (Fin n)) : Triples K n :=
  tripleBracket K a b c - (1 / 4 : K) • eightTerms K a b c

/-- Three cyclic permutations of the entries are the identity. -/
theorem push_cycleEntries_three (u : Triples K n) :
    push K cycleEntries (push K cycleEntries (push K cycleEntries u)) = u := by
  rw [push_push, push_push]
  exact push_id K _ (fun z => rfl) u

/-- The triple bracket less its value is equivariant under cyclic permutations. -/
theorem tripleDefect_cyclic (a b c : FreeGroup (Fin n)) :
    tripleDefect K c a b = push K cycleEntries (tripleDefect K a b c) := by
  have h : push K cycleEntries (eightTerms K a b c) = eightTerms K c a b := by
    simp only [eightTerms, map_add, map_sub, push_single, cycleEntries]
    abel
  have h3 := push_cycleEntries_three (bracketFirst K c (swappedBracket K a b))
  simp only [tripleDefect, tripleBracket, map_add, map_sub, map_smul, h, h3]
  abel

/-- A factor at the right of the entry beside stays there. -/
theorem bracketFirst_outR (a d : FreeGroup (Fin n)) (u : Pairs K n) :
    bracketFirst K a (push K (outR d) u) = push K (lastR d) (bracketFirst K a u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single z r =>
    simp only [push_single, bracketFirst_single, outR, map_smul, push_push]
    rfl

/-- A factor at the left of the entry beside stays there. -/
theorem bracketFirst_inL (a c : FreeGroup (Fin n)) (u : Pairs K n) :
    bracketFirst K a (push K (inL c) u) =
      push K (fun z => (z.1, z.2.1, c * z.2.2)) (bracketFirst K a u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single z r =>
    simp only [push_single, bracketFirst_single, inL, map_smul, push_push]
    rfl

variable (K) in
/-- The terms that appear when the argument of a bracket is a product: the second entry of one
pair meets the first entry of the other. -/
def joinPairs (u v : Pairs K n) : Triples K n :=
  Finsupp.linearCombination K
    (fun z => push K (fun w => (w.1, w.2 * z.1, z.2)) u) v

/-- A factor at the left of the bracketed entry gives two summands. -/
theorem bracketFirst_outL (a c : FreeGroup (Fin n)) (u : Pairs K n) :
    bracketFirst K a (push K (outL c) u) =
      joinPairs K (swappedBracket K a c) u + push K (firstL c) (bracketFirst K a u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp [joinPairs]
  | add x y hx hy =>
    simp only [joinPairs, map_add] at hx hy ⊢
    rw [hx, hy]
    abel
  | single z r =>
    simp only [push_single, bracketFirst_single, joinPairs, Finsupp.linearCombination_single,
      outL, map_smul, swappedBracket_mul_right, map_add, smul_add, push_push]
    rfl

/-- A factor at the right of the bracketed entry gives two summands. -/
theorem bracketFirst_inR (b d : FreeGroup (Fin n)) (u : Pairs K n) :
    bracketFirst K b (push K (inR d) u) =
      push K (fun z => (z.1, z.2.1 * d, z.2.2)) (bracketFirst K b u) +
        Finsupp.linearCombination K
          (fun z => push K (fun w => (z.1 * w.1, w.2, z.2)) (swappedBracket K b d)) u := by
  have h : ∀ x, swappedBracket K b (x * d) =
      push K (outR d) (swappedBracket K b x) + push K (outL x) (swappedBracket K b d) :=
    fun x => swappedBracket_mul_right b x d
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single z r =>
    simp only [push_single, bracketFirst_single, Finsupp.linearCombination_single,
      inR, map_smul, h, map_add, smul_add, push_push]
    rfl

/-- The terms that appear in the first two summands of the triple bracket of a product cancel. -/
theorem joinPairs_cancel (u v : Pairs K n) :
    joinPairs K u v + push K cycleEntries (Finsupp.linearCombination K
      (fun z => push K (fun w => (z.1 * w.1, w.2, z.2)) v) (-push K Prod.swap u)) = 0 := by
  have hadd : ∀ {α : Type} (f : α → FreeGroup (Fin n) × FreeGroup (Fin n) →
      FreeGroup (Fin n) × FreeGroup (Fin n) × FreeGroup (Fin n)) (x y : Pairs K n)
      (t : α →₀ K),
      Finsupp.linearCombination K (fun z => push K (f z) (x + y)) t =
        Finsupp.linearCombination K (fun z => push K (f z) x) t +
          Finsupp.linearCombination K (fun z => push K (f z) y) t := fun f x y t => by
    induction t using Finsupp.induction_linear with
    | zero => simp
    | add t t' h h' =>
      rw [map_add (Finsupp.linearCombination K fun z => push K (f z) (x + y)), h, h', map_add,
        map_add]
      abel
    | single z r => simp only [Finsupp.linearCombination_single, map_add, smul_add]
  induction u using Finsupp.induction_linear with
  | zero => simp [joinPairs, Finsupp.linearCombination_apply]
  | add x y hx hy =>
    simp only [joinPairs] at hx hy ⊢
    rw [hadd (fun z w => (w.1, w.2 * z.1, z.2)) x y v, map_add, neg_add, map_add, map_add]
    rw [add_add_add_comm, hx, hy, add_zero]
  | single z r =>
    induction v using Finsupp.induction_linear with
    | zero => simp [joinPairs, Finsupp.linearCombination_apply]
    | add x y hx hy =>
      simp only [joinPairs, map_neg, Finsupp.linearCombination_single, push_single,
        map_add, smul_add, neg_add] at hx hy ⊢
      rw [← add_zero (0 : Triples K n)]
      nth_rewrite 1 [← hx]
      rw [← hy]
      abel
    | single w s =>
      simp only [joinPairs, map_neg, Finsupp.linearCombination_single, push_single,
        cycleEntries, Prod.swap, Finsupp.smul_single, smul_eq_mul, mul_comm r s]
      exact add_neg_cancel _

/-- The triple bracket less its value is a derivation in the last argument. -/
theorem tripleDefect_mul_right (a b c d : FreeGroup (Fin n)) :
    tripleDefect K a b (c * d) =
      push K (lastR d) (tripleDefect K a b c) + push K (firstL c) (tripleDefect K a b d) := by
  have h : eightTerms K a b (c * d) =
      push K (lastR d) (eightTerms K a b c) + push K (firstL c) (eightTerms K a b d) := by
    simp only [eightTerms, map_add, map_sub, push_single, firstL, lastR, mul_one, one_mul,
      mul_assoc]
    abel
  have hc : ∀ u : Pairs K n, bracketFirst K (c * d) u =
      push K (fun z => (z.1 * d, z.2.1, z.2.2)) (bracketFirst K c u) +
        push K (fun z => (z.1, c * z.2.1, z.2.2)) (bracketFirst K d u) := fun u => by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | single z r =>
      simp only [bracketFirst_single, swappedBracket_mul_left, map_add, map_smul, smul_add,
        push_push]
      rfl
  have hcancel := joinPairs_cancel (swappedBracket K a c) (swappedBracket K b d)
  rw [← swappedBracket_swap] at hcancel
  simp only [tripleDefect, tripleBracket, h, swappedBracket_mul_right b c d,
    swappedBracket_mul_left c d a, hc, map_add, map_sub, map_smul, smul_add, bracketFirst_outR,
    bracketFirst_outL, bracketFirst_inR, bracketFirst_inL, push_push]
  rw [eq_neg_of_add_eq_zero_left hcancel]
  simp only [Function.comp_def, firstL, lastR, cycleEntries]
  abel

/-- The interchanged double bracket of two generators, in one formula. -/
theorem swappedBracket_of (i j : Fin n) :
    swappedBracket K (of i) (of j) = halfSign K ((j : ℤ) - i) •
        (-Finsupp.single (of j, of i) 1 + Finsupp.single (1, of i * of j) 1 +
          Finsupp.single (of j * of i, 1) 1 - Finsupp.single (of i, of j) 1) +
      (if i = j then (1 / 2 : K) else 0) •
        (-Finsupp.single (1, of i * of j) 1 + Finsupp.single (of i * of j, 1) 1) := by
  rw [swappedBracket]
  by_cases h : i = j
  · subst h
    rw [doubleBracket_of_self, if_pos rfl, sub_self, halfSign_zero, zero_smul, zero_add]
    simp only [map_smul, map_add, map_neg, push_single, Prod.swap]
  · rw [doubleBracket_of_ne h, if_neg h, zero_smul, add_zero]
    simp only [map_smul, map_add, map_sub, map_neg, push_single, Prod.swap]

variable [CharZero K]

/-- The triple bracket of generators is a quarter of the eight terms. -/
theorem tripleDefect_of (i j k : Fin n) :
    tripleDefect K (of i) (of j) (of k) = 0 := by
  simp only [tripleDefect, tripleBracket, eightTerms, swappedBracket_of, map_add, map_sub,
    map_neg, map_smul, bracketFirst_single, swappedBracket_mul_right, swappedBracket_one_right,
    push_single, map_zero, smul_zero, appendEntry, cycleEntries, outR, outL, mul_one, one_mul,
    one_smul, ← mul_assoc]
  rcases lt_trichotomy i j with hij | hij | hij <;>
    rcases lt_trichotomy j k with hjk | hjk | hjk <;>
      rcases lt_trichotomy i k with hik | hik | hik
  all_goals (first | omega | skip)
  all_goals subst_vars
  all_goals (try simp only [Fin.lt_def] at *)
  all_goals
    simp (disch := omega) only [halfSign_of_pos, halfSign_of_neg, halfSign_zero, sub_self,
      if_neg, ↓reduceIte, zero_smul, zero_add, add_zero, Fin.ext_iff]
    module

omit [CharZero K] in
/-- Where a derivation vanishes on the generators it vanishes. -/
theorem tripleDefect_eq_zero_of_generators (a b : FreeGroup (Fin n))
    (h : ∀ k, tripleDefect K a b (of k) = 0) (c : FreeGroup (Fin n)) :
    tripleDefect K a b c = 0 := by
  have h1 : tripleDefect K a b (1 : FreeGroup (Fin n)) = 0 := by
    have h2 := tripleDefect_mul_right (K := K) a b 1 1
    rw [mul_one, push_id K (lastR 1) fun z => by simp [lastR],
      push_id K (firstL 1) fun z => by simp [firstL]] at h2
    exact left_eq_add.1 h2
  induction c using FreeGroup.induction_on with
  | C1 => exact h1
  | of k => exact h k
  | inv_of k hk =>
    have h2 := tripleDefect_mul_right (K := K) a b (of k) (of k)⁻¹
    rw [mul_inv_cancel, h1, show tripleDefect K a b (of k) = 0 from hk, map_zero, zero_add]
      at h2
    have h3 := congrArg (push K (firstL (of k : FreeGroup (Fin n))⁻¹)) h2.symm
    rwa [map_zero, push_push, push_id K _ fun z => by simp [firstL]] at h3
  | mul c d hc hd => rw [tripleDefect_mul_right, hc, hd, map_zero, map_zero, add_zero]

/-- **The triple bracket is a quarter of the eight terms.** -/
theorem tripleDefect_eq_zero (a b c : FreeGroup (Fin n)) : tripleDefect K a b c = 0 := by
  have h1 : ∀ (i j : Fin n) c, tripleDefect K (of i) (of j) c = 0 := fun i j =>
    tripleDefect_eq_zero_of_generators _ _ (tripleDefect_of i j)
  have h2 : ∀ (i : Fin n) c d, tripleDefect K c (of i) d = 0 := fun i c =>
    tripleDefect_eq_zero_of_generators _ _ fun k => by
      rw [tripleDefect_cyclic (of i) (of k) c, h1, map_zero]
  refine tripleDefect_eq_zero_of_generators _ _ (fun k => ?_) c
  rw [tripleDefect_cyclic b (of k) a, h2, map_zero]

/-! ### The Jacobi identity -/

variable (K) in
/-- The bracket of classes, extended bilinearly. -/
def classBracketLinear : (ConjClasses (FreeGroup (Fin n)) →₀ K) →ₗ[K]
    (ConjClasses (FreeGroup (Fin n)) →₀ K) →ₗ[K] (ConjClasses (FreeGroup (Fin n)) →₀ K) :=
  Finsupp.linearCombination K fun x => Finsupp.linearCombination K fun y => classBracket K x y

variable (K) in
/-- The class of the product of three entries. -/
def tripleClass : Triples K n →ₗ[K] (ConjClasses (FreeGroup (Fin n)) →₀ K) :=
  push K fun z => ConjClasses.mk (z.1 * z.2.1 * z.2.2)

omit [CharZero K] in
/-- The bilinear bracket on two classes. -/
theorem classBracketLinear_single (x y : ConjClasses (FreeGroup (Fin n))) :
    classBracketLinear K (Finsupp.single x 1) (Finsupp.single y 1) = classBracket K x y := by
  simp [classBracketLinear]

omit [CharZero K] in
/-- The bracket of classes by the interchanged double bracket. -/
theorem classBracket_mk_swapped (a c : FreeGroup (Fin n)) :
    classBracket K (ConjClasses.mk a) (ConjClasses.mk c) =
      push K (fun z => ConjClasses.mk (z.1 * z.2)) (swappedBracket K a c) := by
  rw [classBracket_mk, swappedBracket, push_push]
  exact push_congr (fun z => conjClasses_mk_mul_comm _ _) _

omit [CharZero K] in
/-- A nested bracket of classes by the bracket of triples. -/
theorem classBracket_nested (a b c : FreeGroup (Fin n)) :
    classBracketLinear K (Finsupp.single (ConjClasses.mk a) 1)
        (classBracket K (ConjClasses.mk b) (ConjClasses.mk c)) =
      tripleClass K (bracketFirst K a (swappedBracket K b c)) -
        tripleClass K (bracketFirst K a (swappedBracket K c b)) := by
  rw [swappedBracket_swap b c, map_neg, map_neg, sub_neg_eq_add, classBracket_mk_swapped]
  induction swappedBracket K b c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single z r =>
    rw [push_single, push_single, bracketFirst_single, bracketFirst_single,
      show (Finsupp.single (ConjClasses.mk (z.1 * z.2)) r :
          ConjClasses (FreeGroup (Fin n)) →₀ K) =
        r • Finsupp.single (ConjClasses.mk (z.1 * z.2)) 1 by simp,
      map_smul, classBracketLinear_single, classBracket_mk_swapped, swappedBracket_mul_right]
    simp only [tripleClass, map_smul, map_add, push_push, smul_add, Prod.swap]
    congr 2 <;> refine push_congr (fun w => ?_) _
    · simp [appendEntry, outR, mul_assoc]
    · show ConjClasses.mk (z.1 * w.1 * w.2) = ConjClasses.mk (w.1 * w.2 * z.1)
      rw [mul_assoc, conjClasses_mk_mul_comm]

omit [CharZero K] in
/-- The class of a product of three entries is cyclically invariant. -/
theorem tripleClass_cycleEntries (u : Triples K n) :
    tripleClass K (push K cycleEntries u) = tripleClass K u := by
  rw [tripleClass, push_push]
  refine push_congr (fun z => ?_) u
  show ConjClasses.mk (z.2.2 * z.1 * z.2.1) = ConjClasses.mk (z.1 * z.2.1 * z.2.2)
  rw [mul_assoc, conjClasses_mk_mul_comm]

/-- The cyclic sum of the products of the triple bracket is zero. -/
theorem tripleClass_cyclicSum (a b c : FreeGroup (Fin n)) :
    tripleClass K (bracketFirst K a (swappedBracket K b c)) +
      tripleClass K (bracketFirst K b (swappedBracket K c a)) +
        tripleClass K (bracketFirst K c (swappedBracket K a b)) = 0 := by
  have h := congrArg (tripleClass K) (tripleDefect_eq_zero (K := K) a b c)
  simp only [tripleDefect, tripleBracket, map_sub, map_add, map_smul, map_zero,
    tripleClass_cycleEntries] at h
  have he : tripleClass K (eightTerms K a b c) = 0 := by
    simp only [eightTerms, tripleClass, map_add, map_sub, push_single, mul_one, one_mul,
      mul_assoc]
    abel
  rwa [he, smul_zero, sub_zero] at h

/-- **The Jacobi identity.** -/
theorem classBracketLinear_jacobi (x y z : ConjClasses (FreeGroup (Fin n)) →₀ K) :
    classBracketLinear K x (classBracketLinear K y z) +
      classBracketLinear K y (classBracketLinear K z x) +
        classBracketLinear K z (classBracketLinear K x y) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add, LinearMap.add_apply]
    rw [← add_zero (0 : ConjClasses (FreeGroup (Fin n)) →₀ K)]
    nth_rewrite 1 [← hu]
    rw [← hv]
    abel
  | single x r =>
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add, LinearMap.add_apply]
    rw [← add_zero (0 : ConjClasses (FreeGroup (Fin n)) →₀ K)]
    nth_rewrite 1 [← hu]
    rw [← hv]
    abel
  | single y s =>
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add, LinearMap.add_apply]
    rw [← add_zero (0 : ConjClasses (FreeGroup (Fin n)) →₀ K)]
    nth_rewrite 1 [← hu]
    rw [← hv]
    abel
  | single z t =>
    rw [← Finsupp.smul_single_one x r, ← Finsupp.smul_single_one y s,
      ← Finsupp.smul_single_one z t]
    simp only [map_smul, LinearMap.smul_apply, classBracketLinear_single, smul_smul]
    obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective x
    obtain ⟨b, rfl⟩ := ConjClasses.mk_surjective y
    obtain ⟨c, rfl⟩ := ConjClasses.mk_surjective z
    rw [classBracket_nested, classBracket_nested, classBracket_nested,
      eq_neg_of_add_eq_zero_right (tripleClass_cyclicSum (K := K) a b c),
      eq_neg_of_add_eq_zero_right (tripleClass_cyclicSum (K := K) a c b)]
    module

omit [CharZero K] in
/-- The trivial class is central. -/
theorem classBracket_one_left (x : ConjClasses (FreeGroup (Fin n))) :
    classBracket K (ConjClasses.mk 1) x = 0 := by
  obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective x
  rw [classBracket_mk, doubleBracket_one_left, map_zero]

end GoldmanTuraev.Gap

end
