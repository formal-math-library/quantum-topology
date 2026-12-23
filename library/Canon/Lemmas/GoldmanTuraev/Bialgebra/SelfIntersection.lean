/-
The self-intersection map of the gap formulas.
-/
import Canon.Lemmas.GoldmanTuraev.Bialgebra.Action

/-!
# The self-intersection map

The self-intersection map `μ` is determined by its product rule and its vanishing on the
generators; the cobracket of classes is read from it.  Two identities relate it to the double
bracket: how `μ` crosses the double bracket, and how the loops split off by `μ` act on a generator.

## Main definitions and results

* `GoldmanTuraev.Gap.selfIntersection`: the map `μ`.
* `GoldmanTuraev.Gap.selfIntersection_mul`, `GoldmanTuraev.Gap.selfIntersection_of`: its rules.
* `GoldmanTuraev.Gap.classCobracket_eq_selfIntersection`: `δ⁺ = -alt (1 ⊗ |·|) μ + |·| ∧ 1`.
* `GoldmanTuraev.Gap.selfIntersection_cross`, `GoldmanTuraev.Gap.selfIntersection_action`.
-/

open FreeGroup (of)

noncomputable section

namespace GoldmanTuraev.Gap

variable {n : ℕ} {K : Type*} [Field K]


variable (K) in
/-- Formal sums of a class and two elements. -/
abbrev Marked (n : ℕ) : Type _ :=
  ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) × FreeGroup (Fin n) →₀ K

variable (K) in
/-- The self-intersection map `μ`. -/
def selfIntersection (g : FreeGroup (Fin n)) :
    ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) →₀ K :=
  -basedCobracket K g +
    (1 / 2 : K) • (Finsupp.single (ConjClasses.mk g, 1) 1 - Finsupp.single (ConjClasses.mk 1, g) 1)

variable (K) in
/-- The term by which `μ` fails to be a derivation: the first entry of `κ` made a free loop. -/
def joinTerm (g h : FreeGroup (Fin n)) :
    ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) →₀ K :=
  -push K splitLoop (doubleBracket K g h) +
    (1 / 2 : K) • (Finsupp.single (ConjClasses.mk 1, g * h) 1 +
    Finsupp.single (ConjClasses.mk (g * h), 1) 1 - Finsupp.single (ConjClasses.mk g, h) 1 -
      Finsupp.single (ConjClasses.mk h, g) 1)

theorem selfIntersection_one : selfIntersection K (1 : FreeGroup (Fin n)) = 0 := by
  simp [selfIntersection, basedCobracket_one]

variable [CharZero K]

/-- **The product rule.** -/
theorem selfIntersection_mul (g h : FreeGroup (Fin n)) :
    selfIntersection K (g * h) = push K (loopR h) (selfIntersection K g) +
      push K (loopL g) (selfIntersection K h) + joinTerm K g h := by
  simp only [selfIntersection, joinTerm, basedCobracket_mul, map_add, map_sub, map_neg, map_smul,
    push_single, loopL, loopR, one_mul, mul_one]
  module

/-- `μ` vanishes on the generators. -/
theorem selfIntersection_of (i : Fin n) : selfIntersection K (of i) = 0 := by
  rw [selfIntersection, basedCobracket_of]
  module

/-- **The cobracket of classes by `μ`.** -/
theorem classCobracket_eq_selfIntersection (g : FreeGroup (Fin n)) :
    classCobracket K (ConjClasses.mk g) =
      -(push K (fun m => (m.1, ConjClasses.mk m.2)) (selfIntersection K g) -
          push K (fun m => (ConjClasses.mk m.2, m.1)) (selfIntersection K g)) +
        (Finsupp.single (ConjClasses.mk g, ConjClasses.mk 1) 1 -
          Finsupp.single (ConjClasses.mk 1, ConjClasses.mk g) 1) := by
  simp only [classCobracket_mk, skewClasses, LinearMap.sub_apply, selfIntersection, map_add,
    map_sub, map_neg, map_smul, push_single]
  module

/-! ### `μ` and the double bracket -/

variable (K) in
/-- How `μ` crosses the double bracket. -/
def crossTerm (a b : FreeGroup (Fin n)) : Marked K n :=
  spread K (fun z => push K (fun m => (m.1, m.2, z.2)) (selfIntersection K z.1) +
      push K (fun m => (m.1, z.1, m.2)) (selfIntersection K z.2)) (doubleBracket K a b) -
    spread K (fun m => push K (fun z => (m.1, z.1, z.2)) (doubleBracket K m.2 b))
      (selfIntersection K a) -
    spread K (fun m => push K (fun z => (m.1, z.1, z.2)) (doubleBracket K a m.2))
      (selfIntersection K b)

variable (K) in
/-- The value of `crossTerm`. -/
def crossValue (a b : FreeGroup (Fin n)) : Marked K n :=
  (1 / 2 : K) • (push K (fun z => (ConjClasses.mk z.1, 1, z.2)) (doubleBracket K a b) +
      push K (fun z => (ConjClasses.mk z.2, z.1, 1)) (doubleBracket K a b)) +
    (1 / 4 : K) • (-Finsupp.single (ConjClasses.mk 1, a * b, 1) 1 +
      Finsupp.single (ConjClasses.mk 1, 1, b * a) 1 +
      Finsupp.single (ConjClasses.mk a, b, 1) 1 - Finsupp.single (ConjClasses.mk a, 1, b) 1 +
      Finsupp.single (ConjClasses.mk b, a, 1) 1 - Finsupp.single (ConjClasses.mk b, 1, a) 1)

/-- The crossing less its value is skew. -/
theorem crossDefect_swap (a b : FreeGroup (Fin n)) :
    crossTerm K b a - crossValue K b a =
      -push K (fun q => (q.1, q.2.2, q.2.1)) (crossTerm K a b - crossValue K a b) := by
  rw [crossTerm, crossValue, spread_eq_of_swap _ a b, push_eq_of_swap _ a b,
    push_eq_of_swap _ a b]
  simp only [fun f y => push_eq_of_swap (K := K) (n := n)
    (β := ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) × FreeGroup (Fin n)) f y b]
  simp only [fun f y => push_eq_of_swap (K := K) (n := n)
    (β := ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) × FreeGroup (Fin n)) f a y]
  simp only [crossTerm, crossValue, map_add, map_sub, map_neg, map_smul, spread_neg, spread_add,
    push_spread, push_push, push_single, Function.comp_def]
  module

/-- The crossing less its value is a derivation in the first argument. -/
theorem crossDefect_mul (a a' b : FreeGroup (Fin n)) :
    crossTerm K (a * a') b - crossValue K (a * a') b =
      push K (fun q => (q.1, q.2.1, q.2.2 * a')) (crossTerm K a b - crossValue K a b) +
        push K (fun q => (q.1, a * q.2.1, q.2.2)) (crossTerm K a' b - crossValue K a' b) := by
  have h := doubleBracket_triple (K := K) (fun p => (ConjClasses.mk p.1, p.2.1, p.2.2)) a b a'
  rw [spread_eq_of_swap _ a' b] at h
  simp only [fun f y => push_eq_of_swap (K := K) (n := n)
    (β := ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) × FreeGroup (Fin n)) f y b] at h
  simp only [eightTerms, map_add, map_sub, push_single, spread_neg,
    conjClasses_mk_mul_comm a' a] at h
  simp only [crossTerm, crossValue, selfIntersection_mul, joinTerm, doubleBracket_mul_left,
    map_add, map_sub, map_neg, map_smul, smul_add, smul_sub, smul_neg, spread_add, spread_sub,
    spread_neg, spread_smul, spread_push, push_spread, push_push,
    push_single, spread_single, one_smul, spread_single_eq_push, Function.comp_def, outL_eq,
    outR_eq, loopL_eq, loopR_eq, splitLoop_eq, mul_one, one_mul, mul_assoc,
    doubleBracket_one_left, map_zero, smul_zero, add_zero]
  have c₁ := spread_push_comm (K := K) (fun (z : FreeGroup (Fin n) × FreeGroup (Fin n))
      (m : ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n)) => (m.1, m.2 * z.1, z.2))
    (doubleBracket K a' b) (selfIntersection K a)
  have c₂ := spread_push_comm (K := K) (fun (z : FreeGroup (Fin n) × FreeGroup (Fin n))
      (m : ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n)) => (m.1, z.1, z.2 * m.2))
    (doubleBracket K a b) (selfIntersection K a')
  linear_combination (norm := module) h + c₁ + c₂

/-- The crossing of two generators. -/
theorem crossDefect_of (i j : Fin n) :
    crossTerm K (of i) (of j) - crossValue K (of i) (of j) = 0 := by
  simp only [crossTerm, crossValue, doubleBracket_of, selfIntersection_of, selfIntersection_one,
    selfIntersection_mul, joinTerm, map_add, map_sub, map_neg, map_smul, map_zero, spread_single,
    push_single, one_smul, splitLoop, add_zero, zero_add]
  rcases lt_trichotomy i j with hij | hij | hij
  all_goals
    first
    | subst hij
      simp only [sub_self, halfSign_zero, ↓reduceIte, zero_smul, zero_add]
      module
    | simp only [Fin.lt_def] at hij
      simp (disch := omega) only [halfSign_of_pos, halfSign_of_neg, if_neg, Fin.ext_iff,
        zero_smul, add_zero, conjClasses_mk_mul_comm (of j) (of i)]
      module

/-- **The crossing of `μ` and the double bracket.** -/
theorem selfIntersection_cross (a b : FreeGroup (Fin n)) :
    crossTerm K a b = crossValue K a b := by
  have key : ∀ b, (∀ i, crossTerm K (of i) b - crossValue K (of i) b = 0) →
      ∀ a, crossTerm K a b - crossValue K a b = 0 := fun b h a => by
    let L : FreeGroup (Fin n) → Marked K n →+ Marked K n :=
      fun a => (push K fun q => (q.1, a * q.2.1, q.2.2)).toAddMonoidHom
    let R : FreeGroup (Fin n) → Marked K n →+ Marked K n :=
      fun a => (push K fun q => (q.1, q.2.1, q.2.2 * a)).toAddMonoidHom
    have hR : ∀ m, R 1 m = m := fun m => push_id K _ (fun z => by simp) m
    have hL : ∀ a, Function.Injective (L a) := fun a =>
      Finsupp.mapDomain_injective (M := K) fun p q hpq => by simpa [Prod.ext_iff] using hpq
    exact eq_zero_of_mul_rule (α := Marked K n) (fun a => crossTerm K a b - crossValue K a b) L R
      (fun a a' => crossDefect_mul a a' b) hR hL h a
  refine sub_eq_zero.1 (key b (fun i => ?_) a)
  rw [crossDefect_swap b (of i), key (of i) (fun j => crossDefect_of j i), map_zero, neg_zero]

/-! ### The loops split off by `μ` acting on a generator -/

variable (K) in
/-- The loops split off by `μ` acting on `x`, less their value. -/
def actionDefect (x b : FreeGroup (Fin n)) : Pairs K n :=
  spread K (fun m => push K (fun q => (q, m.2)) (classAction K m.1 x)) (selfIntersection K b) -
    spread K (fun z => push K (fun w => (w.2, w.1)) (doubleBracket K z.2 z.1))
      (doubleBracket K x b) -
    (1 / 2 : K) • push K (fun q => (q, 1)) (classAction K (ConjClasses.mk b) x) -
    (1 / 4 : K) • (Finsupp.single (b * x, 1) 1 - Finsupp.single (1, b * x) 1 -
      Finsupp.single (x * b, 1) 1 + Finsupp.single (1, x * b) 1)

/-- It is a derivation in the second argument. -/
theorem actionDefect_mul (x b c : FreeGroup (Fin n)) :
    actionDefect K x (b * c) =
      push K (outR c) (actionDefect K x b) + push K (inL b) (actionDefect K x c) := by
  have h := doubleBracket_triple (K := K) (fun p => (p.2.1 * p.1, p.2.2)) x b c
  simp only [fun f y => push_eq_of_swap (K := K) (n := n)
    (β := FreeGroup (Fin n) × FreeGroup (Fin n)) f y x] at h
  simp only [eightTerms, map_add, map_sub, push_single, spread_neg, mul_one, one_mul,
    mul_assoc] at h
  simp only [actionDefect, selfIntersection_mul, joinTerm, doubleBracket_mul_right, map_add,
    map_sub, map_neg, map_smul, smul_add, smul_sub, spread_push, push_spread,
    push_push, push_single, spread_single, one_smul, doubleBracket_one_left, map_zero, smul_zero,
    Function.comp_def, doubleBracket_mul_left, classAction_mk, spread_add, inL_eq,
    inR_eq, outL_eq, outR_eq, loopL_eq, loopR_eq, splitLoop_eq, mul_one, one_mul, mul_assoc]
  linear_combination (norm := module) h

/-- Its value on two generators. -/
theorem actionDefect_of (i j : Fin n) : actionDefect K (of i) (of j) = 0 := by
  simp only [actionDefect, selfIntersection_of, classAction_of_left, doubleBracket_of,
    map_add, map_sub, map_neg, map_smul, map_zero, spread_single, push_single, one_smul,
    smul_zero, doubleBracket_one_left, doubleBracket_one_right, add_zero, zero_sub,
    sub_zero, neg_zero]
  rcases lt_trichotomy i j with hij | hij | hij
  all_goals
    first
    | subst hij
      simp only [sub_self, halfSign_zero, ↓reduceIte, zero_smul, zero_add]
      module
    | simp only [Fin.lt_def] at hij
      simp (disch := omega) only [halfSign_of_pos, halfSign_of_neg, if_neg, Fin.ext_iff,
        zero_smul, add_zero]
      module

/-- **The loops split off by `μ` acting on a generator.** -/
theorem selfIntersection_action (i : Fin n) (b : FreeGroup (Fin n)) :
    spread K (fun m => push K (fun q => (q, m.2)) (classAction K m.1 (of i)))
        (selfIntersection K b) =
      spread K (fun z => push K (fun w => (w.2, w.1)) (doubleBracket K z.2 z.1))
          (doubleBracket K (of i) b) +
        (1 / 2 : K) • push K (fun q => (q, 1)) (classAction K (ConjClasses.mk b) (of i)) +
        (1 / 4 : K) • (Finsupp.single (b * of i, 1) 1 - Finsupp.single (1, b * of i) 1 -
          Finsupp.single (of i * b, 1) 1 + Finsupp.single (1, of i * b) 1) := by
  have h : actionDefect K (of i) b = 0 := by
    refine eq_zero_of_mul_rule (actionDefect K (of i))
      (fun b => (push K (inL b)).toAddMonoidHom)
      (fun c => (push K (outR c)).toAddMonoidHom) (actionDefect_mul (of i))
      (fun m => push_id K _ (fun z => by simp [outR]) m)
      (fun a => Finsupp.mapDomain_injective fun p q h => ?_) (actionDefect_of i) b
    simpa [inL, Prod.ext_iff] using h
  rw [actionDefect] at h
  linear_combination (norm := module) h

end GoldmanTuraev.Gap

end
