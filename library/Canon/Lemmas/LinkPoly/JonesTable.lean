/-
The Jones state sum of a link diagram from tables of its arcs and directions.
-/
import Canon.LinkPoly.Jones
import Canon.Lemmas.Diagram.Dart
import Canon.Lemmas.Diagram.MoveSigns
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Jones state sum from tables

The number of circles of a state of a link diagram is a number of cycles of a permutation of the
darts.  This file counts the cycles of a permutation by walking along each of them once, which is
fast enough for the kernel to evaluate the Jones state sum of diagrams with five or six crossings
at a unit of a finite ring.

## Main definitions and results

* `Diagram.orbitLeast`, `Diagram.numCycles_eq_card_orbitLeast`: the cycles of a permutation are
  counted by their least elements for an injective numbering of the points.
* `Diagram.PD.circlesOf`, `Diagram.PD.componentsOf`: the numbers of circles of a state and of
  components of a code, computed from a table of the arcs.
* `Diagram.PD.edgeOfTable`, `Diagram.PD.outOfTable`: the maps of the darts given by lists.
* `LinkPoly.jonesOf`, `LinkPoly.jonesAt_eq_jonesOf`: the Jones state sum of a code with one
  component, for every orientation, from a table of the arcs and a table of directions.
* `Diagram.PD.profileOf`, `LinkPoly.pow_mul_jones_of_tables`: the Jones polynomial of a code
  with one component, multiplied by a power of `t ^ (1 / 2)` that clears its denominators, as a
  polynomial read off from the list of the states of the code.
-/

namespace Diagram

/-- Whether `r a ≤ r b'` for each of the `k` points `b' = b, σ b, σ (σ b), …`. -/
def orbitLeast {α : Type*} (σ : α → α) (r : α → ℕ) (a : α) : ℕ → α → Bool
  | 0, _ => true
  | k + 1, b => decide (r a ≤ r b) && orbitLeast σ r a k (σ b)

/-- `orbitLeast σ r a k b` says that `r a ≤ r (σ^[i] b)` for all `i < k`. -/
theorem orbitLeast_eq_true_iff {α : Type*} (σ : α → α) (r : α → ℕ) (a : α) (k : ℕ) (b : α) :
    orbitLeast σ r a k b = true ↔ ∀ i < k, r a ≤ r (σ^[i] b) := by
  induction k generalizing b with
  | zero => simp [orbitLeast]
  | succ k ih =>
    rw [orbitLeast, Bool.and_eq_true, decide_eq_true_iff, ih]
    constructor
    · rintro ⟨h0, h⟩ i hi
      rcases i with _ | i
      · exact h0
      · exact h i (by omega)
    · intro h
      exact ⟨h 0 (by omega), fun i hi => h (i + 1) (by omega)⟩

/-- Two points in one cycle of a permutation of a finite type: the second is reached from the
first in fewer steps than the type has elements. -/
theorem exists_lt_card_pow_eq_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} {a b : α} (h : σ.SameCycle a b) :
    ∃ i < Fintype.card α, (σ ^ i) a = b := by
  by_cases ha : a ∈ σ.support
  · obtain ⟨i, hi, hb⟩ := h.exists_pow_eq_of_mem_support ha
    exact ⟨i, lt_of_lt_of_le hi (Finset.card_le_univ _), hb⟩
  · rw [Equiv.Perm.notMem_support] at ha
    have : Nonempty α := ⟨a⟩
    exact ⟨0, Fintype.card_pos, h.eq_of_left ha⟩

/-- The number of cycles of a permutation, counted by their least elements: for an injective
numbering `r` of the points, each cycle contains exactly one point `a` with `r a ≤ r b` for all
points `b` of the cycle, and these are the points found by `orbitLeast`. -/
theorem numCycles_eq_card_orbitLeast {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (r : α → ℕ) (hr : Function.Injective r) :
    numCycles σ =
      (Finset.univ.filter fun a => orbitLeast σ r a (Fintype.card α) a = true).card := by
  classical
  have key : ∀ a, orbitLeast σ r a (Fintype.card α) a = true ↔
      ∀ b, σ.SameCycle a b → r a ≤ r b := by
    intro a
    rw [orbitLeast_eq_true_iff]
    constructor
    · intro h b hb
      obtain ⟨i, hi, rfl⟩ := exists_lt_card_pow_eq_of_sameCycle hb
      have := h i hi
      rwa [← Equiv.Perm.iterate_eq_pow]
    · intro h i _
      apply h
      rw [Equiv.Perm.iterate_eq_pow]
      exact ⟨i, by simp⟩
  rw [numCycles_eq_natCard, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  symm
  let f : {a // orbitLeast σ r a (Fintype.card α) a = true} →
      Quotient (Equiv.Perm.SameCycle.setoid σ) := fun a => Quotient.mk _ a.1
  refine Nat.card_eq_of_bijective f ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩ ⟨a', ha'⟩ h
    have hs : σ.SameCycle a a' := Quotient.exact h
    have h1 := (key a).1 ha a' hs
    have h2 := (key a').1 ha' a hs.symm
    exact Subtype.ext (hr (le_antisymm h1 h2))
  · intro q
    induction q using Quotient.inductionOn with
    | _ b =>
      obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image
        (Finset.univ.filter fun a => σ.SameCycle b a) r ⟨b, by simp [Equiv.Perm.SameCycle.refl]⟩
      rw [Finset.mem_filter] at ha
      refine ⟨⟨a, (key a).2 fun c hc => hmin c ?_⟩, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, ha.2.trans hc⟩
      · exact Quotient.sound ha.2.symm

namespace PD

/-- The number `4 c + i` of the dart `(c, i)`. -/
def dartNumber {n : ℕ} (d : Fin n × ZMod 4) : ℕ := 4 * d.1.val + ZMod.val d.2

/-- Different darts have different numbers. -/
theorem dartNumber_injective {n : ℕ} : Function.Injective (dartNumber (n := n)) := by
  rintro ⟨c, i⟩ ⟨c', i'⟩ h
  have hi : ZMod.val i < 4 := ZMod.val_lt i
  have hi' : ZMod.val i' < 4 := ZMod.val_lt i'
  simp only [dartNumber] at h
  have h1 : c.val = c'.val := by omega
  have h2 : ZMod.val i = ZMod.val i' := by omega
  exact Prod.ext (Fin.ext h1) (ZMod.val_injective 4 h2)

/-- The number of cycles of a map `σ` of the darts of a code, counted by the darts that have the
least number in their cycle. -/
def cyclesOf (D : PD) (σ : D.Dart → D.Dart) : ℕ :=
  (Finset.univ.filter fun a : D.Dart =>
    orbitLeast σ dartNumber a (4 * D.numCrossings) a = true).card

/-- The number of cycles of a permutation of the darts is the number of darts that have the least
number in their cycle. -/
theorem numCycles_eq_cyclesOf (D : PD) (σ : Equiv.Perm D.Dart) :
    numCycles σ = D.cyclesOf σ := by
  rw [numCycles_eq_card_orbitLeast σ dartNumber dartNumber_injective]
  have hc : Fintype.card D.Dart = 4 * D.numCrossings := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_comm]
  rw [hc]
  rfl

/-- The number of circles of a state, computed from a table `e` of the arcs. -/
def circlesOf (D : PD) (e : D.Dart → D.Dart) (s : D.State) : ℕ :=
  D.cyclesOf (fun d => D.smooth s (e d)) / 2 + D.loops

/-- The number of circles of a state is the number computed from a table of the arcs. -/
theorem numCircles_eq_circlesOf (D : PD) {e : D.Dart → D.Dart} (he : ∀ d, D.edge d = e d)
    (s : D.State) : D.numCircles s = D.circlesOf e s := by
  have h : e = D.edge := funext fun d => (he d).symm
  subst h
  rw [numCircles, numCycles_eq_cyclesOf]
  rfl

/-- The number of components of a code, computed from a table `e` of the arcs. -/
def componentsOf (D : PD) (e : D.Dart → D.Dart) : ℕ :=
  D.cyclesOf (fun d => D.opp (e d)) / 2 + D.loops

/-- The number of components of a code is the number computed from a table of the arcs. -/
theorem numComponents_eq_componentsOf (D : PD) {e : D.Dart → D.Dart} (he : ∀ d, D.edge d = e d) :
    D.numComponentsB = D.componentsOf e := by
  have h : e = D.edge := funext fun d => (he d).symm
  subst h
  rw [numComponentsB, numCycles_eq_cyclesOf]
  rfl

/-- The map of the darts of a code given by a list: the dart with the number `k` is sent to the
dart `(c, i)`, where `(c, i)` is the entry `k` of the list; a dart without a valid entry is
fixed. -/
def edgeOfTable (D : PD) (t : List (ℕ × ℕ)) (d : D.Dart) : D.Dart :=
  match t[dartNumber d]? with
  | some (c, i) => if h : c < D.numCrossings then (⟨c, h⟩, (i : ZMod 4)) else d
  | none => d

/-- The labelling of the darts given by a list of truth values: the dart with the number `k` gets
the entry `k` of the list. -/
def outOfTable {n : ℕ} (t : List Bool) (d : Fin n × ZMod 4) : Bool := t.getD (dartNumber d) false

/-- The pairs (number of `B`-smoothings, number of circles) of all states of a code, the circles
counted from a table `e` of the arcs. -/
def profileOf (D : PD) (e : D.Dart → D.Dart) : Multiset (ℕ × ℕ) :=
  Finset.univ.val.map fun s : D.State =>
    ((Finset.univ.filter fun c => s c = true).card, D.circlesOf e s)

end PD

end Diagram

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The Jones state sum of a code at a unit `x` of a commutative ring, computed from a table `e`
of the arcs and a table `out` of the directions of the darts. -/
def jonesOf {R : Type*} [CommRing R] (x : Rˣ) (D : PD) (e : D.Dart → D.Dart)
    (out : D.Dart → Bool) : R :=
  (-1) ^ D.numCrossings *
      (x : R) ^ (Finset.univ.filter fun c : D.Crossing =>
        ((out (c, 0) == out (c, 1)) != D.oddOver c) = true).card *
      ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c : D.Crossing =>
        ((out (c, 0) == out (c, 1)) != D.oddOver c) = false).card) *
    ∑ s : D.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
      (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (D.circlesOf e s - 1)

/-- The Jones state sum of a code with one component at a unit of a commutative ring does not
depend on the orientation, and is computed by `jonesOf` from a table of the arcs and a table of
the directions of the darts for one orientation. -/
theorem jonesAt_eq_jonesOf {R : Type*} [CommRing R] (x : Rˣ) (D : PD) {e : D.Dart → D.Dart}
    (he : ∀ d, D.edge d = e d) {out : D.Dart → Bool} (h_edge : ∀ d, out (e d) = !out d)
    (h_opp : ∀ d, out (D.opp d) = !out d) (h1 : D.componentsOf e = 1) (o : D.Orientation) :
    jonesAt x D o = jonesOf x D e out := by
  have hcomp : D.numComponentsB = 1 := (D.numComponents_eq_componentsOf he).trans h1
  let o₀ : D.Orientation := ⟨out, fun d => by rw [he d]; exact h_edge d, h_opp, o.loopDir⟩
  have hs : ∀ c, D.sign o c = D.sign o₀ c := D.sign_eq_of_numComponents_eq_one hcomp o o₀
  have hp : (Finset.univ.filter fun c => D.sign o c = 1) =
      Finset.univ.filter fun c : D.Crossing =>
        ((out (c, 0) == out (c, 1)) != D.oddOver c) = true := by
    refine Finset.filter_congr fun c _ => ?_
    rw [hs c]
    show (if ((out (c, 0) == out (c, 1)) != D.oddOver c) = true then (1 : ℤ) else -1) = 1 ↔ _
    split_ifs with h <;> simp [h]
  have hm : (Finset.univ.filter fun c => D.sign o c = -1) =
      Finset.univ.filter fun c : D.Crossing =>
        ((out (c, 0) == out (c, 1)) != D.oddOver c) = false := by
    refine Finset.filter_congr fun c _ => ?_
    rw [hs c]
    show (if ((out (c, 0) == out (c, 1)) != D.oddOver c) = true then (1 : ℤ) else -1) = -1 ↔ _
    split_ifs with h <;> simp [h]
  unfold jonesAt jonesOf
  rw [hp, hm]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [D.numCircles_eq_circlesOf he s]

/-- The Jones state sum at a unit `x` of a code with one component, for every orientation, from
tables: the list `E` of the arcs, the list `O` of the directions of the darts for one orientation,
and the value `v` of `jonesOf` on these tables.  All hypotheses can be decided by computation. -/
theorem jonesAt_eq_of_tables {R : Type*} [CommRing R] (x : Rˣ) (D : PD) (E : List (ℕ × ℕ))
    (O : List Bool) (v : R)
    (h : (∀ d, D.edge d = D.edgeOfTable E d) ∧
      (∀ d : D.Dart, PD.outOfTable O (D.edgeOfTable E d) = !PD.outOfTable O d) ∧
      (∀ d : D.Dart, PD.outOfTable O (D.opp d) = !PD.outOfTable O d) ∧
      D.componentsOf (D.edgeOfTable E) = 1 ∧
      jonesOf x D (D.edgeOfTable E) (PD.outOfTable O) = v)
    (o : D.Orientation) : jonesAt x D o = v :=
  (jonesAt_eq_jonesOf x D h.1 h.2.1 h.2.2.1 h.2.2.2.1 o).trans h.2.2.2.2

/-! ### The Jones polynomial with its denominators cleared -/

/-- The state sum `jonesOf` with its denominators cleared, as a polynomial in `x`: for a code
with `n` crossings whose table `out` of directions makes `p` crossings positive and `m`
negative, and whose states have the pairs `L` of numbers of `B`-smoothings and of circles, none
with more than `C + 1` circles. -/
theorem pow_mul_jonesOf {R : Type*} [CommRing R] (x : Rˣ) (D : PD) (e : D.Dart → D.Dart)
    (out : D.Dart → Bool) {n p m C : ℕ} {L : List (ℕ × ℕ)} (hn : D.numCrossings = n)
    (hp : (Finset.univ.filter fun c : D.Crossing =>
      ((out (c, 0) == out (c, 1)) != D.oddOver c) = true).card = p)
    (hm : (Finset.univ.filter fun c : D.Crossing =>
      ((out (c, 0) == out (c, 1)) != D.oddOver c) = false).card = m)
    (hL : D.profileOf e = L) (hC : ∀ q ∈ L, q.2 - 1 ≤ C) :
    (x : R) ^ (2 * m + C) * jonesOf x D e out = (-1) ^ n * (x : R) ^ p *
      (L.map fun q => (x : R) ^ (q.1 + (C - (q.2 - 1))) * (-(x : R) ^ 2 - 1) ^ (q.2 - 1)).sum := by
  have hsum : ∑ s : D.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
      (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (D.circlesOf e s - 1) =
      (L.map fun q => (x : R) ^ q.1 * (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (q.2 - 1)).sum := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, ← hL, PD.profileOf, Multiset.map_map]
    rfl
  unfold jonesOf
  rw [hsum, hp, hm, hn]
  have hxy : (x : R) * ((x⁻¹ : Rˣ) : R) = 1 := Units.mul_inv x
  have h1 : (x : R) ^ (2 * m) * ((x⁻¹ : Rˣ) : R) ^ (2 * m) = 1 := by
    rw [← mul_pow, hxy, one_pow]
  have h2 : ∀ q ∈ L, (x : R) ^ C * ((x : R) ^ q.1 * (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (q.2 - 1)) =
      (x : R) ^ (q.1 + (C - (q.2 - 1))) * (-(x : R) ^ 2 - 1) ^ (q.2 - 1) := by
    intro q hq
    have e1 : -(x : R) - ((x⁻¹ : Rˣ) : R) = ((x⁻¹ : Rˣ) : R) * (-(x : R) ^ 2 - 1) := by
      linear_combination (x : R) * hxy
    have e2 : (x : R) ^ C = (x : R) ^ (C - (q.2 - 1)) * (x : R) ^ (q.2 - 1) := by
      rw [← pow_add, Nat.sub_add_cancel (hC q hq)]
    have e3 : (x : R) ^ (q.2 - 1) * ((x⁻¹ : Rˣ) : R) ^ (q.2 - 1) = 1 := by
      rw [← mul_pow, hxy, one_pow]
    rw [e1, mul_pow, e2, pow_add]
    linear_combination
      ((x : R) ^ (C - (q.2 - 1)) * (x : R) ^ q.1 * (-(x : R) ^ 2 - 1) ^ (q.2 - 1)) * e3
  rw [← List.map_congr_left h2, List.sum_map_mul_left, pow_add]
  linear_combination ((-1) ^ n * (x : R) ^ p * ((x : R) ^ C *
    (L.map fun q => (x : R) ^ q.1 * (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (q.2 - 1)).sum)) * h1

/-- **The Jones polynomial of a code with one component, with its denominators cleared, from
tables**: the list `E` of the arcs, the list `O` of the directions of the darts for one
orientation, the numbers `n` of crossings, `p` of positive and `m` of negative crossings, and the
list `L` of the pairs (number of `B`-smoothings, number of circles) of the states, none with more
than `C + 1` circles.  The hypotheses can be decided by computation, and the result holds for
every orientation. -/
theorem pow_mul_jones_of_tables (D : PD) (E : List (ℕ × ℕ)) (O : List Bool) {n p m C : ℕ}
    {L : List (ℕ × ℕ)}
    (h : (∀ d, D.edge d = D.edgeOfTable E d) ∧
      (∀ d : D.Dart, PD.outOfTable O (D.edgeOfTable E d) = !PD.outOfTable O d) ∧
      (∀ d : D.Dart, PD.outOfTable O (D.opp d) = !PD.outOfTable O d) ∧
      D.componentsOf (D.edgeOfTable E) = 1 ∧ D.numCrossings = n ∧
      (Finset.univ.filter fun c : D.Crossing =>
        ((PD.outOfTable O (c, 0) == PD.outOfTable O (c, 1)) != D.oddOver c) = true).card = p ∧
      (Finset.univ.filter fun c : D.Crossing =>
        ((PD.outOfTable O (c, 0) == PD.outOfTable O (c, 1)) != D.oddOver c) = false).card = m ∧
      D.profileOf (D.edgeOfTable E) = L)
    (hC : ∀ q ∈ L, q.2 - 1 ≤ C) (o : D.Orientation) :
    (T 1 : ℤ[T;T⁻¹]) ^ (2 * m + C) * jones D o = (-1) ^ n * T 1 ^ p *
      (L.map fun q =>
        (T 1 : ℤ[T;T⁻¹]) ^ (q.1 + (C - (q.2 - 1))) * (-T 1 ^ 2 - 1) ^ (q.2 - 1)).sum := by
  obtain ⟨he, h_edge, h_opp, h1, hn, hp, hm, hL⟩ := h
  have hj : jones D o = jonesOf (isUnit_T (R := ℤ) 1).unit D (D.edgeOfTable E) (PD.outOfTable O) :=
    jonesAt_eq_jonesOf _ D he h_edge h_opp h1 o
  rw [hj]
  exact pow_mul_jonesOf (isUnit_T (R := ℤ) 1).unit D _ _ hn hp hm hL hC

end LinkPoly
