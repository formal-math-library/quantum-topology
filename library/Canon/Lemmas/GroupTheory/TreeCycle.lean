/-
Closed chains of conjugate elements along a tree and free abelian subgroups of rank two.
-/
import Canon.Lemmas.GroupTheory.TreeTranslation
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Relation
import Mathlib.Tactic.Group

/-!
# Closed chains along a tree

A group acts on a tree.  Each state of a relation has a vertex, a neighbour of it from which one
arrives, and an element fixing the vertex.  A step of the relation is an element of the group that
carries the next vertex to a neighbour of the present one other than that from which one arrived,
and the next element to the present one or its inverse.  A closed chain of steps then gives a free
abelian subgroup of rank two which contains the element of its start.

## Main results

* `SimpleGraph.IsTree.exists_int_prod_of_cycle`: the free abelian subgroup.
-/

open Function

namespace SimpleGraph.IsTree

variable {V W α : Type*} [Group W] [MulAction W V] {T : SimpleGraph V}

/-- What a chain of steps from one state to another provides: a path without backtracking in the
tree and a group element that carries the end of the chain to the end of the path. -/
private def Chain (T : SimpleGraph V) (pos nb : α → V) (core : α → W) (x y : α) : Prop :=
  ∃ (δ : W) (n : ℕ) (e : ℕ → V), 1 ≤ n ∧ e 0 = pos x ∧ e 1 ≠ nb x ∧
    (∀ i < n, T.Adj (e i) (e (i + 1))) ∧ (∀ i, i + 2 ≤ n → e (i + 2) ≠ e i) ∧
    e n = δ • pos y ∧ e (n - 1) = δ • nb y ∧
    (core x = δ * core y * δ⁻¹ ∨ core x = (δ * core y * δ⁻¹)⁻¹)

/-- A chain followed by a step is a chain. -/
private theorem Chain.step {pos nb : α → V} {core : α → W}
    (hact : ∀ (g : W) {a b : V}, T.Adj a b → T.Adj (g • a) (g • b)) {x y z : α}
    (h : Chain T pos nb core x y) {δ' : W} (hadj : T.Adj (pos y) (δ' • pos z))
    (hnb : δ' • nb z = pos y) (hne : δ' • pos z ≠ nb y)
    (hcore : core y = δ' * core z * δ'⁻¹ ∨ core y = (δ' * core z * δ'⁻¹)⁻¹) :
    Chain T pos nb core x z := by
  obtain ⟨δ, n, e, hn, he0, he1, hea, hen, hey, hey', hc⟩ := h
  refine ⟨δ * δ', n + 1, fun i => if i ≤ n then e i else δ • δ' • pos z, by omega, ?_, ?_,
    fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_⟩
  · simpa using he0
  · simpa [hn] using he1
  · rcases Nat.lt_or_ge i n with h | h
    · simp only [if_pos h.le, if_pos (show i + 1 ≤ n by omega)]
      exact hea i h
    · obtain rfl : i = n := by omega
      simp only [le_refl, if_true, show ¬ (i + 1 ≤ i) by omega, if_false, hey]
      exact hact δ hadj
  · rcases Nat.lt_or_ge (i + 1) n with h | h
    · simp only [if_pos (show i + 2 ≤ n by omega), if_pos (show i ≤ n by omega)]
      exact hen i (by omega)
    · obtain rfl : i = n - 1 := by omega
      simp only [if_neg (show ¬ n - 1 + 2 ≤ n by omega), if_pos (show n - 1 ≤ n by omega), hey']
      exact fun hh => hne ((MulAction.injective δ) hh)
  · simp [mul_smul]
  · simp only [Nat.add_sub_cancel, le_refl, if_true, mul_smul, hnb, hey]
  · have key : δ * (δ' * core z * δ'⁻¹) * δ⁻¹ = δ * δ' * core z * (δ * δ')⁻¹ := by group
    have key' : δ * (δ' * core z * δ'⁻¹)⁻¹ * δ⁻¹ = (δ * δ' * core z * (δ * δ')⁻¹)⁻¹ := by group
    rcases hcore with h | h <;> rcases hc with h' | h' <;>
      simp only [h, key, key', inv_inv] at h'
    · exact .inl h'
    · exact .inr h'
    · exact .inr h'
    · exact .inl h'

/-- **A closed chain gives a free abelian subgroup of rank two.** -/
theorem exists_int_prod_of_cycle (hT : T.IsTree)
    (hact : ∀ (g : W) {a b : V}, T.Adj a b → T.Adj (g • a) (g • b))
    {R : α → α → Prop} (pos nb : α → V) (core : α → W)
    (hstep : ∀ a b, R a b → ∃ δ : W, T.Adj (pos a) (δ • pos b) ∧ δ • nb b = pos a ∧
      δ • pos b ≠ nb a ∧ (core a = δ * core b * δ⁻¹ ∨ core a = (δ * core b * δ⁻¹)⁻¹))
    {x : α} (hcyc : Relation.TransGen R x x) (hfix : core x • pos x = pos x)
    (hord : ∀ m : ℤ, m ≠ 0 → core x ^ m ≠ 1) :
    ∃ f : Multiplicative (ℤ × ℤ) →* W, Injective f ∧ core x ∈ f.range := by
  have hchain : ∀ y, Relation.TransGen R x y → Chain T pos nb core x y := by
    intro y hy
    induction hy with
    | @single y h =>
      obtain ⟨δ, hadj, hnb, hne, hc⟩ := hstep x y h
      refine ⟨δ, 1, fun i => if i = 0 then pos x else δ • pos y, le_rfl, if_pos rfl, ?_,
        fun i hi => ?_, fun i hi => absurd hi (by omega), ?_, ?_, hc⟩
      · simpa using hne
      · obtain rfl : i = 0 := by omega
        simpa using hadj
      · simp
      · simp [hnb]
    | tail _ h ih =>
      obtain ⟨δ, hadj, hnb, hne, hc⟩ := hstep _ _ h
      exact ih.step hact hadj hnb hne hc
  obtain ⟨δ, n, e, hn, he0, he1, hea, hen, hey, hey', hc⟩ := hchain x hcyc
  let E : ℕ → V := fun i => δ ^ (i / n) • e (i % n)
  have hn0 : 0 < n := by omega
  have hEle : ∀ q r, r ≤ n → E (q * n + r) = δ ^ q • e r := by
    intro q r hr
    rcases hr.eq_or_lt with rfl | h
    · show δ ^ ((q * r + r) / r) • e ((q * r + r) % r) = _
      rw [show q * r + r = (q + 1) * r by ring, Nat.mul_div_cancel _ hn0, Nat.mul_mod_left, he0,
        hey, pow_succ, mul_smul]
    · show δ ^ ((q * n + r) / n) • e ((q * n + r) % n) = _
      rw [mul_comm q n, Nat.mul_add_div hn0, Nat.div_eq_of_lt h, add_zero, Nat.mul_add_mod,
        Nat.mod_eq_of_lt h]
  have hsplit : ∀ i, ∃ q r, r < n ∧ i = q * n + r := fun i =>
    ⟨i / n, i % n, Nat.mod_lt _ hn0, (Nat.div_add_mod' i n).symm⟩
  have hEadj : ∀ i, T.Adj (E i) (E (i + 1)) := by
    intro i
    obtain ⟨q, r, hr, rfl⟩ := hsplit i
    rw [hEle q r hr.le, add_assoc, hEle q (r + 1) hr]
    exact hact _ (hea r hr)
  have hEne : ∀ i, E (i + 2) ≠ E i := by
    intro i
    obtain ⟨q, r, hr, rfl⟩ := hsplit i
    rw [hEle q r hr.le, add_assoc]
    rcases Nat.lt_or_ge (r + 1) n with h | h
    · rw [hEle q (r + 2) h]
      exact fun hh => hen r h (MulAction.injective _ hh)
    · obtain rfl : r = n - 1 := by omega
      rw [show q * n + (n - 1 + 2) = (q + 1) * n + 1 by rw [Nat.succ_mul]; omega,
        hEle (q + 1) 1 hn, hey', pow_succ, mul_smul]
      exact fun hh => he1 (MulAction.injective δ (MulAction.injective _ hh))
  have hshift : ∀ i, δ • E i = E (i + n) := by
    intro i
    obtain ⟨q, r, hr, rfl⟩ := hsplit i
    rw [hEle q r hr.le, show q * n + r + n = (q + 1) * n + r by ring, hEle (q + 1) r hr.le,
      pow_succ', mul_smul]
  have hg : ∀ m : ℤ, m ≠ 0 → δ ^ m • pos x ≠ pos x := fun m hm =>
    hT.zpow_smul_ne_of_shift hact E hEadj hEne (by omega) hshift hm (pos x)
  obtain ⟨f, hf, hf1, -⟩ := exists_int_prod_of_shift (a := 1) hg hfix hord one_ne_zero (by
    simp only [zpow_one, zpow_neg]
    rcases hc with h | h
    · exact .inl h.symm
    · exact .inr (by conv_rhs => rw [h, inv_inv]))
  exact ⟨f, hf, Multiplicative.ofAdd (1, 0), by rw [hf1, zpow_one]⟩

end SimpleGraph.IsTree
