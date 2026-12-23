/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.BandGraph.TurnTrace
import Mathlib.Analysis.Complex.Exponential

/-!
# The value of a band graph for small weights of an arc

A closed path that turns to different sides before and after a crossing has a band graph whose value
grows without bound when the next arc gets a small weight. So some good matching contains this arc
less often than the path crosses it.

## Main results

* `MarkedSurface.CrossingPath.exists_exit_eq_exit_ne`: a path turns to both sides, unless it goes
  round a fixed point.
* `MarkedSurface.CrossingPath.exp_le_bandValue_sq`: the value is large if the cross ratio is.
* `MarkedSurface.CrossingPath.exists_edgeCount_lt`: the matching.
-/

open scoped Classical

noncomputable section

namespace MarkedSurface.CrossingPath

open Cluster.Farey

variable {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d n : ℕ}

/-- In cyclic order the last entry comes before the first exit, by another side. -/
theorem entry_sub_one_ne_exit (c : CrossingPath side (n + 1)) (hc : c.IsClosed) (j : Fin (n + 1)) :
    c.entry (j - 1) ≠ c.exit j := by
  induction j using Fin.cases with
  | zero => exact hc.2.2 _ _ (by simp) rfl
  | succ j => exact c.entry_ne_exit _ _ (by simp [Fin.coe_sub_one])

open Fin.NatCast in
/-- A closed path whose lifted triangles are moved by a permutation without fixed points turns at
some crossing from one side to the other. -/
theorem exists_exit_eq_exit_ne {G C : Type*} [Group G] [MulAction G C]
    (c : CrossingPath side (n + 1)) (hc : c.IsClosed) {cl : ℕ → Fin 3 → C} {g : G}
    (hlink : ∀ i (hi : i < n + 1), cl (i + 1) (c.entry ⟨i, hi⟩) = cl i (c.exit ⟨i, hi⟩ + 1) ∧
      cl (i + 1) (c.entry ⟨i, hi⟩ + 1) = cl i (c.exit ⟨i, hi⟩))
    (hg : ∀ k, cl (n + 1) k = g • cl 0 k) (hfix : ∀ x : C, g • x ≠ x) :
    ∃ j, c.exit j = c.entry (j - 1) + 1 ∧ c.exit (j + 1) ≠ c.entry j + 1 := by
  -- a path that always turns to the same side goes round a fixed point
  have key : ∀ ε : Fin 3, (∀ i (hi : i < n + 1),
      cl (i + 1) (c.entry ⟨i, hi⟩ + (1 - ε)) = cl i (c.exit ⟨i, hi⟩ + ε)) →
      ¬ ∀ j, c.exit j + ε = c.entry (j - 1) + (1 - ε) := by
    intro ε hε h
    have h₁ : ∀ i (hi : i < n + 1), cl i (c.exit ⟨i, hi⟩ + ε) = cl 0 (c.exit 0 + ε) := by
      intro i
      induction i with
      | zero => exact fun _ => rfl
      | succ i ih =>
        intro hi
        rw [h, show (⟨i + 1, hi⟩ : Fin (n + 1)) - 1 = ⟨i, by omega⟩ from
          Fin.ext (by simp [Fin.coe_sub_one, Fin.ext_iff]), hε i (by omega), ih]
    refine hfix (cl 0 (c.exit 0 + ε)) ?_
    rw [← hg, ← h₁ n (by omega), ← hε, h, zero_sub]
    congr 3
    exact Fin.ext (by simp)
  by_contra! hcon
  by_cases hex : ∃ j, c.exit j = c.entry (j - 1) + 1
  · obtain ⟨j, hj⟩ := hex
    have h : ∀ i : ℕ, c.exit (j + i) = c.entry (j + i - 1) + 1 := by
      intro i
      induction i with
      | zero => simpa using hj
      | succ i ih => simpa [← add_assoc] using hcon _ ih
    refine key 0 (fun i hi => by simpa using (hlink i hi).2) fun k => ?_
    simpa using h (k - j).val
  · push Not at hex
    refine key 1 (fun i hi => by simpa using (hlink i hi).1) fun k => ?_
    exact (by decide : ∀ a b : Fin 3, a ≠ b + 1 → b ≠ a → a + 1 = b + (1 - 1)) _ _ (hex k)
      (c.entry_sub_one_ne_exit hc k)

open Fin.NatCast in
/-- The square of the value of a band is at least the cross ratio at a crossing before and after
which the path turns to different sides. -/
theorem exp_le_bandValue_sq {n : ℕ} (c : CrossingPath side (n + 1)) (hc : c.IsClosed)
    {glue : F × Fin 3 → F × Fin 3} (hglue : ∀ j, glue (c.exitDart j) = c.entryDart j)
    (hinv : ∀ a, glue (glue a) = a) (v : ι ⊕ E → ℝ)
    (hv : ∀ a, v (side (glue a).1 (glue a).2) = v (side a.1 a.2)) {j : Fin (n + 1)}
    (h₁ : c.exit j = c.entry (j - 1) + 1) (h₂ : c.exit (j + 1) ≠ c.entry j + 1) :
    Real.exp (v (side (c.face j.castSucc) (c.exit j + 1)) +
        v (side (c.face j.succ) (c.entry j + 1)) -
          v (side (c.face j.castSucc) (c.exit j + 2)) -
            v (side (c.face j.succ) (c.entry j + 2))) ≤
      c.bandValue (fun l => Real.exp (v l)) ^ 2 := by
  let z : F × Fin 3 → ℝ := fun a =>
    (v (side a.1 (a.2 + 1)) + v (side (glue a).1 ((glue a).2 + 1)) - v (side a.1 (a.2 + 2)) -
      v (side (glue a).1 ((glue a).2 + 2))) / 2
  have hsum := c.bandValue_eq_sum_turnMatrix hc hglue Real.expMonoidHom
    (fun l => Multiplicative.ofAdd (v l))
    (fun a b h => by
      have h' := congrArg Multiplicative.toAdd h
      simp only [toAdd_pow, nsmul_eq_mul] at h'
      exact Multiplicative.toAdd.injective (mul_left_cancel₀ (by norm_num) h'))
    (fun a => congrArg _ (hv a)) (fun a => Multiplicative.ofAdd (z a))
    (fun a => Multiplicative.toAdd.injective (by
      simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, z, hinv, nsmul_eq_mul]
      push_cast
      ring))
  simp only [Real.expMonoidHom_apply, toAdd_ofAdd] at hsum
  let t : Fin (n + 1) → Bool := fun k => decide (c.exit k ≠ c.entry (k - 1) + 1)
  let f : (Fin (n + 1) → Fin 2) → ℝ := fun σ => ∏ k, turnMatrix Real.expMonoidHom
    (Multiplicative.ofAdd (z (c.entryDart k))) (t k) (σ k) (σ (k - 1))
  have hpos : ∀ σ, 0 ≤ f σ := fun σ => Finset.prod_nonneg fun k _ => by
    generalize σ k = a
    generalize σ (k - 1) = b
    cases t k <;> fin_cases a <;> fin_cases b <;> simp [turnMatrix, Real.exp_nonneg]
  have hle : ∀ σ, f σ ≤ c.bandValue fun l => Real.exp (v l) := fun σ => by
    rw [hsum]
    exact Finset.single_le_sum (f := f) (fun σ _ => hpos σ) (Finset.mem_univ σ)
  have hj : j - 1 ≠ j := fun h => h₂ (by rw [← h, sub_add_cancel, h]; exact h₁.trans (by rw [h]))
  have hprod : f 1 * f (Pi.single j 1) = Real.exp (2 * z (c.entryDart j)) := by
    rw [← Finset.prod_mul_distrib, Finset.prod_eq_single j]
    · rw [Pi.single_eq_same, Pi.single_eq_of_ne hj,
        show t j = false from decide_eq_false (by simpa using h₁)]
      simp [turnMatrix, two_mul, Real.exp_add]
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk]
      by_cases hk' : k - 1 = j
      · obtain rfl : k = j + 1 := by rw [← hk', sub_add_cancel]
        rw [hk', Pi.single_eq_same, show t (j + 1) = true from
          decide_eq_true (by rwa [add_sub_cancel_right])]
        simp [turnMatrix, ← Real.exp_add]
      · rw [Pi.single_eq_of_ne hk']
        cases t k <;> simp [turnMatrix, ← Real.exp_add]
    · simp
  have hglue' : glue (c.entryDart j) = c.exitDart j := by rw [← hglue, hinv]
  calc _ = f 1 * f (Pi.single j 1) := by
        rw [hprod]
        congr 1
        simp only [z, hglue']
        simp only [entryDart, exitDart]
        ring
    _ ≤ _ := by
        rw [sq]
        exact mul_le_mul (hle 1) (hle _) (hpos _) ((hpos 1).trans (hle 1))

/-- The number of edges of a good matching that lie on the arc `a`. -/
def edgeCount (c : CrossingPath side d) (hc : c.IsClosed) (a : ι)
    (Q : Finset c.SnakeEdge) : ℕ :=
  ((c.descent Q).filter fun b => c.bandLabel hc b = Sum.inl a).card

/-- The number of crossings of the path with the arc `a`. -/
def labelCount (c : CrossingPath side d) (a : ι) : ℕ :=
  (Finset.univ.filter fun j => c.label j = a).card

/-- The weight of a good matching when the arc `a` weighs `t` and the others `1`. -/
theorem goodWeight_ite (c : CrossingPath side d) (hc : c.IsClosed) {A : Type*} [CommMonoid A]
    (a : ι) (t : A) (Q : Finset c.SnakeEdge) :
    c.goodWeight hc (fun i => if i = a then t else 1) Q = t ^ c.edgeCount hc a Q := by
  rw [goodWeight, edgeCount, ← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_congr rfl fun b _ => ?_
  rcases c.bandLabel hc b with i | i <;> simp

/-- The product of the weights of the crossed arcs when the arc `a` weighs `t` and the others
`1`. -/
theorem prod_label_ite (c : CrossingPath side d) {A : Type*} [CommMonoid A] (a : ι) (t : A) :
    ∏ j, (if c.label j = a then t else 1) = t ^ c.labelCount a := by
  rw [labelCount, ← Finset.prod_const, Finset.prod_filter]

/-- The value of a band graph for weights of the arcs alone. -/
theorem bandValue_sumElim (c : CrossingPath side d) (hc : c.IsClosed) {A : Type*} [Field A]
    {w : ι → A} (hw : ∀ i, w i ≠ 0) :
    c.bandValue (Sum.elim w fun _ => 1) =
      ∑ Q ∈ c.goodMatchings, c.goodWeight hc w Q / ∏ j, w (c.label j) := by
  have hcut : Sum.elim w (fun _ => 1) (c.cutLabel hc.1) ≠ 0 := by
    rcases c.cutLabel hc.1 with i | i
    exacts [hw i, one_ne_zero]
  rw [bandValue, dif_pos hc.1, Finset.sum_div]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  rw [c.goodWeight_eq_div hc w hQ hcut, div_div]
  rfl

/-- If the value of a band graph grows when the weight of an arc tends to zero, then some good
matching contains this arc less often than the path crosses it. -/
theorem exists_edgeCount_lt (c : CrossingPath side d) (hc : c.IsClosed) (a : ι)
    (h : ∀ t : ℝ, 0 ≤ t → Real.exp t ≤
      c.bandValue (Sum.elim (fun i => if i = a then Real.exp (-t) else 1) fun _ => 1) ^ 2) :
    ∃ Q ∈ c.goodMatchings, c.edgeCount hc a Q < c.labelCount a := by
  by_contra! hcon
  have hle : ∀ t : ℝ, 0 ≤ t → Real.exp t ≤ (c.goodMatchings.card : ℝ) ^ 2 := fun t ht => by
    have hpos : 0 < Real.exp (-t) := Real.exp_pos _
    refine (h t ht).trans (pow_le_pow_left₀ ?_ ?_ 2) <;>
      rw [c.bandValue_sumElim hc fun i => by split_ifs <;> simp] <;>
      simp only [goodWeight_ite, prod_label_ite]
    · positivity
    · refine (Finset.sum_le_card_nsmul _ _ 1 fun Q hQ => ?_).trans_eq (by simp)
      rw [div_le_one (by positivity)]
      exact pow_le_pow_of_le_one hpos.le (Real.exp_le_one_iff.2 (by linarith)) (hcon Q hQ)
  have h1 := hle _ (sq_nonneg (c.goodMatchings.card : ℝ))
  have h2 := Real.add_one_le_exp ((c.goodMatchings.card : ℝ) ^ 2)
  linarith

end MarkedSurface.CrossingPath
