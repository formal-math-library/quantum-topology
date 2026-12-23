/-
Classes of the complex of all rectangles with a bound on a sum of Maslov counts of placements.
-/
import Canon.Lemmas.Grid.Weight.Commutation
import Canon.Lemmas.Grid.Weight.Stabilization

/-!
# Classes bounded on a family of placements

A family of placements of one mark in every column and row has a class of level `b` if the sum of
all empty rectangles has a cycle that does not bound and lies on states whose Maslov counts of
the placements add up to at least `b`.  Such classes survive a commutation of two columns in
which all the placements are separated by two common rows, and a stabilisation with the new marks
in either row of the block, at the cost of one for every placement with its new mark in the second
column.

## Main definitions

* `Grid.HasSumClass`.

## Main results

* `Grid.HasSumClass.commute`, `Grid.HasSumClass.stabilise`.

This file contains lemmas and an auxiliary definition for them only.
-/

open Finset

namespace Grid

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- A cycle of all empty rectangles that does not bound and on whose states the counts of the
placements `σ k` add up to at least `b`. -/
def HasSumClass (σ : ι → Equiv.Perm (Fin n)) (b : ℤ) : Prop :=
  ∃ v : Equiv.Perm (Fin n) →₀ ZMod 2, rectSum n v = 0 ∧ v ∉ LinearMap.range (rectSum n) ∧
    ∀ y, v y ≠ 0 → b ≤ ∑ k, maslovSum (σ k) y

/-- The bound may be lowered. -/
theorem HasSumClass.mono {σ : ι → Equiv.Perm (Fin n)} {b b' : ℤ} (h : HasSumClass σ b)
    (hb : b' ≤ b) : HasSumClass σ b' := by
  obtain ⟨v, hv, hne, hbd⟩ := h
  exact ⟨v, hv, hne, fun y hy => hb.trans (hbd y hy)⟩

/-- **Commutation.** -/
theorem HasSumClass.commute {σ : ι → Equiv.Perm (Fin n)} {b : ℤ} (h : HasSumClass σ b)
    {i j : Fin n} (hij : (i : ℕ) + 1 = j) {ra rb : Fin n}
    (hj : ∀ k, InArc ra rb (σ k j)) (hi : ∀ k, InArc rb ra (σ k i)) (hab : ra ≠ rb) :
    HasSumClass (fun k => σ k * Equiv.swap i j) b := by
  obtain ⟨v, hv, hne, hbd⟩ := h
  refine ⟨rectSumOn (PentCond j ra) v, ?_, ?_, ?_⟩
  · rw [rectSum_pentagon hij, hv, map_zero]
  · rintro ⟨w, hw⟩
    refine hne ⟨rectSumOn (PentCond j rb) w + rectSumOn (HexCond j ra rb) v, ?_⟩
    have h1 := pentagon_pentagon hij hab v
    rw [hv, map_zero, add_zero, ← hw, ← rectSum_pentagon hij] at h1
    rw [map_add, h1, add_assoc, ZModModule.add_self, add_zero]
  · intro y hy
    have hmem : rectSumOn (PentCond j ra) v ∈ Finsupp.supported (ZMod 2) (ZMod 2)
        {z : Equiv.Perm (Fin n) | b ≤ ∑ k, maslovSum (σ k * Equiv.swap i j : Equiv.Perm _) z} := by
      rw [← Finsupp.sum_single v, map_finsuppSum]
      refine Submodule.sum_mem _ fun x hx => ?_
      beta_reduce
      rw [← mul_one (v x), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, rectSumOn_single]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r hr => ?_)
      split_ifs with hc
      · refine Finsupp.single_mem_supported _ _ ((hbd x (Finsupp.mem_support_iff.1 hx)).trans ?_)
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← (Finset.mem_filter.1 hr).2]
        exact maslovSum_le_of_pentCond hij (σ k) (hj k) (hi k) r hc
      · exact zero_mem _
    exact (Finsupp.mem_supported _ _).1 hmem (Finsupp.mem_support_iff.2 hy)

/-- **Stabilisation.** -/
theorem HasSumClass.stabilise {σ : ι → Equiv.Perm (Fin n)} {b : ℤ} (h : HasSumClass σ b)
    (hn : 2 ≤ n) (c j : Fin n) {p q rO rX : Fin (n + 1)}
    (hpat : (p = c.castSucc ∧ q = c.succ ∧ rO = j.castSucc ∧ rX = j.succ) ∨
      (p = c.succ ∧ q = c.castSucc ∧ rO = j.succ ∧ rX = j.castSucc))
    {p₀ : ι → Fin (n + 1)} (hp₀ : ∀ k, p₀ k = p ∨ p₀ k = q) {r₀ : Fin (n + 1)}
    (hr₀ : r₀ = rX ∨ r₀ = rO) :
    HasSumClass (fun k => insertPoint (p₀ k) r₀ (σ k))
      (b - (univ.filter fun k => p₀ k = q).card) := by
  obtain ⟨v, hv, hne, hbd⟩ := h
  obtain ⟨f, g, hf, hg, hgf, hcount⟩ := exists_stabilisationMaps hn c j hpat hr₀
  refine ⟨f v, by rw [hf, hv, map_zero], fun ⟨w, hw⟩ => hne ⟨g w, by rw [hg, hw, hgf]⟩, ?_⟩
  intro y hy
  have hmem : f v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {z : Equiv.Perm (Fin (n + 1)) |
      b - (univ.filter fun k => p₀ k = q).card ≤
        ∑ k, maslovSum (insertPoint (p₀ k) r₀ (σ k)) z} := by
    rw [← Finsupp.sum_single v, map_finsuppSum]
    refine Submodule.sum_mem _ fun x hx => ?_
    beta_reduce
    rw [← mul_one (v x), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
    refine Submodule.smul_mem _ _ ((Finsupp.mem_supported _ _).2 fun z hz => ?_)
    have h1 : ∀ k, maslovSum (σ k) x - (if p₀ k = q then 1 else 0) ≤
        maslovSum (insertPoint (p₀ k) r₀ (σ k)) z :=
      fun k => (Finsupp.mem_supported _ _).1 (hcount (σ k) (p₀ k) (hp₀ k) x) hz
    have h2 := Finset.sum_le_sum fun k (_ : k ∈ univ) => h1 k
    rw [Finset.sum_sub_distrib, Finset.sum_boole] at h2
    have h3 := hbd x (Finsupp.mem_support_iff.1 hx)
    show b - _ ≤ _
    linarith
  exact (Finsupp.mem_supported _ _).1 hmem (Finsupp.mem_support_iff.2 hy)

end Grid
