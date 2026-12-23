import Canon.Lemmas.LMO.CombGraft
import Canon.Lemmas.LMO.Trees
import Mathlib.Data.Complex.Basic

/-!
# Trees given by their edges and forests given by their recursion

The tree `LMO.tree.comb τ` is determined by the edges of its spine and its hanging edges, and the
elements `LMO.forest` are determined by their recursion over the group of the least point.

## Main results

* `Jacobi.Diagram.eq_of_pair_ends`: two graphs with the same edges are equal.
* `LMO.comb_eq_of_pair`: a graph with the spine and the hanging edges of `T_τ` is the comb of `τ`.
* `LMO.tree_complex`: the element `T_m` with complex coefficients, with its coefficients written
  as complex numbers.
* `LMO.forest_eq_of_rec`: a family of elements which satisfies the recursion of `T_m^n`, built
  on `c ^ j` times the element `T_j` on every group of `j` legs, is `c ^ m` times `T_m^n`.
* `LMO.forest_one_of_rec`: with one group, the recursion over all groups gives `T_m^1`.
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {V L : Type*}

/-- Two graphs with the same edges are equal: it is enough that every half-edge is an end
`f (e, b)` of an edge `e`, and that both graphs pair the first end of every edge with its second
end. -/
theorem eq_of_pair_ends {ι : Type*} {D E : Diagram V L} (f : ι × Bool → HalfEdge V L)
    (hf : Function.Surjective f) (hD : ∀ e, D.pair (f (e, false)) = f (e, true))
    (hE : ∀ e, E.pair (f (e, false)) = f (e, true)) : D = E := by
  ext x
  obtain ⟨⟨e, b⟩, rfl⟩ := hf x
  cases b
  · rw [hD, hE]
  · calc D.pair (f (e, true)) = f (e, false) := by rw [← hD e, D.pair_pair]
      _ = E.pair (f (e, true)) := by rw [← hE e, E.pair_pair]

end Diagram

end Jacobi

namespace LMO

open Jacobi

open tree forest

/-- A graph with the edges of the tree `T_τ` is the comb of `τ`: it is enough that the `i`-th
edge of its spine joins the leg `0`, or the third half-edge of the vertex `i - 1`, to the first
half-edge of the vertex `i`, or to the last leg, and that the leg `τ j + 1` hangs from the second
half-edge of the vertex `j`. -/
theorem comb_eq_of_pair {k : ℕ} (τ : Equiv.Perm (Fin k)) {D : Diagram (Fin k) (Fin (k + 2))}
    (hs : ∀ i : Fin (k + 1),
      D.pair (if h : (i : ℕ) = 0 then Sum.inr 0 else Sum.inl (⟨i - 1, by omega⟩, 2)) =
        if h : (i : ℕ) < k then Sum.inl (⟨i, h⟩, 0) else Sum.inr (Fin.last (k + 1)))
    (hh : ∀ j : Fin k, D.pair (Sum.inl (j, 1)) = Sum.inr (τ j).castSucc.succ) :
    D = comb τ := by
  refine Diagram.ext_of_inl ?_ ?_
  · rintro ⟨j, i⟩
    rw [comb_pair]
    fin_cases i
    · have h := hs j.castSucc
      simp only [Fin.val_castSucc, dif_pos j.isLt] at h
      change D.pair (Sum.inl (j, 0)) = combFun τ (Sum.inl (j, 0))
      rw [combFun_inl_zero, ← h, D.pair_pair]
    · exact hh j
    · have h := hs j.succ
      simp only [Fin.val_succ, Nat.succ_ne_zero, dif_neg, not_false_eq_true,
        Nat.add_sub_cancel] at h
      change D.pair (Sum.inl (j, 2)) = combFun τ (Sum.inl (j, 2))
      rw [combFun_inl_two]
      exact h
  · intro l
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      right
      have h := hs 0
      simp only [Fin.val_zero, dif_pos, lt_self_iff_false, dif_neg, not_false_eq_true] at h
      rw [comb_pair, combFun_inr]
      by_cases hl : (l : ℕ) = 0
      · obtain rfl : l = 0 := Fin.ext hl
        rw [dif_pos (Fin.val_zero _), dif_neg (lt_irrefl 0)]
        exact h
      · have hl1 : (l : ℕ) = 0 + 1 := by omega
        obtain rfl : l = Fin.last (0 + 1) := Fin.ext hl1
        rw [dif_neg hl, dif_pos hl1, dif_neg (lt_irrefl 0), ← h, D.pair_pair]
    · exact Or.inl (comb_pair_inr_of_pos hk τ l)

/-- The element `T_m` with complex coefficients: the coefficient of the tree of `τ` with `r`
descents is the complex number `(-1)^r / ((k + 1) * binom(k, r))`. -/
theorem tree_complex (k : ℕ) :
    tree ℂ k = ∑ τ : Equiv.Perm (Fin k),
      ((-1 : ℂ) ^ descents τ / (((k : ℂ) + 1) * (k.choose (descents τ) : ℂ))) •
        (comb τ).cls ℂ := by
  unfold tree
  refine Finset.sum_congr rfl fun τ _ => ?_
  congr 1
  simp

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The group of the least point: a set of points contains a point below all points as soon as
every point is above one of its points, and conversely. -/
theorem exists_mem_forall_le_iff {α : Type} [Fintype α] [LinearOrder α] (B : Finset α) :
    (2 ≤ B.card ∧ ∃ y ∈ B, ∀ x, y ≤ x) ↔ (2 ≤ B.card ∧ ∀ x : α, ∃ y ∈ B, y ≤ x) := by
  refine and_congr_right fun hB => ⟨fun ⟨y, hy, h⟩ x => ⟨y, hy, h x⟩, fun h => ?_⟩
  have hne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b, -⟩ := hne
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ (fun x : α => x) ⟨b, Finset.mem_univ b⟩
  obtain ⟨y, hy, hym⟩ := h m
  exact ⟨y, hy, fun x => hym.trans (hm x (Finset.mem_univ x))⟩

/-- The recursion characterises the elements `T_m^n`: a family `F` of elements which satisfies
the recursion over the group of the least point, built on elements `T` which are `c ^ j` times
the element `T_j` on every group of `j` legs, is `c ^ m` times `T_m^n` on every set of `m`
legs. -/
theorem forest_eq_of_rec (c : R)
    (T : (β : Type) → [Fintype β] → [LinearOrder β] → [DecidableEq β] → Space R β)
    (F : (n : ℕ) → (α : Type) → [Fintype α] → [LinearOrder α] → [DecidableEq α] → Space R α)
    (hT : ∀ (β : Type) [Fintype β] [LinearOrder β] [DecidableEq β],
      T β = c ^ Fintype.card β • treeOn R β)
    (h0 : ∀ (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α],
      F 0 α = if h : Fintype.card α = 0 then
        haveI : IsEmpty α := Fintype.card_eq_zero_iff.mp h
        (Diagram.nil (Fin 0) α).cls R
      else 0)
    (hs : ∀ (n : ℕ) (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α],
      F (n + 1) α = ∑ B : Finset α with 2 ≤ B.card ∧ ∃ y ∈ B, ∀ x, y ≤ x,
        Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
          (Space.union R (T {a // a ∈ B}) (F n {a // a ∉ B})))
    (n : ℕ) (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α] :
    F n α = c ^ Fintype.card α • forest R n α := by
  induction n generalizing α with
  | zero =>
    rw [h0, forest]
    split_ifs with h
    · have hc : c ^ Fintype.card α = 1 := by rw [h, pow_zero]
      rw [hc, one_smul]
    · rw [smul_zero]
  | succ n ih =>
    rw [hs, forest, Finset.smul_sum]
    rw [Finset.filter_congr (fun B _ => exists_mem_forall_le_iff B)]
    refine Finset.sum_congr rfl fun B _ => ?_
    have hc : Fintype.card {a // a ∈ B} + Fintype.card {a // a ∉ B} = Fintype.card α := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
      have := Finset.card_le_univ B
      omega
    rw [hT, ih]
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
    rw [← pow_add, Nat.add_comm, hc]

/-- With one group the recursion over all groups of at least two legs, with or without the
least point, gives `T_m^1`: the single group consists of all the legs. -/
theorem forest_one_of_rec
    (T : (β : Type) → [Fintype β] → [LinearOrder β] → [DecidableEq β] → Space R β)
    (F : (n : ℕ) → (α : Type) → [Fintype α] → [LinearOrder α] → [DecidableEq α] → Space R α)
    (hT : ∀ (β : Type) [Fintype β] [LinearOrder β] [DecidableEq β], T β = treeOn R β)
    (h0 : ∀ (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α],
      F 0 α = if h : Fintype.card α = 0 then
        haveI : IsEmpty α := Fintype.card_eq_zero_iff.mp h
        (Diagram.nil (Fin 0) α).cls R
      else 0)
    (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α]
    (h1 : F 1 α = ∑ B : Finset α with 2 ≤ B.card,
      Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
        (Space.union R (T {a // a ∈ B}) (F 0 {a // a ∉ B}))) :
    F 1 α = forest R 1 α := by
  have hF0 : ∀ (β : Type) [Fintype β] [LinearOrder β] [DecidableEq β], F 0 β = forest R 0 β := by
    intro β _ _ _
    rw [h0, forest]
  rw [h1, forest_one]
  by_cases h2 : 2 ≤ Fintype.card α
  · rw [Finset.sum_eq_single_of_mem Finset.univ, hT, hF0, forest_one_term]
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rwa [Finset.card_univ]⟩
    · intro B _ hB
      have hne : Fintype.card {a // a ∉ B} ≠ 0 := by
        obtain ⟨a, ha⟩ : ∃ a, a ∉ B := by
          by_contra hcon
          exact hB (Finset.eq_univ_iff_forall.mpr fun a => by_contra fun ha => hcon ⟨a, ha⟩)
        have : Nonempty {a // a ∉ B} := ⟨⟨a, ha⟩⟩
        exact Fintype.card_ne_zero
      rw [h0, dif_neg hne, map_zero, map_zero]
  · unfold treeOn
    rw [dif_neg h2]
    refine Finset.sum_eq_zero fun B hB => ?_
    have := (Finset.mem_filter.mp hB).2
    have := Finset.card_le_univ B
    omega

end LMO

end
