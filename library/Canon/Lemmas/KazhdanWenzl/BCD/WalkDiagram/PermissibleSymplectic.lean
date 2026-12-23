/-
The walk rule of the diagrams of the symplectic group.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Eigenvalues
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.Generic

/-!
# The diagrams with at most `N` rows

For the symplectic parameters at `q = ±1` or `q` not of finite order the diagrams with at most
`N` rows are regular: the step back along the content `c` is the content `-(2 N + 1) - c`, below
those of all boxes that can be added.

* `TubaWenzl.isRegular_permissibleSymplectic`: the regularity.
-/

namespace TubaWenzl

open Finset

/-- A box that can be added lies in a row not below the first empty one. -/
theorem neg_le_addContent {μ : YoungDiagram} {i A : ℕ} (hi : i ∈ addRows μ)
    (hA : μ.colLen 0 ≤ A) : -(A : ℤ) ≤ addContent μ i := by
  have := mem_range.1 (mem_filter.1 hi).1
  simp only [addContent]
  omega

/-- A box that can be removed lies in one of the rows. -/
theorem one_sub_le_remContent {μ : YoungDiagram} {i A : ℕ} (hi : i ∈ remRows μ)
    (hA : μ.colLen 0 ≤ A) : 1 - (A : ℤ) ≤ remContent μ i := by
  have := mem_range.1 (mem_filter.1 hi).1
  have := mem_remRows.1 hi
  simp only [remContent]
  omega

variable {k : Type*} [Field k] [CharZero k]

/-- The diagrams of the symplectic group are regular for its parameters. -/
theorem isRegular_permissibleSymplectic {N : ℕ} {q : kˣ} (h : 1 - qInt q (2 * N + 1) ≠ 0)
    (hq : q = 1 ∨ q = -1 ∨ ¬IsOfFinOrder (q : k)) :
    (Param.symp N q h).IsRegular (permissibleSymplectic N) := by
  have hr : ((Param.symp N q h).r : k) = -(q : k) ^ (2 * N + 1) := by simp [Param.symp]
  have hconj : ∀ c : ℤ, (Param.symp N q h).conj ((Param.symp N q h).content c) =
      (Param.symp N q h).content (-((2 * N + 1 : ℕ) : ℤ) - c) :=
    (Param.symp N q h).conj_content_of_family (ε := -1) (by ring) (hr.trans (neg_one_mul _).symm)
      (show 1 - qInt q (2 * N + 1) - 1 = -1 * qInt q (2 * N + 1) by ring)
  have heq := (Param.symp N q h).content_injective (show q = 1 ∨ q = -1 ∨ _ from hq)
  generalize hP : Param.symp N q h = P at hr hconj heq ⊢
  have hPq : P.q = q := by rw [← hP]; rfl
  have hnode : ∀ μ s, P.node μ s = P.content
      (Sum.elim (fun i => addContent μ i) (fun i => -((2 * N + 1 : ℕ) : ℤ) - remContent μ i) s) :=
    fun μ s => by
      rcases s with i | i
      · rfl
      · exact hconj _
  have hinj : ∀ μ ∈ permissibleSymplectic N, Set.InjOn (P.node μ) (steps μ) := by
    intro μ hμ s hs t ht e
    rw [hnode, hnode] at e
    have e' := heq e
    rcases s with i | i <;> rcases t with j | j <;>
      simp only [mem_coe, steps, inl_mem_disjSum, inr_mem_disjSum] at hs ht <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at e'
    · exact congrArg _ (addContent_injective μ e')
    · have := neg_le_addContent hs hμ
      have := one_sub_le_remContent ht hμ
      omega
    · have := neg_le_addContent ht hμ
      have := one_sub_le_remContent hs hμ
      omega
    · exact congrArg _ (remContent_injective μ (by omega))
  refine Param.IsRegular.of_injOn ?_ ?_ ?_ ?_ ?_ ?_
  · show YoungDiagram.colLen ⊥ 0 ≤ N
    rw [YoungDiagram.colLen_bot]
    exact Nat.zero_le _
  · exact fun μ hμ ν hν => (colLen_mono hν 0).trans hμ
  · exact hinj
  · intro μ hμ i hi hout
    have hout' : ¬(addRow μ i).colLen 0 ≤ N := hout
    rw [colLen_addRow hi] at hout'
    have hN : μ.colLen 0 ≤ N := hμ
    have hc : addContent μ i = -(N : ℤ) := by
      have := mem_range.1 (mem_filter.1 hi).1
      simp only [addContent]
      split_ifs at hout' <;> omega
    refine Param.stepGain_eq_zero_of_num
      (fun _ hj e => hinj μ hμ hj (Param.inl_mem_steps.2 hi) e)
      (P.num_eq_zero_of_below (a := P.content (addContent μ i)) (P.scale_content_ne_zero _)
        ?_ ?_)
    · rw [hconj, ← P.content_sub_one, hc]
      congr 1
      push_cast
      ring
    · rw [P.scale_content, hc, hr, hPq, neg_mul, ← zpow_natCast (q : k) (2 * N + 1),
        ← zpow_add₀ q.ne_zero]
      push_cast
      rw [show 2 * (N : ℤ) + 1 + 2 * -(N : ℤ) = 1 by ring, zpow_one]
  · intro μ hμ i hi hν
    have hc := one_sub_le_remContent (mem_remRows_addRow hi) hν
    rw [remContent_addRow hi] at hc
    rw [hconj, ← P.content_add_one, ← P.content_sub_one]
    refine Or.inr ⟨fun s hs e => ?_, fun e => by have := heq e; omega,
      fun e => by have := heq e; omega⟩
    rw [hnode] at e
    have e' := heq e
    rcases s with j | j <;> simp only [steps, inl_mem_disjSum, inr_mem_disjSum] at hs <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at e'
    · have := neg_le_addContent hs hμ
      omega
    · exact addContent_ne_remContent hi hs (by omega)
  · exact fun μ _ x _ y _ e _ h => heq h

end TubaWenzl
