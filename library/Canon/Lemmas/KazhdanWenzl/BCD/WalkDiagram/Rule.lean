/-
The walk rule on a regular set of diagrams.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.BoxWalk
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.Nodes
import Canon.Lemmas.Young.Covers

/-!
# The walk rule on a set of diagrams

A set of diagrams is regular inside for the parameters when it is closed under taking smaller
diagrams, the eigenvalue of a step within it is shared by no other step save for an opposite one
at a twin point, and contents are told apart by their eigenvalues. On such a set the products of
the gains along paths are weights that do not depend on the path.

An effective family of steps at a diagram has separated eigenvalues and the same ratio of
numerator and denominator, and it contains the steps within the set with their gains; its gains
give the generating function at the diagram. The set is regular when all the steps from each of
its diagrams are such a family and those that leave it have gain zero; then the weights and
eigenvalues form a walk rule with the neighbours one box away. The pairs occur at the
self-associate diagrams of the even orthogonal groups, whose two associate neighbours have the
same eigenvalue.

## Main definitions

* `TubaWenzl.Param.IsRegularInside`, `TubaWenzl.Param.IsEffective`,
  `TubaWenzl.Param.IsRegular`: these conditions.
* `TubaWenzl.Param.dim`: the weight of a diagram.
* `TubaWenzl.Param.IsRegular.walkRule`: the walk rule.

## Main results

* `TubaWenzl.Param.IsRegularInside.dim_eq`: the weight by any last step.
* `TubaWenzl.Param.IsEffective.eventually_gen`: the generating function at a diagram.
* `TubaWenzl.Param.IsRegular.isBoxRule`: the walk rule is a box rule.
-/

namespace TubaWenzl

open Finset Filter

universe u

namespace Param

variable {k : Type u} [Field k] (P : Param k)

/-- The diagram at the end of a step. -/
def target (μ : YoungDiagram) : ℕ ⊕ ℕ → YoungDiagram := Sum.elim (addRow μ) (removeRow μ)

/-- The conditions on the steps within a set of diagrams that make their gains weights. -/
structure IsRegularInside (S : Set YoungDiagram) : Prop where
  /-- The empty diagram occurs. -/
  bot_mem : ⊥ ∈ S
  /-- Smaller diagrams occur. -/
  lower : ∀ μ ∈ S, ∀ ν ≤ μ, ν ∈ S
  /-- No other step has the eigenvalue of a step within the set, except for one step in the
  opposite direction at a twin point. -/
  node_eq : ∀ μ ∈ S, ∀ s ∈ steps μ, target μ s ∈ S → ∀ t ∈ steps μ, P.node μ t = P.node μ s →
    t = s ∨ P.IsTwin (P.node μ s) ∧ t.isLeft ≠ s.isLeft ∧
      ∀ l ∈ steps μ, P.node μ l = P.node μ s → l = s ∨ l = t
  /-- A step within the set at a twin point has a companion. -/
  twin : ∀ μ ∈ S, ∀ s ∈ steps μ, target μ s ∈ S → P.IsTwin (P.node μ s) →
    ¬IsSimple (steps μ) (P.node μ) s
  /-- The eigenvalue back along a step is fixed, away from those near the step, or one of the
  two is a twin point and the other diagram has no step there. -/
  self_or_apart : ∀ μ ∈ S, ∀ i ∈ addRows μ, addRow μ i ∈ S →
    P.conj (P.content (addContent μ i)) = P.content (addContent μ i) ∨
      ((∀ s ∈ steps μ, P.node μ s ≠ P.conj (P.content (addContent μ i))) ∧
        P.conj (P.content (addContent μ i)) ≠ P.right (P.content (addContent μ i)) ∧
        P.conj (P.content (addContent μ i)) ≠ P.below (P.content (addContent μ i))) ∨
      (P.IsTwin (P.content (addContent μ i)) ∧
        ∀ s ∈ steps (addRow μ i), P.node (addRow μ i) s ≠ P.content (addContent μ i)) ∨
      (P.IsTwin (P.conj (P.content (addContent μ i))) ∧
        ∀ s ∈ steps μ, P.node μ s ≠ P.conj (P.content (addContent μ i)))
  /-- The eigenvalues tell the contents of the boxes and their neighbours apart. -/
  content_eq : ∀ μ ∈ S, ∀ x ∈ μ, ∀ y ∈ μ, ∀ e : ℤ, e.natAbs ≤ 1 →
    P.content (cellContent x + e) = P.content (cellContent y) →
      cellContent x + e = cellContent y

/-- A family of steps at a diagram with separated eigenvalues and the same ratio of numerator and
denominator as all the steps, which contains those within the set with their gains. -/
structure IsEffective (S : Set YoungDiagram) (μ : YoungDiagram) (T : Finset (ℕ ⊕ ℕ)) : Prop where
  /-- They are steps from the diagram. -/
  subset : T ⊆ steps μ
  /-- Their eigenvalues are balanced. -/
  balanced : ∃ m, P.IsBalanced T (P.node μ) m
  /-- Their eigenvalues are separated. -/
  separated : P.IsSeparated T (P.node μ)
  /-- The ratio of numerator and denominator is that of all the steps. -/
  ratio : ∀ᶠ u in cofinite, P.ratio T (P.node μ) u = P.ratio (steps μ) (P.node μ) u
  /-- The steps within the set occur, with their gains. -/
  gain_eq : ∀ s ∈ steps μ, target μ s ∈ S → s ∈ T ∧ P.gain T (P.node μ) s = P.stepGain μ s

/-- The conditions on a set of diagrams that make it a walk rule for the parameters. -/
structure IsRegular (S : Set YoungDiagram) : Prop where
  /-- The empty diagram occurs. -/
  bot_mem : ⊥ ∈ S
  /-- Smaller diagrams occur. -/
  lower : ∀ μ ∈ S, ∀ ν ≤ μ, ν ∈ S
  /-- The eigenvalues of the steps from a diagram are different, except for two steps in
  opposite directions at a twin point. -/
  node_eq : ∀ μ ∈ S, ∀ s ∈ steps μ, ∀ t ∈ steps μ, P.node μ t = P.node μ s →
    t = s ∨ P.IsTwin (P.node μ s) ∧ t.isLeft ≠ s.isLeft
  /-- A step within the set at a twin point has a companion. -/
  twin : ∀ μ ∈ S, ∀ s ∈ steps μ, target μ s ∈ S → P.IsTwin (P.node μ s) →
    ¬IsSimple (steps μ) (P.node μ) s
  /-- The steps that leave the set have gain zero. -/
  gain_eq_zero : ∀ μ ∈ S, ∀ i ∈ addRows μ, addRow μ i ∉ S → P.stepGain μ (Sum.inl i) = 0
  /-- The eigenvalue back along a step is fixed, away from those near the step, or one of the
  two is a twin point and the other diagram has no step there. -/
  self_or_apart : ∀ μ ∈ S, ∀ i ∈ addRows μ, addRow μ i ∈ S →
    P.conj (P.content (addContent μ i)) = P.content (addContent μ i) ∨
      ((∀ s ∈ steps μ, P.node μ s ≠ P.conj (P.content (addContent μ i))) ∧
        P.conj (P.content (addContent μ i)) ≠ P.right (P.content (addContent μ i)) ∧
        P.conj (P.content (addContent μ i)) ≠ P.below (P.content (addContent μ i))) ∨
      (P.IsTwin (P.content (addContent μ i)) ∧
        ∀ s ∈ steps (addRow μ i), P.node (addRow μ i) s ≠ P.content (addContent μ i)) ∨
      (P.IsTwin (P.conj (P.content (addContent μ i))) ∧
        ∀ s ∈ steps μ, P.node μ s ≠ P.conj (P.content (addContent μ i)))
  /-- The eigenvalues tell the contents of the boxes and their neighbours apart. -/
  content_eq : ∀ μ ∈ S, ∀ x ∈ μ, ∀ y ∈ μ, ∀ e : ℤ, e.natAbs ≤ 1 →
    P.content (cellContent x + e) = P.content (cellContent y) →
      cellContent x + e = cellContent y

/-- The weight of a diagram: the product of the gains along the path that always ends in the
last row. -/
noncomputable def dim (μ : YoungDiagram) : k :=
  if _h : μ.card = 0 then 1
  else dim (removeRow μ (μ.colLen 0 - 1)) *
    P.stepGain (removeRow μ (μ.colLen 0 - 1)) (Sum.inl (μ.colLen 0 - 1))
termination_by μ.card
decreasing_by
  have := card_removeRow (last_mem_remRows fun e =>
    _h ((congrArg YoungDiagram.card e).trans YoungDiagram.card_bot))
  omega

/-- The eigenvalue of a step between neighbours. -/
def stepValue (μ ν : YoungDiagram) : k :=
  if μ.card < ν.card then P.content (contentSum ν - contentSum μ)
  else P.conj (P.content (contentSum μ - contentSum ν))

variable {P} {μ ν : YoungDiagram} {i j : ℕ}

/-- Different steps at a diagram lead to different diagrams. -/
theorem target_injOn (μ : YoungDiagram) : Set.InjOn (target μ) (steps μ) := by
  rintro (i | i) hi (j | j) hj e <;>
    simp only [mem_coe, steps, inl_mem_disjSum, inr_mem_disjSum] at hi hj <;>
    simp only [target, Sum.elim_inl, Sum.elim_inr] at e
  · exact congrArg _ (addRow_injOn μ (mem_coe.2 hi) (mem_coe.2 hj) e)
  · have := card_addRow hi
    have := card_removeRow hj
    rw [e] at *
    omega
  · have := card_removeRow hi
    have := card_addRow hj
    rw [← e] at *
    omega
  · exact congrArg _ (removeRow_injOn μ (mem_coe.2 hi) (mem_coe.2 hj) e)

/-- Neighbours of a diagram are obtained by adding or removing one box. -/
theorem adjacent_iff :
    TubaWenzl.Adjacent μ ν ↔
      (∃ i ∈ addRows μ, ν = addRow μ i) ∨ ∃ i ∈ remRows μ, ν = removeRow μ i := by
  constructor
  · rintro (⟨hle, hc⟩ | ⟨hle, hc⟩)
    · exact Or.inl (exists_eq_addRow hle hc)
    · obtain ⟨i, hi, rfl⟩ := exists_eq_addRow hle hc
      exact Or.inr ⟨i, mem_remRows_addRow hi, (removeRow_addRow hi).symm⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨le_addRow hi, card_addRow hi⟩
    · exact Or.inr ⟨removeRow_le hi, (card_removeRow hi).symm⟩

/-- The eigenvalue of adding a box is the value of its content. -/
theorem stepValue_addRow (hi : i ∈ addRows μ) :
    P.stepValue μ (addRow μ i) = P.content (addContent μ i) := by
  rw [stepValue, if_pos (by rw [card_addRow hi]; omega), contentSum_addRow hi,
    add_sub_cancel_left]

/-- The eigenvalue of removing a box is the conjugate of the value of its content. -/
theorem stepValue_removeRow (hi : i ∈ remRows μ) :
    P.stepValue μ (removeRow μ i) = P.conj (P.content (remContent μ i)) := by
  rw [stepValue, if_neg (by have := card_removeRow hi; omega), contentSum_removeRow hi,
    sub_sub_cancel]

/-- The eigenvalue of the step to a target is the node of the step. -/
theorem stepValue_target {s : ℕ ⊕ ℕ} (hs : s ∈ steps μ) :
    P.stepValue μ (target μ s) = P.node μ s := by
  rcases s with i | i
  · exact stepValue_addRow (inl_mem_disjSum.1 hs)
  · exact stepValue_removeRow (inr_mem_disjSum.1 hs)

/-- The first row of the empty diagram is addable. -/
theorem zero_mem_addRows_bot : 0 ∈ addRows ⊥ := by
  rw [addRows_bot]
  exact mem_singleton_self 0

/-- The only gain at the empty diagram is the loop value. -/
theorem stepGain_bot : P.stepGain ⊥ (Sum.inl 0) = P.d := by
  classical
  have hs : steps ⊥ = {Sum.inl 0} := by
    rw [steps, addRows_bot, remRows_bot, disjSum_empty, map_singleton]
    rfl
  have hn : P.node ⊥ (Sum.inl 0) = 0 := by
    have e : addContent ⊥ 0 = 0 := by simp [addContent, rowLen_eq_zero_iff, YoungDiagram.colLen]
    rw [node, Sum.elim_inl, e, P.content_zero]
  have hsi : IsSimple (steps ⊥) (P.node ⊥) (Sum.inl 0) := fun j hj _ => by
    rw [hs, mem_singleton] at hj
    exact hj
  have := mul_inv_cancel₀ P.r.ne_zero
  rw [stepGain, P.gain_of_simple hsi, hs, erase_singleton, prod_empty, mul_one, hn]
  simp only [loopDen, scale, mul_zero, add_zero, one_pow, div_one, zero_add, zero_pow two_ne_zero]
  linear_combination (P.d - 1) * this

namespace IsRegularInside

variable {S : Set YoungDiagram} (h : P.IsRegularInside S)
include h

/-- A set regular inside contains the diagrams with a box removed. -/
theorem removeRow_mem (hμ : μ ∈ S) (hi : i ∈ remRows μ) : removeRow μ i ∈ S :=
  h.lower μ hμ _ (removeRow_le hi)

/-- The eigenvalues tell apart the corners of the diagrams below a diagram of the set. -/
theorem remContent_eq (hμ : μ ∈ S) {α β : YoungDiagram} (hα : α ≤ μ) (hβ : β ≤ μ)
    (hi : i ∈ remRows α) (hj : j ∈ remRows β) {e : ℤ} (he : e.natAbs ≤ 1)
    (hc : P.content (remContent α i + e) = P.content (remContent β j)) :
    remContent α i + e = remContent β j := by
  obtain ⟨x, hx, ex⟩ := exists_cell_remContent hi
  obtain ⟨y, hy, ey⟩ := exists_cell_remContent hj
  rw [← ex, ← ey] at hc ⊢
  exact h.content_eq μ hμ x (hα hx) y (hβ hy) e he hc

/-- The corners of a diagram have eigenvalues of non-adjacent boxes. -/
theorem content_ne (hμ : μ ∈ S) (hi : i ∈ remRows μ) (hj : j ∈ remRows μ) (hij : i ≠ j)
    {e : ℤ} (he : e.natAbs ≤ 1) :
    P.content (remContent μ i + e) ≠ P.content (remContent μ j) := fun hc => by
  have := h.remContent_eq hμ le_rfl le_rfl hi hj he hc
  rcases hij.lt_or_gt with hlt | hlt
  · have := remContent_add_two_le hi hlt
    omega
  · have := remContent_add_two_le hj hlt
    omega

/-- At most one other step has the eigenvalue of a step within the set. -/
theorem at_most_two (hμ : μ ∈ S) {s : ℕ ⊕ ℕ} (hs : s ∈ steps μ) (ht : target μ s ∈ S) :
    ∀ j ∈ steps μ, P.node μ j = P.node μ s → j = s ∨
      ∀ l ∈ steps μ, P.node μ l = P.node μ s → l = s ∨ l = j :=
  fun j hj e => (h.node_eq μ hμ s hs ht j hj e).imp_right fun hh => hh.2.2

/-- The companion of a step within the set. -/
theorem exists_pair (hμ : μ ∈ S) {s : ℕ ⊕ ℕ} (hs : s ∈ steps μ) (ht : target μ s ∈ S)
    (hns : ¬IsSimple (steps μ) (P.node μ) s) :
    ∃ t ∈ steps μ, t ≠ s ∧ P.node μ t = P.node μ s ∧
      ∀ l ∈ steps μ, P.node μ l = P.node μ s → l = s ∨ l = t := by
  simp only [IsSimple, not_forall, exists_prop] at hns
  obtain ⟨t, htm, e, hne⟩ := hns
  exact ⟨t, htm, hne, e, (h.at_most_two hμ hs ht t htm e).resolve_left hne⟩

/-- A step within the set has a companion exactly at the twin points. -/
theorem isSimple_iff (hμ : μ ∈ S) {s : ℕ ⊕ ℕ} (hs : s ∈ steps μ) (ht : target μ s ∈ S) :
    IsSimple (steps μ) (P.node μ) s ↔ ¬P.IsTwin (P.node μ s) :=
  ⟨fun hsi hT => h.twin μ hμ s hs ht hT hsi, fun hT j hj e =>
    ((h.node_eq μ hμ s hs ht j hj e).resolve_right fun hh => hT hh.1)⟩

/-- The gain of the second of two steps. -/
theorem gain_second (hμ : μ ∈ S) (hi : i ∈ remRows μ) (hj : j ∈ remRows μ) (hij : i ≠ j) :
    P.stepGain (removeRow μ j) (Sum.inl j) =
      P.stepGain (removeRow (removeRow μ j) i) (Sum.inl j) *
        P.factor (P.content (remContent μ i)) (P.content (remContent μ j)) := by
  have hj' := mem_remRows_removeRow hi hj hij
  have hi' := mem_remRows_removeRow hj hi hij.symm
  have hρ : j ∈ addRows (removeRow (removeRow μ j) i) := by
    rw [← removeRow_comm hi hj hij]
    exact mem_addRows_removeRow hj'
  have eρ : addContent (removeRow (removeRow μ j) i) j = remContent μ j := by
    rw [← removeRow_comm hi hj hij, addContent_removeRow hj',
      remContent_removeRow_of_ne hi hij.symm]
  have hν : removeRow μ j ∈ S := h.removeRow_mem hμ hj
  have hρS := h.removeRow_mem hν hi'
  have eν : addRow (removeRow (removeRow μ j) i) i = removeRow μ j := addRow_removeRow hi'
  have ec : addContent (removeRow (removeRow μ j) i) i = remContent μ i := by
    rw [addContent_removeRow hi', remContent_removeRow_of_ne hj hij]
  have hjν := inl_mem_steps.2 (mem_addRows_removeRow hj)
  have en : P.node (removeRow μ j) (Sum.inl j) = P.content (remContent μ j) := by
    simp only [node, Sum.elim_inl, addContent_removeRow hj]
  have en' : P.node (removeRow (removeRow μ j) i) (Sum.inl j) = P.content (remContent μ j) := by
    simp only [node, Sum.elim_inl, eρ]
  have hne : P.content (remContent μ j) ≠ P.conj (P.content (remContent μ i)) := fun e => by
    obtain hh | ⟨hT, -⟩ := h.node_eq _ hν (Sum.inl j) hjν
      (by show addRow _ _ ∈ S; rw [addRow_removeRow hj]; exact hμ)
      (Sum.inr i) (inr_mem_steps.2 hi') (by
      simp only [node, Sum.elim_inl, Sum.elim_inr, addContent_removeRow hj,
        remContent_removeRow_of_ne hj hij, e])
    · exact Sum.inr_ne_inl hh
    · rcases hT.conj_eq with e' | e' <;> rw [en] at e'
      · rw [← P.content_add_one] at e'
        nth_rw 1 [e] at e'
        rw [P.conj_conj (P.scale_content_ne_zero _)] at e'
        exact h.content_ne hμ hj hi hij.symm (by decide) e'.symm
      · rw [← P.content_sub_one, sub_eq_add_neg] at e'
        nth_rw 1 [e] at e'
        rw [P.conj_conj (P.scale_content_ne_zero _)] at e'
        exact h.content_ne hμ hj hi hij.symm (by decide) e'.symm
  have ht : target (removeRow μ j) (Sum.inl j) ∈ S := by
    show addRow _ _ ∈ S
    rw [addRow_removeRow hj]
    exact hμ
  have ht' : target (removeRow (removeRow μ j) i) (Sum.inl j) ∈ S := by
    show addRow _ _ ∈ S
    rw [← removeRow_comm hi hj hij, addRow_removeRow hj']
    exact h.removeRow_mem hμ hi
  have hiff : IsSimple (steps (removeRow μ j)) (P.node (removeRow μ j)) (Sum.inl j) ↔
      IsSimple (steps (removeRow (removeRow μ j) i)) (P.node (removeRow (removeRow μ j) i))
        (Sum.inl j) := by
    rw [h.isSimple_iff hν hjν ht, h.isSimple_iff hρS (inl_mem_steps.2 hρ) ht', en, en']
  have := stepGain_addRow (P := P) (mem_addRows_removeRow hi') (s := Sum.inl j) (s' := Sum.inl j)
    (inl_mem_steps.2 hρ) (by rw [eν]; exact hjν) (by rw [eν, en, en'])
    (h.at_most_two hρS (inl_mem_steps.2 hρ) ht') (by rw [eν]; exact h.at_most_two hν hjν ht)
    (by rw [eν]; exact hiff) (by rw [en', ec]; exact hne)
    (by rw [en', ec, ← P.content_add_one]; exact (h.content_ne hμ hi hj hij (by decide)).symm)
    (by rw [en', ec, ← P.content_sub_one, sub_eq_add_neg]
        exact (h.content_ne hμ hi hj hij (by decide)).symm)
  rwa [eν, en', ec] at this

/-- **The weight by any last step.** -/
theorem dim_eq (hμ : μ ∈ S) (hi : i ∈ remRows μ) :
    P.dim μ = P.dim (removeRow μ i) * P.stepGain (removeRow μ i) (Sum.inl i) := by
  induction hn : μ.card using Nat.strong_induction_on generalizing μ i with
  | _ n ih =>
    subst hn
    have hne : μ ≠ ⊥ := fun e => by
      rw [e, remRows_bot] at hi
      simp at hi
    set j := μ.colLen 0 - 1 with hjdef
    have hj : j ∈ remRows μ := last_mem_remRows hne
    have hlast : P.dim μ = P.dim (removeRow μ j) *
        P.stepGain (removeRow μ j) (Sum.inl j) := by
      rw [dim, dif_neg fun e => hne (YoungDiagram.eq_bot_of_card_eq_zero e)]
    rcases eq_or_ne i j with rfl | hij
    · exact hlast
    · have := card_removeRow hi
      have := card_removeRow hj
      rw [hlast, ih _ (by omega) (h.removeRow_mem hμ hj) (mem_remRows_removeRow hj hi hij.symm)
          rfl,
        ih _ (by omega) (h.removeRow_mem hμ hi) (mem_remRows_removeRow hi hj hij) rfl,
        h.gain_second hμ hi hj hij, h.gain_second hμ hj hi hij.symm,
        removeRow_comm hi hj hij,
        P.factor_comm (P.scale_content_ne_zero (remContent μ i))
          (P.scale_content_ne_zero (remContent μ j))]
      ring

/-- Adding a box multiplies the weight by the gain of the step. -/
theorem dim_addRow (hν : addRow μ i ∈ S) (hi : i ∈ addRows μ) :
    P.dim (addRow μ i) = P.dim μ * P.stepGain μ (Sum.inl i) := by
  rw [h.dim_eq hν (mem_remRows_addRow hi), removeRow_addRow hi]

/-- The gains along a new box and back are inverse to each other. -/
theorem gain_mul_gain_step (h2 : (2 : k) ≠ 0) (hν : addRow μ i ∈ S) (hi : i ∈ addRows μ) :
    P.stepGain μ (Sum.inl i) * P.stepGain (addRow μ i) (Sum.inr i) = 1 := by
  have hμ := h.lower _ hν μ (le_addRow hi)
  have hs : Sum.inl i ∈ steps μ := inl_mem_steps.2 hi
  have hs' : Sum.inr i ∈ steps (addRow μ i) := inr_mem_steps.2 (mem_remRows_addRow hi)
  have hw : P.node (addRow μ i) (Sum.inr i) = P.conj (P.node μ (Sum.inl i)) := by
    simp only [node, Sum.elim_inr, Sum.elim_inl, remContent_addRow hi]
  have hback : target (addRow μ i) (Sum.inr i) ∈ S := h.removeRow_mem hν (mem_remRows_addRow hi)
  have hμs := h.isSimple_iff hμ hs hν
  have hνs := h.isSimple_iff hν hs' hback
  set a := P.node μ (Sum.inl i) with ha
  have hsa : P.scale a ≠ 0 := scale_node_ne_zero _
  rw [hw] at hνs
  have hcases : (¬P.IsTwin a ∧ ¬P.IsTwin (P.conj a) ∧ (P.conj a = a ∨
      (∀ s ∈ steps μ, P.node μ s ≠ P.conj a) ∧
        P.conj a ≠ P.right a ∧ P.conj a ≠ P.below a)) ∨
      (P.IsTwin a ∧ ∀ s ∈ steps (addRow μ i), P.node (addRow μ i) s ≠ a) ∨
      (P.IsTwin (P.conj a) ∧ ∀ s ∈ steps μ, P.node μ s ≠ P.conj a) := by
    rcases h.self_or_apart μ hμ i hi hν with e | ⟨hm, hr, hb⟩ | hc | hc
    · exact Or.inl ⟨fun hT => hT.conj_ne e, fun hT => hT.conj_ne (by
        show P.conj (P.conj a) = P.conj a
        rw [show P.conj a = a from e, show P.conj a = a from e]), Or.inl e⟩
    · refine Or.inl ⟨fun hT => hT.conj_eq.elim hr hb, fun hT => ?_, Or.inr ⟨hm, hr, hb⟩⟩
      have e := hT.conj_eq
      rw [P.conj_conj hsa] at e
      rcases e with e | e
      · exact hb ((P.below_right _).symm.trans (congrArg P.below e.symm))
      · exact hr ((P.right_below _).symm.trans (congrArg P.right e.symm))
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr hc)
  rcases hcases with ⟨hT, hT', hne⟩ | ⟨hT, hmem⟩ | ⟨hT, hmem⟩
  · exact P.gain_mul_gain (isBalanced_node μ) (isBalanced_node _) hs hs' (hμs.2 hT) (hνs.2 hT')
      hw hne (stepRel_addRow hi)
  · obtain ⟨i', hi', hii, hvi, hl⟩ :=
      h.exists_pair hμ hs hν fun e => hμs.1 e hT
    exact P.gain_mul_gain_twin (isBalanced_node (addRow μ i)) h2 hs hi' hs' hii hvi hl hT
      (hνs.2 (hT.not_conj h2)) hw hmem (Or.inl (stepRel_addRow hi))
  · obtain ⟨i', hi', hii, hvi, hl⟩ :=
      h.exists_pair hν hs' hback fun e => hνs.1 e hT
    rw [mul_comm]
    exact P.gain_mul_gain_twin (isBalanced_node μ) h2 hs' hi' hs hii hvi hl (hw ▸ hT)
      (hμs.2 fun hT' => hT'.not_conj h2 hT) (by rw [hw, P.conj_conj hsa])
      (fun l hl => by rw [hw]; exact hmem l hl) (Or.inr (stepRel_addRow hi))

/-- Removing a box multiplies the weight by the gain of the step back. -/
theorem dim_removeRow (h2 : (2 : k) ≠ 0) (hμ : μ ∈ S) (hi : i ∈ remRows μ) :
    P.dim (removeRow μ i) = P.dim μ * P.stepGain μ (Sum.inr i) := by
  have e := h.gain_mul_gain_step h2 (by rwa [addRow_removeRow hi]) (mem_addRows_removeRow hi)
  rw [addRow_removeRow hi] at e
  rw [h.dim_eq hμ hi, mul_assoc, e, mul_one]

/-- The weights of the diagrams of the set are nonzero. -/
theorem dim_ne_zero (h2 : (2 : k) ≠ 0) (hμ : μ ∈ S) : P.dim μ ≠ 0 := by
  induction hn : μ.card using Nat.strong_induction_on generalizing μ with
  | _ n ih =>
    subst hn
    by_cases hb : μ = ⊥
    · rw [dim, dif_pos (by rw [hb, YoungDiagram.card_bot])]
      exact one_ne_zero
    · have hj := last_mem_remRows hb
      have := card_removeRow hj
      intro e
      refine ih _ (by omega) (h.removeRow_mem hμ hj) rfl ?_
      rw [h.dim_removeRow h2 hμ hj, e, zero_mul]

/-- The gain of the step back from one box to the empty diagram is `d⁻¹`. -/
theorem stepGain_addRow_bot (h2 : (2 : k) ≠ 0) (h1 : addRow ⊥ 0 ∈ S) :
    P.stepGain (addRow ⊥ 0) (Sum.inr 0) = P.d⁻¹ := by
  have e := h.gain_mul_gain_step h2 h1 zero_mem_addRows_bot
  rw [stepGain_bot] at e
  exact eq_inv_of_mul_eq_one_right e

/-- A set with one box has loop value not zero. -/
theorem d_ne_zero (h2 : (2 : k) ≠ 0) (h1 : addRow ⊥ 0 ∈ S) : P.d ≠ 0 := by
  have e := h.gain_mul_gain_step h2 h1 zero_mem_addRows_bot
  rw [stepGain_bot] at e
  exact left_ne_zero_of_mul_eq_one e

/-- Two steps that add a box within the set and have the same eigenvalue are equal. -/
theorem addRow_eq_of_content (hμ : μ ∈ S) (hi : i ∈ addRows μ) (hj : j ∈ addRows μ)
    (hν : addRow μ j ∈ S) (e : P.content (addContent μ i) = P.content (addContent μ j)) : i = j :=
  Sum.inl_injective ((h.node_eq μ hμ (Sum.inl j) (inl_mem_steps.2 hj) hν (Sum.inl i)
    (inl_mem_steps.2 hi) e).resolve_right fun hh => hh.2.1 rfl)

/-- Two successive boxes have different eigenvalues. -/
theorem content_addRow_ne (hi : i ∈ addRows μ) (hj : j ∈ addRows (addRow μ i))
    (hν : addRow (addRow μ i) j ∈ S) :
    P.content (addContent μ i) ≠ P.content (addContent (addRow μ i) j) := fun e => by
  refine addContent_addRow_ne hi j ?_
  have := h.remContent_eq hν (le_addRow hj) le_rfl (mem_remRows_addRow hi)
    (mem_remRows_addRow hj) (e := 0) (by decide) (by
      rw [add_zero, remContent_addRow hi, remContent_addRow hj]; exact e)
  rw [add_zero, remContent_addRow hi, remContent_addRow hj] at this
  exact this.symm

/-- Successive boxes that are not adjacent can be added in the other order. -/
theorem exists_swap (hi : i ∈ addRows μ) (hj : j ∈ addRows (addRow μ i))
    (hν : addRow (addRow μ i) j ∈ S)
    (hw : ¬P.Adjacent (P.content (addContent μ i)) (P.content (addContent (addRow μ i) j))) :
    ∃ ν ∈ S, TubaWenzl.Adjacent μ ν ∧ TubaWenzl.Adjacent ν (addRow (addRow μ i) j) ∧
      ν.card = μ.card + 1 ∧ P.stepValue μ ν = P.content (addContent (addRow μ i) j) ∧
      P.stepValue ν (addRow (addRow μ i) j) = P.content (addContent μ i) := by
  obtain ⟨hij, hjμ, hiμ⟩ := mem_addRows_of_addRow hi hj
    (fun e => hw (Or.inl (by rw [e, P.content_add_one])))
    (fun e => hw (Or.inr (by rw [e, P.content_sub_one])))
  have hcomm := addRow_comm hi hj hjμ hiμ hij
  refine ⟨addRow μ j, h.lower _ hν _ (by rw [← hcomm]; exact le_addRow hiμ),
    adjacent_iff.2 (Or.inl ⟨j, hjμ, rfl⟩), adjacent_iff.2 (Or.inl ⟨i, hiμ, hcomm.symm⟩),
    card_addRow hjμ, ?_, ?_⟩
  · rw [stepValue_addRow hjμ, addContent_addRow_of_ne hi hij]
  · rw [← hcomm, stepValue_addRow hiμ, addContent_addRow_of_ne hjμ hij.symm]

/-- Two corners of a diagram in the set are the middles of two exchanged paths. -/
theorem exists_diamond (hμ : μ ∈ S) (hi : i ∈ remRows μ) (hj : j ∈ remRows μ) (hij : i ≠ j) :
    ∃ ρ ∈ S, TubaWenzl.Adjacent ρ (removeRow μ i) ∧ TubaWenzl.Adjacent ρ (removeRow μ j) ∧
      (removeRow μ i).card = ρ.card + 1 ∧
      P.stepValue ρ (removeRow μ j) = P.content (remContent μ i) ∧
      P.stepValue ρ (removeRow μ i) = P.content (remContent μ j) ∧
      ¬P.Adjacent (P.content (remContent μ j)) (P.content (remContent μ i)) := by
  have hj' := mem_remRows_removeRow hi hj hij
  have hi' := mem_remRows_removeRow hj hi hij.symm
  have hc := removeRow_comm hi hj hij
  refine ⟨removeRow (removeRow μ i) j, h.removeRow_mem (h.removeRow_mem hμ hi) hj',
    adjacent_iff.2 (Or.inl ⟨j, mem_addRows_removeRow hj', (addRow_removeRow hj').symm⟩),
    adjacent_iff.2 (Or.inl ⟨i, ?_, ?_⟩), (card_removeRow hj').symm, ?_, ?_, ?_⟩
  · rw [hc]
    exact mem_addRows_removeRow hi'
  · rw [hc, addRow_removeRow hi']
  · rw [hc]
    conv_lhs => rw [← addRow_removeRow hi']
    rw [addRow_removeRow hi']
    have := stepValue_addRow (P := P) (mem_addRows_removeRow hi')
    rw [addRow_removeRow hi', addContent_removeRow hi', remContent_removeRow_of_ne hj hij] at this
    exact this
  · have := stepValue_addRow (P := P) (mem_addRows_removeRow hj')
    rw [addRow_removeRow hj', addContent_removeRow hj',
      remContent_removeRow_of_ne hi hij.symm] at this
    exact this
  · rintro (e | e)
    · rw [← P.content_add_one] at e
      exact h.content_ne hμ hj hi hij.symm (by decide) e.symm
    · rw [← P.content_sub_one, sub_eq_add_neg] at e
      exact h.content_ne hμ hj hi hij.symm (by decide) e.symm

open scoped Classical in
/-- A sum over the neighbours within the set as one over steps, weighted by the gains. -/
theorem sum_target (h2 : (2 : k) ≠ 0) (hμ : μ ∈ S) {T : Finset (ℕ ⊕ ℕ)}
    (hT : P.IsEffective S μ T) (φ : k → k) :
    ∑ ν ∈ ((steps μ).image (target μ)).filter (· ∈ S), P.dim ν * φ (P.stepValue μ ν) =
      P.dim μ * ∑ s ∈ T with target μ s ∈ S, P.gain T (P.node μ) s * φ (P.node μ s) := by
  have hF : T.filter (fun s => target μ s ∈ S) = (steps μ).filter (fun s => target μ s ∈ S) := by
    ext s
    simp only [mem_filter]
    exact ⟨fun hs => ⟨hT.subset hs.1, hs.2⟩, fun hs => ⟨(hT.gain_eq s hs.1 hs.2).1, hs.2⟩⟩
  rw [filter_image, sum_image fun a ha b hb e => target_injOn μ (mem_filter.1 ha).1
    (mem_filter.1 hb).1 e, hF, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨hs, hS⟩ := mem_filter.1 hs
  rw [stepValue_target hs, (hT.gain_eq s hs hS).2, ← mul_assoc]
  rcases s with i | i
  · exact congrArg (· * _) (h.dim_addRow hS (inl_mem_steps.1 hs))
  · exact congrArg (· * _) (h.dim_removeRow h2 hμ (inr_mem_steps.1 hs))

open scoped Classical in
/-- The same when the steps that leave the set have gain zero. -/
theorem sum_target_all (h2 : (2 : k) ≠ 0) (hμ : μ ∈ S) {T : Finset (ℕ ⊕ ℕ)}
    (hT : P.IsEffective S μ T)
    (h0 : ∀ s ∈ T, target μ s ∉ S → P.gain T (P.node μ) s = 0) (φ : k → k) :
    ∑ ν ∈ ((steps μ).image (target μ)).filter (· ∈ S), P.dim ν * φ (P.stepValue μ ν) =
      P.dim μ * ∑ s ∈ T, P.gain T (P.node μ) s * φ (P.node μ s) := by
  rw [h.sum_target h2 hμ hT φ, ← sum_filter_add_sum_filter_not T fun s => target μ s ∈ S,
    sum_eq_zero (s := T.filter fun s => ¬target μ s ∈ S) fun s hs => by
      rw [h0 s (mem_filter.1 hs).1 (mem_filter.1 hs).2, zero_mul], add_zero]

end IsRegularInside

/-- The scale vanishes at finitely many points only. -/
theorem finite_scale_eq_zero : {u : k | P.scale u = 0}.Finite := by
  refine (Set.finite_singleton (-P.eta⁻¹)).subset fun u (hu : P.scale u = 0) => ?_
  rw [Set.mem_singleton_iff]
  rw [scale] at hu
  have hη : P.eta ≠ 0 := fun e => by simp [e] at hu
  field_simp
  linear_combination hu

/-- The denominator of the loop value vanishes at finitely many points only. -/
theorem finite_loopDen_eq_zero (h2 : (2 : k) ≠ 0) : {u : k | P.loopDen u = 0}.Finite := by
  open Polynomial in
  have hne : C P.eta * Polynomial.X ^ 2 + C (2 : k) * Polynomial.X +
      C ((P.r : k)⁻¹ * (P.d - 1)) ≠ 0 := fun e => h2 (by
    have := congrArg (fun p => p.coeff 1) e
    simpa [coeff_X_pow, coeff_C, coeff_one] using this)
  refine (Polynomial.finite_setOfPred_isRoot hne).subset fun u (hu : P.loopDen u = 0) => ?_
  simp only [loopDen] at hu
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  linear_combination hu

namespace IsEffective

variable {S : Set YoungDiagram} {T : Finset (ℕ ⊕ ℕ)}

/-- All the steps are an effective family when their eigenvalues are separated. -/
theorem of_isSeparated (S : Set YoungDiagram) (h : P.IsSeparated (steps μ) (P.node μ)) :
    P.IsEffective S μ (steps μ) where
  subset := subset_rfl
  balanced := ⟨_, isBalanced_node μ⟩
  separated := h
  ratio := Eventually.of_forall fun _ => rfl
  gain_eq _ hs _ := ⟨hs, rfl⟩

/-- The gains of an effective family add up to the loop value. -/
theorem sum_gain (hT : P.IsEffective S μ T) (h2 : (2 : k) ≠ 0) :
    ∑ s ∈ T, P.gain T (P.node μ) s = P.d :=
  hT.balanced.choose_spec.sum_gain h2 hT.separated

/-- The generating function at a diagram in the product form. -/
theorem eventually_gen (hT : P.IsEffective S μ T) (h2 : (2 : k) ≠ 0) :
    ∀ᶠ u : k in cofinite,
      (∑ s ∈ T, P.gain T (P.node μ) s * (u - P.node μ s)⁻¹) + P.shift u =
        ((P.r : k) / P.scale u + 1 / P.loopDen u) * P.ratio (steps μ) (P.node μ) u := by
  classical
  obtain ⟨m, hm⟩ := hT.balanced
  filter_upwards [hT.ratio, (finite_scale_eq_zero (P := P)).eventually_cofinite_notMem,
    (finite_loopDen_eq_zero (P := P) h2).eventually_cofinite_notMem,
    (T.image (P.node μ)).finite_toSet.eventually_cofinite_notMem] with u hr hU hS hu
  rw [← hr, ← hm.gen_eq h2 hT.separated (fun s hs e => hu (mem_coe.2 (mem_image.2 ⟨s, hs, e.symm⟩)))
    hU hS]
  simp only [div_eq_mul_inv]

end IsEffective

/-- The recursion along a step that adds a box and back, from the product forms at its ends. -/
theorem eventually_recursion (hi : i ∈ addRows μ) {F G : k → k}
    (hF : ∀ᶠ u : k in cofinite,
      F u = ((P.r : k) / P.scale u + 1 / P.loopDen u) * P.ratio (steps μ) (P.node μ) u)
    (hG : ∀ᶠ u : k in cofinite, G u = ((P.r : k) / P.scale u + 1 / P.loopDen u) *
      P.ratio (steps (addRow μ i)) (P.node (addRow μ i)) u) :
    ∀ᶠ u : k in cofinite, G u = F u * P.factor (P.content (addContent μ i)) u ∧
      F u = G u * P.factor (P.conj (P.content (addContent μ i))) u := by
  classical
  set a := P.content (addContent μ i) with ha
  filter_upwards [hF, hG,
    ((steps μ).image (P.node μ)).finite_toSet.eventually_cofinite_notMem,
    ((steps (addRow μ i)).image (P.node (addRow μ i))).finite_toSet.eventually_cofinite_notMem,
    eventually_cofinite_ne (P.conj a), eventually_cofinite_ne (P.right a),
    eventually_cofinite_ne (P.below a), eventually_cofinite_ne a,
    eventually_cofinite_ne (P.right (P.conj a)), eventually_cofinite_ne (P.below (P.conj a))]
    with u eF eG hu hu' h1 h2' h3 h4 h5 h6
  have hu₁ : ∀ s ∈ steps μ, u ≠ P.node μ s := fun s hs e =>
    hu (mem_coe.2 (mem_image.2 ⟨s, hs, e.symm⟩))
  have hu₂ : ∀ s ∈ steps (addRow μ i), u ≠ P.node (addRow μ i) s := fun s hs e =>
    hu' (mem_coe.2 (mem_image.2 ⟨s, hs, e.symm⟩))
  rw [eF, eG, ratio_addRow hi hu₁ hu₂ h1 h2' h3, ← ha]
  refine ⟨by ring, ?_⟩
  have hone : P.factor a u * P.factor (P.conj a) u = 1 := by
    rw [factor, factor, show P.conj (P.conj a) = a from P.conj_conj (P.scale_content_ne_zero _)]
    have := sub_ne_zero.2 h1
    have := sub_ne_zero.2 h2'
    have := sub_ne_zero.2 h3
    have := sub_ne_zero.2 h4
    have := sub_ne_zero.2 h5
    have := sub_ne_zero.2 h6
    field_simp
  linear_combination
    -(((P.r : k) / P.scale u + 1 / P.loopDen u) * P.ratio (steps μ) (P.node μ) u) * hone

namespace IsRegular

variable {S : Set YoungDiagram}

/-- The conditions when all the eigenvalues of the steps from a diagram are different. -/
theorem of_injOn (bot : ⊥ ∈ S) (lower : ∀ μ ∈ S, ∀ ν ≤ μ, ν ∈ S)
    (inj : ∀ μ ∈ S, Set.InjOn (P.node μ) (steps μ))
    (gain : ∀ μ ∈ S, ∀ i ∈ addRows μ, addRow μ i ∉ S → P.stepGain μ (Sum.inl i) = 0)
    (apart : ∀ μ ∈ S, ∀ i ∈ addRows μ, addRow μ i ∈ S →
      P.conj (P.content (addContent μ i)) = P.content (addContent μ i) ∨
        (∀ s ∈ steps μ, P.node μ s ≠ P.conj (P.content (addContent μ i))) ∧
          P.conj (P.content (addContent μ i)) ≠ P.right (P.content (addContent μ i)) ∧
          P.conj (P.content (addContent μ i)) ≠ P.below (P.content (addContent μ i)))
    (content : ∀ μ ∈ S, ∀ x ∈ μ, ∀ y ∈ μ, ∀ e : ℤ, e.natAbs ≤ 1 →
      P.content (cellContent x + e) = P.content (cellContent y) →
        cellContent x + e = cellContent y) : P.IsRegular S where
  bot_mem := bot
  lower := lower
  node_eq μ hμ _ hs _ ht e := Or.inl (inj μ hμ ht hs e)
  gain_eq_zero := gain
  self_or_apart μ hμ i hi hν := (apart μ hμ i hi hν).imp_right Or.inl
  content_eq := content
  twin μ hμ s hs ht hT := by
    rcases s with i | i
    · rcases apart μ hμ i (inl_mem_steps.1 hs) ht with e | ⟨-, hr, hb⟩
      · exact (hT.conj_ne e).elim
      · exact (hT.conj_eq.elim hr hb).elim
    · have hi := inr_mem_steps.1 hs
      have hμ' := lower μ hμ _ (removeRow_le hi)
      have hsa := P.scale_content_ne_zero (remContent μ i)
      have hc := apart _ hμ' i (mem_addRows_removeRow hi) (by rwa [addRow_removeRow hi])
      rw [addContent_removeRow hi] at hc
      rcases hc with e | ⟨-, hr, hb⟩
      · exact (hT.conj_ne ((P.conj_conj hsa).trans e.symm)).elim
      · have e := hT.conj_eq
        simp only [node, Sum.elim_inr, P.conj_conj hsa] at e
        rcases e with e | e
        · exact (hb ((P.below_right _).symm.trans (congrArg P.below e.symm))).elim
        · exact (hr ((P.right_below _).symm.trans (congrArg P.right e.symm))).elim

variable (h : P.IsRegular S)
include h

/-- The nodes of the steps at a diagram of the set are separated. -/
theorem isSeparated (hμ : μ ∈ S) : P.IsSeparated (steps μ) (P.node μ) := fun s hs t ht e => by
  refine (h.node_eq μ hμ s hs t ht e).imp_right fun ⟨htw, hd⟩ => ⟨htw, fun l hl el => ?_⟩
  refine (h.node_eq μ hμ s hs l hl el).imp_right fun ⟨_, hd'⟩ => ?_
  refine (h.node_eq μ hμ t ht l hl (el.trans e.symm)).resolve_right fun ⟨_, hd''⟩ => ?_
  revert hd hd' hd''
  cases s.isLeft <;> cases t.isLeft <;> cases l.isLeft <;> simp

/-- A regular set is regular inside. -/
theorem isRegularInside : P.IsRegularInside S where
  bot_mem := h.bot_mem
  lower := h.lower
  node_eq μ hμ s hs _ t ht e := (h.node_eq μ hμ s hs t ht e).elim Or.inl fun ⟨hT, hd⟩ =>
    Or.inr ⟨hT, hd, ((h.isSeparated hμ s hs t ht e).resolve_left fun e' => hd (by rw [e'])).2⟩
  twin := h.twin
  self_or_apart := h.self_or_apart
  content_eq := h.content_eq

/-- All the steps from a diagram of a regular set are an effective family. -/
theorem isEffective (hμ : μ ∈ S) : P.IsEffective S μ (steps μ) :=
  IsEffective.of_isSeparated S (h.isSeparated hμ)

/-- The steps that leave a regular set have gain zero. -/
theorem stepGain_eq_zero (hμ : μ ∈ S) {s : ℕ ⊕ ℕ} (hs : s ∈ steps μ) (hS : target μ s ∉ S) :
    P.stepGain μ s = 0 := by
  rcases s with i | i
  · exact h.gain_eq_zero μ hμ i (inl_mem_steps.1 hs) hS
  · exact (hS (h.isRegularInside.removeRow_mem hμ (inr_mem_steps.1 hs))).elim

end IsRegular

end Param

/-! ### The walk rule -/

namespace Param.IsRegular

open Param

variable {k : Type u} [Field k] {P : Param k} {S : Set YoungDiagram}

/-- The neighbours of a diagram in the set. -/
noncomputable def neighbours (a : {μ // μ ∈ S}) : Finset {μ // μ ∈ S} := by
  classical exact ((steps a.1).image (target a.1)).subtype (· ∈ S)

/-- The neighbours within the set are the adjacent diagrams of the set. -/
theorem mem_neighbours {a b : {μ // μ ∈ S}} :
    b ∈ neighbours a ↔ TubaWenzl.Adjacent a.1 b.1 := by
  classical
  rw [neighbours, mem_subtype, mem_image, adjacent_iff]
  constructor
  · rintro ⟨i | i, hi, e⟩
    · exact Or.inl ⟨i, inl_mem_disjSum.1 hi, e.symm⟩
    · exact Or.inr ⟨i, inr_mem_disjSum.1 hi, e.symm⟩
  · rintro (⟨i, hi, e⟩ | ⟨i, hi, e⟩)
    · exact ⟨Sum.inl i, inl_mem_disjSum.2 hi, e.symm⟩
    · exact ⟨Sum.inr i, inr_mem_disjSum.2 hi, e.symm⟩

/-- A neighbour with one box more arises by adding a box. -/
theorem exists_of_mem_neighbours {a b : {μ // μ ∈ S}} (hb : b ∈ neighbours a)
    (hd : b.1.card = a.1.card + 1) : ∃ i ∈ addRows a.1, b.1 = addRow a.1 i :=
  (adjacent_iff.1 (mem_neighbours.1 hb)).resolve_right fun ⟨_, hi, e⟩ => by
    have := card_removeRow hi
    rw [e] at hd
    omega

/-- A weighted sum over neighbours is the weight times the sum of the gains over the steps. -/
theorem sum_neighbours (h : P.IsRegular S) (h2 : (2 : k) ≠ 0) (a : {μ // μ ∈ S}) (φ : k → k) :
    ∑ b ∈ neighbours a, P.dim b.1 * φ (P.stepValue a.1 b.1) =
      P.dim a.1 * ∑ s ∈ steps a.1, P.stepGain a.1 s * φ (P.node a.1 s) := by
  classical
  have := h.isRegularInside.sum_target_all h2 a.2 (h.isEffective a.2)
    (fun s hs hS => h.stepGain_eq_zero a.2 hs hS) φ
  refine Eq.trans ?_ this
  rw [neighbours]
  exact sum_subtype_eq_sum_filter (fun ν => P.dim ν * φ (P.stepValue a.1 ν))

/-- The generating function of the weights of neighbours is that of the gains of the steps. -/
theorem gen_neighbours (h : P.IsRegular S) (h2 : (2 : k) ≠ 0) (a : {μ // μ ∈ S}) (u : k) :
    ∑ c ∈ neighbours a, P.dim c.1 / (P.dim a.1 * (u - P.stepValue a.1 c.1)) =
      ∑ s ∈ steps a.1, P.stepGain a.1 s * (u - P.node a.1 s)⁻¹ := by
  have hne := h.isRegularInside.dim_ne_zero h2 a.2
  refine mul_left_cancel₀ hne ?_
  rw [← h.sum_neighbours h2 a fun x => (u - x)⁻¹, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ hne, div_eq_mul_inv]

/-- **The walk rule of a regular set of diagrams.** -/
noncomputable def walkRule (h : P.IsRegular S) (h2 : (2 : k) ≠ 0) : WalkRule P where
  V := {μ // μ ∈ S}
  nbr := neighbours
  root := ⟨⊥, h.bot_mem⟩
  deg a := a.1.card
  D a := P.dim a.1
  val a b := P.stepValue a.1 b.1
  mem_nbr_symm hb := mem_neighbours.2 (mem_neighbours.1 hb).symm
  deg_nbr hb := (mem_neighbours.1 hb).imp And.right And.right
  deg_root := YoungDiagram.card_bot
  eq_root_of_deg ha := Subtype.ext (YoungDiagram.eq_bot_of_card_eq_zero ha)
  exists_lower {a} ha := by
    have hj := last_mem_remRows fun e : a.1 = ⊥ => ha (Subtype.ext e)
    exact ⟨⟨_, h.isRegularInside.removeRow_mem a.2 hj⟩,
      mem_neighbours.2 (adjacent_iff.2 (Or.inr ⟨_, hj, rfl⟩)), card_removeRow hj⟩
  D_ne a := h.isRegularInside.dim_ne_zero h2 a.2
  D_root := by rw [dim, dif_pos YoungDiagram.card_bot]
  sum_D a := by
    have := h.sum_neighbours h2 a fun _ => 1
    simp only [mul_one, stepGain] at this
    rw [this, (isBalanced_node a.1).sum_gain h2 (h.isSeparated a.2), mul_comm]
  val_root {a} ha := by
    rcases adjacent_iff.1 (mem_neighbours.1 ha) with ⟨i, hi, e⟩ | ⟨i, hi, -⟩
    · rw [e, stepValue_addRow hi]
      rw [addRows_bot, mem_singleton] at hi
      subst hi
      rw [show addContent ⊥ 0 = 0 by
        simp [addContent, rowLen_eq_zero_iff, YoungDiagram.colLen],
        P.content_zero]
    · rw [remRows_bot] at hi
      simp at hi
  one_add_ne {a b} hb := by
    rcases adjacent_iff.1 (mem_neighbours.1 hb) with ⟨i, hi, e⟩ | ⟨i, hi, e⟩
    · rw [e, stepValue_addRow hi]
      exact P.scale_content_ne_zero _
    · rw [e, stepValue_removeRow hi]
      exact P.scale_conj_ne_zero (P.scale_content_ne_zero _)
  val_back {a b} hb := by
    rcases adjacent_iff.1 (mem_neighbours.1 hb) with ⟨i, hi, e⟩ | ⟨i, hi, e⟩
    · have := stepValue_removeRow (P := P) (mem_remRows_addRow hi)
      rw [removeRow_addRow hi, remContent_addRow hi] at this
      rw [e, stepValue_addRow hi, this]
    · have := stepValue_addRow (P := P) (mem_addRows_removeRow hi)
      rw [addRow_removeRow hi, addContent_removeRow hi] at this
      rw [e, stepValue_removeRow hi, this, P.conj_conj (P.scale_content_ne_zero _)]
  val_injOn {a b c} hb hc db dc e := by
    obtain ⟨i, hi, eb⟩ := exists_of_mem_neighbours hb db
    obtain ⟨j, hj, ec⟩ := exists_of_mem_neighbours hc dc
    rw [eb, ec, stepValue_addRow hi, stepValue_addRow hj] at e
    exact Subtype.ext (by
      rw [eb, ec, h.isRegularInside.addRow_eq_of_content a.2 hi hj (ec ▸ c.2) e])
  recursion {a b} hb := by
    simp only [h.gen_neighbours h2]
    rcases adjacent_iff.1 (mem_neighbours.1 hb) with ⟨i, hi, e⟩ | ⟨i, hi, e⟩
    · rw [e, stepValue_addRow hi]
      exact (eventually_recursion hi ((h.isEffective a.2).eventually_gen h2)
        ((h.isEffective (e ▸ b.2)).eventually_gen h2)).mono fun _ hu => hu.1
    · have := eventually_recursion (mem_addRows_removeRow hi)
        ((h.isEffective (e ▸ b.2)).eventually_gen h2)
        (by rw [addRow_removeRow hi]; exact (h.isEffective a.2).eventually_gen h2)
      rw [addContent_removeRow hi] at this
      rw [e, stepValue_removeRow hi]
      exact this.mono fun _ hu => hu.2
  step {a b c} hb hc db dc e := by
    obtain ⟨i, hi, eb⟩ := exists_of_mem_neighbours hb db
    obtain ⟨j, hj, ec⟩ := exists_of_mem_neighbours hc dc
    rw [ec, stepValue_addRow hj, eb, stepValue_addRow hi] at e
    rw [eb] at hj ec
    exact h.isRegularInside.content_addRow_ne hi hj (ec ▸ c.2) e
  swap {a b c} hb hc db dc hw := by
    obtain ⟨i, hi, eb⟩ := exists_of_mem_neighbours hb db
    obtain ⟨j, hj, ec⟩ := exists_of_mem_neighbours hc dc
    rw [ec, stepValue_addRow hj, eb, stepValue_addRow hi] at hw
    rw [eb] at hj ec
    obtain ⟨ν, hS, h1, h3, hd, hv, hv'⟩ :=
      h.isRegularInside.exists_swap hi hj (ec ▸ c.2) hw
    rw [eb, ec, stepValue_addRow hi, stepValue_addRow hj]
    exact ⟨⟨ν, hS⟩, mem_neighbours.2 h1, mem_neighbours.2 (ec ▸ h3), hd, hv, hv'⟩
  diamond {b b' c} hb hb' db db' hne := by
    obtain ⟨i, hi, ec⟩ := exists_of_mem_neighbours hb db
    obtain ⟨j, hj, ec'⟩ := exists_of_mem_neighbours hb' db'
    have hri : i ∈ remRows c.1 := ec ▸ mem_remRows_addRow hi
    have hrj : j ∈ remRows c.1 := ec' ▸ mem_remRows_addRow hj
    have eb : b.1 = removeRow c.1 i := by rw [ec, removeRow_addRow hi]
    have eb' : b'.1 = removeRow c.1 j := by rw [ec', removeRow_addRow hj]
    have hij : i ≠ j := fun e => hne (Subtype.ext (by rw [eb, eb', e]))
    obtain ⟨ρ, hS, h1, h3, hd, hv, hv', hA⟩ :=
      h.isRegularInside.exists_diamond c.2 hri hrj hij
    have hvb : P.stepValue b.1 c.1 = P.content (remContent c.1 i) := by
      rw [ec, stepValue_addRow hi, remContent_addRow hi]
    have hvb' : P.stepValue b'.1 c.1 = P.content (remContent c.1 j) := by
      rw [ec', stepValue_addRow hj, remContent_addRow hj]
    rw [← eb] at h1 hd hv'
    rw [← eb'] at h3 hv
    exact ⟨⟨ρ, hS⟩, mem_neighbours.2 h1, mem_neighbours.2 h3, hd, hv.trans hvb.symm,
      hv'.trans hvb'.symm, by rw [hv', hvb]; exact hA⟩

/-- The walk rule of a regular set is a box rule. -/
theorem isBoxRule (h : P.IsRegular S) (h2 : (2 : k) ≠ 0) :
    (h.walkRule h2).IsBoxRule S Subtype.val where
  injective := Subtype.val_injective
  range := Subtype.range_coe_subtype.trans (Set.ofPred_mem_eq)
  root := rfl
  nbr _ _ := mem_neighbours

end Param.IsRegular

end TubaWenzl
