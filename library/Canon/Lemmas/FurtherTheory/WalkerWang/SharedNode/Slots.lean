/-
The numbering of the ends at a node of the lattice.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.Defs

/-!
# The numbers of the ends at a node

The counterclockwise numbering takes each end of the node once, and the slots of every visit
follow each other in it as round the vertex of the patch.

## Main results

* `FurtherTheory.WalkerWang.ccwEnd_slotOf`, `FurtherTheory.WalkerWang.slotOf_ccwEnd`: the
  numbering is a bijection with the ends.
* `FurtherTheory.WalkerWang.visitSlot_succSlot`: the next slot counterclockwise has the next
  number.
-/

namespace FurtherTheory.WalkerWang

open HigherFusion.WalkerWang

variable (S : HalfSpaceLattice)

/-- What is known of the numbered ends. -/
theorem ccwEnd_spec (x : Node) :
    ccwEnd S x 0 ∈ S.ends x ∧ ccwEnd S x 1 ∈ S.ends x ∧ ccwEnd S x 2 ∈ S.ends x ∧
      S.IsCounterclockwise (S.endVec (ccwEnd S x 0)) (S.endVec (ccwEnd S x 1))
        (S.endVec (ccwEnd S x 2)) ∧
      S.leaves (ccwEnd S x 1) = S.leaves (ccwEnd S x 2) ∧
      S.leaves (ccwEnd S x 0) ≠ S.leaves (ccwEnd S x 1) :=
  (S.existsUnique_odd_end x).choose_spec.1

/-- A numbered end is an end of the node. -/
theorem ccwEnd_mem (x : Node) (k : Fin 3) : ccwEnd S x k ∈ S.ends x := by
  obtain ⟨h0, h1, h2, -⟩ := ccwEnd_spec S x
  fin_cases k
  exacts [h0, h1, h2]

/-- Three vectors are not counterclockwise in both orders. -/
theorem not_isCounterclockwise_swap {u v w : Fin 3 → ℝ} (h : S.IsCounterclockwise u v w) :
    ¬S.IsCounterclockwise u w v := by
  have key : ∀ a b : Fin 3 → ℝ, det3 b a (-S.n) = -det3 a b (-S.n) := fun a b => by
    unfold det3
    ring
  simp only [HalfSpaceLattice.IsCounterclockwise, key u w, key w v, key v u] at h ⊢
  rintro (k | k | k) <;> rcases h with h | h | h <;> linarith [h.1, h.2, k.1, k.2]

/-- The numbering is injective. -/
theorem ccwEnd_injective (x : Node) : Function.Injective (ccwEnd S x) := by
  obtain ⟨-, -, -, hc, hl, hne⟩ := ccwEnd_spec S x
  have h12 : ccwEnd S x 1 ≠ ccwEnd S x 2 := fun h => by
    rw [h] at hc
    exact not_isCounterclockwise_swap S hc hc
  have h01 : ccwEnd S x 0 ≠ ccwEnd S x 1 := fun h => hne (congrArg S.leaves h)
  have h02 : ccwEnd S x 0 ≠ ccwEnd S x 2 := fun h => hne ((congrArg S.leaves h).trans hl.symm)
  intro a b h
  fin_cases a <;> fin_cases b <;>
    first
    | rfl
    | exact absurd h h01
    | exact absurd h.symm h01
    | exact absurd h h02
    | exact absurd h.symm h02
    | exact absurd h h12
    | exact absurd h.symm h12

/-- Every end of the node is numbered. -/
theorem exists_ccwEnd {x : Node} {e : End} (he : e ∈ S.ends x) : ∃ k, ccwEnd S x k = e := by
  classical
  have himg : Finset.univ.image (ccwEnd S x) = S.ends x := by
    refine Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 fun k _ => ccwEnd_mem S x k) ?_
    rw [Finset.card_image_of_injective _ (ccwEnd_injective S x), S.card_ends]
    rfl
  rw [← himg] at he
  simpa using he

/-- The number of a numbered end. -/
theorem slotOf_ccwEnd (x : Node) (k : Fin 3) : slotOf S x (ccwEnd S x k) = k := by
  have hi := ccwEnd_injective S x
  fin_cases k <;> simp [slotOf, hi.eq_iff]

/-- An end has its number. -/
theorem ccwEnd_slotOf {x : Node} {e : End} (he : e ∈ S.ends x) :
    ccwEnd S x (slotOf S x e) = e := by
  obtain ⟨k, rfl⟩ := exists_ccwEnd S he
  rw [slotOf_ccwEnd]

/-- The slot of a visit holds the end with its number. -/
theorem ccwEnd_visitSlot (P : Plaquette) (i : Fin (loopLength S P)) (k : Fin 3) :
    ccwEnd S (visit S P i).node (visitSlot S P i k) = slotEnd S P i k :=
  ccwEnd_slotOf S (slotEnd_mem P i k)

/-- Three different things listed give an injective function. -/
theorem injective_vec3 {α : Type*} {p q r : α} (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) :
    Function.Injective ![p, q, r] := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [eq_comm]

/-- The slots of a visit have different numbers. -/
theorem visitSlot_injective (P : Plaquette) (i : Fin (loopLength S P)) :
    Function.Injective (visitSlot S P i) := by
  obtain ⟨-, h20, h21⟩ := (S.leg_iff P i _).1 rfl
  intro a b h
  refine injective_vec3 (visit_mem_ends (S := S) P i).2.2 h20 h21 ?_
  have h' := congrArg (ccwEnd S (visit S P i).node) h
  rwa [ccwEnd_visitSlot, ccwEnd_visitSlot] at h'

/-- The next slot counterclockwise has the next number. -/
theorem visitSlot_succSlot (P : Plaquette) (i : Fin (loopLength S P)) (k : Fin 3) :
    visitSlot S P i (Patch.succSlot (visitOri S P i) k) = visitSlot S P i k + 1 := by
  have hd : ∀ o k, Patch.succSlot o k ≠ k ∧ Patch.succSlot o (Patch.succSlot o k) ≠ k ∧
      Patch.succSlot o (Patch.succSlot o k) ≠ Patch.succSlot o k := by decide
  obtain ⟨h1, h2, h3⟩ := hd (visitOri S P i) k
  have hv := visitSlot_injective S P i
  have hc := isCounterclockwise_slotEnd (S := S) P i k
  rw [← ccwEnd_visitSlot, ← ccwEnd_visitSlot, ← ccwEnd_visitSlot] at hc
  obtain ⟨-, -, -, h0, -⟩ := ccwEnd_spec S (visit S P i).node
  have h1' := isCounterclockwise_rotate h0
  have h2' := isCounterclockwise_rotate h1'
  have hbase : ∀ a, S.IsCounterclockwise (S.endVec (ccwEnd S (visit S P i).node a))
      (S.endVec (ccwEnd S (visit S P i).node (a + 1)))
      (S.endVec (ccwEnd S (visit S P i).node (a + 2))) := by
    intro a
    fin_cases a
    exacts [h0, h1', h2']
  have key : ∀ a b c : Fin 3, b ≠ a → c ≠ a → c ≠ b → b = a + 1 ∨ b = a + 2 ∧ c = a + 1 := by
    decide
  rcases key _ _ _ (hv.ne h1) (hv.ne h2) (hv.ne h3) with h | ⟨hb, hc'⟩
  · exact h
  · rw [hb, hc'] at hc
    exact absurd hc (not_isCounterclockwise_swap S (hbase _))

end FurtherTheory.WalkerWang
