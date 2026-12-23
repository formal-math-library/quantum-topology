/-
The conjugacy classes of a free group.
-/
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# The conjugacy classes of a free group

In a free group on at least two letters every element other than `1` has infinitely many
conjugates: conjugating a reduced word by the powers of a letter which cancels neither with its
first nor with its last letter gives longer and longer reduced words.

* `FreeGroup.IsReduced.replicate_append_replicate`
* `FreeGroup.infinite_conj`
-/

namespace FreeGroup

variable {α : Type*}

/-- A reduced word stays reduced between the powers of a letter and of its inverse, when the letter
has the sign of the first letter of the word and another generator than the last one. -/
theorem IsReduced.replicate_append_replicate {x a b : α × Bool} {L : List (α × Bool)}
    (hL : IsReduced L) (ha : a ∈ L.head?) (hb : b ∈ L.getLast?) (hxa : x.2 = a.2)
    (hxb : x.1 ≠ b.1) (n : ℕ) :
    IsReduced (List.replicate n x ++ (L ++ List.replicate n (x.1, !x.2))) := by
  refine List.IsChain.append (List.isChain_replicate_of_rel n fun _ => rfl)
    (List.IsChain.append hL (List.isChain_replicate_of_rel n fun _ => rfl) ?_) ?_
  · intro c hc d hd h
    obtain rfl := Option.mem_unique hb hc
    rw [List.eq_of_mem_replicate (List.mem_of_mem_head? hd)] at h
    exact absurd h.symm hxb
  · intro c hc d hd _
    rw [List.head?_append_of_ne_nil _ (List.ne_nil_of_mem (List.mem_of_mem_head? ha))] at hd
    obtain rfl := Option.mem_unique ha hd
    rw [List.eq_of_mem_replicate (List.mem_of_mem_getLast? hc)]
    exact hxa

/-- **Free groups have infinite conjugacy classes**: an element other than `1` of a free group on
at least two letters has infinitely many conjugates. -/
theorem infinite_conj [Nontrivial α] {g : FreeGroup α} (hg : g ≠ 1) :
    {k : FreeGroup α | ∃ h : FreeGroup α, k = h * g * h⁻¹}.Infinite := by
  classical
  have hne : g.toWord ≠ [] := fun h => hg (toWord_eq_nil_iff.1 h)
  obtain ⟨c, hc⟩ := exists_ne (g.toWord.getLast hne).1
  let w (n : ℕ) : List (α × Bool) := List.replicate n (c, (g.toWord.head hne).2)
  have key (n : ℕ) : norm (mk (w n) * g * (mk (w n))⁻¹) = n + (g.norm + n) := by
    have h1 : mk (w n) * g * (mk (w n))⁻¹ = mk (w n ++ (g.toWord ++ invRev (w n))) := by
      rw [← mul_mk, ← mul_mk, mk_toWord, inv_mk, mul_assoc]
    have h2 : invRev (w n) = List.replicate n (c, !(g.toWord.head hne).2) := by
      simp [w, invRev]
    have h3 := isReduced_toWord.replicate_append_replicate (x := (c, (g.toWord.head hne).2))
      (List.head_mem_head? hne) (List.getLast_mem_getLast? hne) rfl hc n
    rw [h1, norm, toWord_mk, h2, h3.reduce_eq]
    simp [norm]
  refine Set.infinite_of_injective_forall_mem (f := fun n => mk (w n) * g * (mk (w n))⁻¹)
    (fun m n h => ?_) fun n => ⟨_, rfl⟩
  have h1 := (key m).symm.trans ((congrArg norm h).trans (key n))
  omega

end FreeGroup
