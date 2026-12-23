import Canon.Bridge.Proofs.Braid.Pure
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.KeepStrands
import Canon.Lemmas.Links3.Braid.KeepStrandsMul
import Canon.Published3.Braid.Shift

/-!
# The kept strands of a braid

`Canon.BraidGroup.keepBraid N β s` is the braid on `N` strands that is left of the braid `β` when
only the strands that start at the places `p` with `s p = true` are kept.  When there are at most
`N` such places, it is the braid `Published3.Braid.keepStrands` of these strands, followed by
straight strands that fill up to `N`.  Otherwise it is the trivial braid by convention.

## Main results

* `Published3.Links.keepBraid_groupEquiv`: the two braids agree.
-/

open Finset Canon.BraidGroup Published3.Braid

namespace Published3.Links

variable {n k N : ℕ}

/-- The number of kept places. -/
private theorem card_eq_keptCount (s : Fin n → Bool) : #{p | s p = true} = keptCount s := by
  rw [card_filter]
  exact sum_congr rfl fun p _ => (Bool.cond_eq_ite ..).symm

/-- What is left of a crossing. -/
private theorem groupEquiv_inclusion_keptCrossing (s : Fin n → Bool) (hs : #{p | s p = true} = k)
    (h : k ≤ N) (i : Fin (n - 1)) :
    Bridge.Braid.groupEquiv N (Published3.Braid.inclusion h (keptCrossing k {p | s p = true} i)) =
      keepBraid N (σ i) s := by
  rw [keepBraid_σ _ _ ((card_eq_keptCount s).symm.trans_le (hs.trans_le h))]
  set S : Finset (Fin n) := {p | s p = true} with hS
  have hmem (p : Fin n) : p ∈ S ↔ s p = true := by simp [hS]
  have hc : Canon.BraidWord.blockStart (keptSizes s) (left i) = #{a ∈ S | a.val < i.val} := by
    rw [hS, filter_comm, card_filter]
    refine sum_congr (ext fun p => ?_) fun p _ => Bool.cond_eq_ite ..
    simp [left, Fin.lt_def]
  rw [keptCrossing_eq (a := left i) (b := right i) rfl rfl (hmem _) (hmem _) rfl, hc]
  split_ifs with hi
  · have h1 : #{a ∈ S | a.val < i.val + 1} = #{a ∈ S | a.val < i.val} + 1 :=
      (card_lt_succ (left i)).trans (congrArg _ (if_pos ((hmem _).2 hi.1)))
    have h2 : #{a ∈ S | a.val < i.val + 1 + 1} = #{a ∈ S | a.val < i.val + 1} + 1 :=
      (card_lt_succ (right i)).trans (congrArg _ (if_pos ((hmem _).2 hi.2)))
    have h3 : #{a ∈ S | a.val < i.val + 1 + 1} ≤ k := (card_filter_le _ _).trans_eq hs
    rw [Braid.Combing.gen_of_lt (by omega), natGen_of_lt (by omega)]
    simp [Published3.Braid.inclusion, Published3.Braid.shift]
  · rw [map_one, map_one]

/-- The kept strands of a braid, when there are not too many. -/
private theorem groupEquiv_inclusion_keepStrands (β : _root_.Braid.BraidGroup n) (s : Fin n → Bool)
    (hs : #{p | s p = true} = k) (h : k ≤ N) :
    Bridge.Braid.groupEquiv N (Published3.Braid.inclusion h
      (keepStrands {p | s p = true} hs β)) = keepBraid N (Bridge.Braid.groupEquiv n β) s := by
  have hT (x : _root_.Braid.BraidGroup n) (s : Fin n → Bool) (hs : #{p | s p = true} = k) :
      #{p | (s ∘ toPerm (Bridge.Braid.groupEquiv n x)) p = true} = k := by
    rw [card_eq_keptCount, keptCount_comp, ← card_eq_keptCount, hs]
  have hmul (x y : _root_.Braid.BraidGroup n) (s : Fin n → Bool) (hs : #{p | s p = true} = k) :
      keepStrands {p | s p = true} hs (x * y) = keepStrands {p | s p = true} hs x *
        keepStrands {p | (s ∘ toPerm (Bridge.Braid.groupEquiv n x)) p = true} (hT x s hs) y :=
    keepStrands_mul _ _ _ _ fun a => by simp [_root_.Braid.toPerm_groupEquiv]
  induction β using _root_.Braid.BraidGroup.induction_σ generalizing s with
  | one => rw [keepStrands_one, map_one, map_one, map_one, keepBraid_one]
  | gen i => rw [keepStrands_σ, groupEquiv_inclusion_keptCrossing s hs h, Bridge.Braid.groupEquiv_σ]
  | mul x y hx hy => rw [hmul, map_mul, map_mul, hx, hy, map_mul, keepBraid_mul]
  | inv x hx =>
    refine mul_right_cancel (b := keepBraid N (Bridge.Braid.groupEquiv n x)
      (s ∘ toPerm (Bridge.Braid.groupEquiv n x⁻¹))) ?_
    rw [← keepBraid_mul, ← hx _ (hT _ s hs), ← map_mul, ← map_mul, ← map_mul, ← hmul,
      inv_mul_cancel, keepStrands_one, map_one, map_one, map_one, keepBraid_one]

/-- **The kept strands of a braid.**  The isomorphism of the two braid groups that keeps the Artin
generators takes the braid of the kept strands to `Canon.BraidGroup.keepBraid`, when straight
strands are added to fill up to `N` strands.  If more than `N` strands are kept, the latter is
trivial. -/
theorem keepBraid_groupEquiv (β : _root_.Braid.BraidGroup n) (s : Fin n → Bool) :
    keepBraid N (Bridge.Braid.groupEquiv n β) s =
      if h : #{p | s p = true} ≤ N then
        Bridge.Braid.groupEquiv N
          (Published3.Braid.inclusion h (keepStrands {p | s p = true} rfl β))
      else 1 := by
  split_ifs with h
  · exact (groupEquiv_inclusion_keepStrands β s rfl h).symm
  · exact dif_neg (card_eq_keptCount s ▸ h)

end Published3.Links
