import Canon.Bridge.Proofs.Virtual.GaussMoves
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit
import Canon.Other.Proofs.Lemmas.Knot.GaussMovesLift
import Canon.Published2.Braid.ShortCircuitGauss

/-!
# The Gauss diagram of the short-circuit closure: the two versions agree

For a braid word on an odd number of strands the official Gauss diagram of the short-circuit closure
stores the cyclic word of the passages through the crossings. The diagram of the proofs stores the
step from each passage to the next one, and exists for any number of strands.

## Main results

* `Published2.Links.ShortCircuitGauss.toSuccessor_eq`: the two diagrams agree.
* `Published2.Links.ShortCircuitGauss.gaussDiagram_knotShortCircuitDiagram`: the link diagram that
  the proofs attach to the word has the official Gauss diagram.
-/

open Canon Canon.BraidGroup GaussDiagramB
open Published2.Braid (crossingStrand passages shortCircuitGauss)

namespace Published2.Links.ShortCircuitGauss

variable {n : ℕ}

/-- The permutation of the strands in the official sense is inverse to the one of the proofs. -/
theorem strandPerm_symm (w : BraidWord n) :
    (_root_.Braid.strandPerm w).symm = toPerm (ofWord w) := by
  induction w with
  | nil => exact (map_one _).symm
  | cons l w ih =>
    rw [_root_.Braid.strandPerm_cons, toPerm_ofWord_cons, ← ih]
    rfl

/-- The strand at a passage is the same in both versions, which mark the upper passage with opposite
truth values. -/
theorem crossingStrand_eq (w : BraidWord n) (e : Fin w.length × Bool) :
    crossingStrand w e = passageStrand w (endFlip _ e) := by
  obtain ⟨c, b⟩ := e
  rw [crossingStrand, passageStrand, strandPerm_symm]
  refine congrArg (toPerm (ofWord (w.take c))) ?_
  by_cases h : b = (w.get c).2
  · exact (if_pos h).trans (if_neg fun h' : (!b) = (w.get c).2 => Bool.not_eq.1 h' h).symm
  · exact (if_neg h).trans (if_pos (Bool.not_eq.2 h : (!b) = (w.get c).2)).symm

/-- The two strands at a crossing are different. -/
theorem crossingStrand_injective (w : BraidWord n) {c : Fin w.length} {b b' : Bool}
    (h : crossingStrand w (c, b) = crossingStrand w (c, b')) : b = b' := by
  have h' := (_root_.Braid.strandPerm (w.take c)).symm.injective h
  split_ifs at h' with h₁ h₂ h₂
  · exact h₁.trans h₂.symm
  · simp at h'
  · simp at h'
  · exact (Bool.eq_not.2 h₁).trans (Bool.eq_not.2 h₂).symm

/-- A strand meets the crossings from top to bottom. -/
theorem pairwise_strandPassages (w : BraidWord n) (k : Fin n) :
    (strandPassages w k).Pairwise fun x y => x.1 ≤ y.1 := by
  induction w generalizing k with
  | nil => exact List.Pairwise.nil
  | cons l w ih =>
    have h : ((strandPassages w (Equiv.swap (left l.1) (right l.1) k)).map
        (Prod.map Fin.succ id)).Pairwise fun x y => x.1 ≤ y.1 :=
      List.pairwise_map.2 ((ih _).imp fun h => Fin.succ_le_succ_iff.2 h)
    rw [strandPassages]
    split_ifs
    · exact List.pairwise_cons.2 ⟨fun _ _ => Fin.zero_le _, h⟩
    · exact List.pairwise_cons.2 ⟨fun _ _ => Fin.zero_le _, h⟩
    · exact h

/-- The passages of a strand are the same in both versions, in the same order. -/
theorem map_passages (w : BraidWord n) (k : Fin n) :
    (passages w k).map (endFlip _) = strandPassages w k := by
  have hmem : ∀ e, e ∈ (passages w k).map (endFlip _) ↔ e ∈ strandPassages w k := fun e => by
    rw [mem_strandPassages_iff, ← (endFlip _).apply_symm_apply e,
      List.mem_map_of_injective (endFlip _).injective, Published2.Braid.mem_passages,
      crossingStrand_eq, eq_comm]
  refine List.Perm.eq_of_pairwise (le := fun x y => x.1 ≤ y.1) (fun x y hx hy h h' => ?_) ?_ ?_
    ((List.perm_ext_iff_of_nodup ((Published2.Braid.nodup_passages w k).map (endFlip _).injective)
      (nodup_strandPassages w k)).2 hmem)
  · obtain ⟨c, b⟩ := x
    obtain ⟨c', b'⟩ := y
    obtain rfl : c = c' := le_antisymm h h'
    have hx := (mem_strandPassages_iff _ _ _).1 ((hmem _).1 hx)
    have hy := (mem_strandPassages_iff _ _ _).1 hy
    have := crossingStrand_injective w (c := c) (b := !b) (b' := !b') (by
      rw [crossingStrand_eq, crossingStrand_eq, endFlip_apply, endFlip_apply, Bool.not_not,
        Bool.not_not, ← hx, ← hy])
    rw [Bool.not_inj this]
  · refine List.pairwise_map.2 (List.Pairwise.filter _ (List.pairwise_flatMap.2 ⟨fun c _ => ?_, ?_⟩))
    · exact List.pairwise_map.2 (List.pairwise_of_forall fun _ _ => le_rfl)
    · refine (List.pairwise_lt_finRange _).imp fun {c c'} hc x hx y hy => ?_
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨b', -, rfl⟩ := List.mem_map.1 hy
      exact hc.le
  · exact pairwise_strandPassages w k

/-- The passages along the closure are the same in both versions, in the same order. -/
theorem map_circle {m : ℕ} (w : BraidWord (2 * m + 1)) :
    ((List.finRange (2 * m + 1)).flatMap fun k =>
      if Even k.val then passages w k else (passages w k).reverse).map (endFlip _) =
        closurePassages w := by
  simp only [List.map_flatMap, closurePassages, ← List.flatMap_def]
  refine List.flatMap_congr fun k _ => ?_
  split_ifs
  · exact map_passages w k
  · exact List.map_reverse.trans (congrArg _ (map_passages w k))

/-- **The Gauss diagrams of the short-circuit closure agree** for every braid word on an odd number
of strands: they have the same arrows with the same signs, in the same order on one circle. -/
theorem toSuccessor_eq {m : ℕ} (w : BraidWord (2 * m + 1)) :
    (shortCircuitGauss w).toSuccessor = closureGauss w := by
  set l : List (Fin w.length × Bool) := (List.finRange (2 * m + 1)).flatMap fun k =>
    if Even k.val then passages w k else (passages w k).reverse with hl
  have hcl : l.map (endFlip _) = closurePassages w := map_circle w
  have hnd : l.Nodup := .of_map _ (hcl ▸ nodup_closurePassages w)
  have hmem : ∀ x, x ∈ l := fun x =>
    (List.mem_map_of_injective (endFlip _).injective).1 (hcl ▸ mem_closurePassages w _)
  refine (GaussDiagram.mk.injEq ..).mpr ⟨rfl, ?_, heq_of_eq (Equiv.ext fun x => ?_),
    heq_of_eq (funext fun c => ?_)⟩
  · have h : l.length = 0 ↔ w.length = 0 := by
      rw [List.length_eq_zero_iff]
      refine ⟨fun h => ?_, fun h => List.eq_nil_iff_forall_not_mem.2 fun x => ?_⟩
      · by_contra h'
        exact absurd (hmem (⟨0, Nat.pos_of_ne_zero h'⟩, true)) (by rw [h]; exact List.not_mem_nil)
      · exact absurd x.1.isLt (by omega)
    have h' : ∀ i, ((shortCircuitGauss w).circle i).length = 0 ↔ w.length = 0 := fun _ => h
    simp only [h', Finset.filter_const]
    split_ifs <;> rfl
  · obtain ⟨x, rfl⟩ := (endFlip _).surjective x
    refine ((shortCircuitGauss w).toSuccessor_next x).trans ?_
    rw [next_apply_eq_formPerm (i := 0) _ (m := l) rfl hnd (hmem x)]
    refine (List.formPerm_map_apply_o (endFlip _).injective hnd (hmem x)).symm.trans ?_
    rw [hcl]
    rfl
  · refine Eq.trans ?_ (closureSign_eq w c).symm
    show decide ((if (w.get c).2 then 1 else -1) * (-1 : ℤˣ) ^
      ((crossingStrand w (c, false)).val + (crossingStrand w (c, true)).val) = 1) = _
    rw [crossingStrand_eq, crossingStrand_eq]
    simp only [endFlip_apply, Bool.not_false, Bool.not_true]
    cases (w.get c).2 <;>
      rcases Nat.even_or_odd ((passageStrand w (c, true)).val + (passageStrand w (c, false)).val)
        with h | h <;> simp [h, h.neg_one_pow, ← Nat.not_odd_iff_even]

/-- **The diagram of the short-circuit closure.** For every braid word on an odd number of strands,
the link diagram of the proofs has the official Gauss diagram. -/
theorem gaussDiagram_knotShortCircuitDiagram {m : ℕ} (w : BraidWord (2 * m + 1)) :
    (knotShortCircuitDiagram w).gaussDiagram = (shortCircuitGauss w).toSuccessor :=
  (GaussDiagram.gaussDiagram_toLinkDiagram_eq (closureGauss w)).trans (toSuccessor_eq w).symm

end Published2.Links.ShortCircuitGauss
