import Canon.Lemmas.Links2.Proofs.ChordDiagram.Closing
import Canon.Lemmas.Links2.Proofs.StrandChord.Associator
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.ClosedUp

/-!
# Closing up a list of horizontal chords

The proofs on finite type invariants close up a list of horizontal chords on `m` strands to a chord
diagram on a circle that goes down the strands (`Canon.FiniteType.IsClosedUpDiagram`).  This is the
official closing `Published2.ClosingPattern.close` of the diagram in which the chords are stacked,
the circle running through all strands downwards.

## Main results

* `Published2.Links.ChordClosure.prod_chord`: the words of a stack of chords.
* `Published2.Links.ChordClosure.isClosedUpDiagram_iff`
-/

namespace Published2.Links.ChordClosure

open StrandChord Links.StrandWords
open Canon.FiniteType (ChordWord IsClosedUpDiagram Skeleton closureEnds closureStrands
  mem_closureStrands perm_closureStrands)
open _root_.ChordDiagram (OnCircles)

variable {m n : ℕ}

/-- The ends of the chords `l`, listed from the top, on the strand `s` from bottom to top. -/
def endsOn (l : Fin n → Fin m × Fin m) (s : Fin m) : List (Fin n) :=
  ((List.finRange n).filter fun j => decide (s = (l j).1 ∨ s = (l j).2)).reverse

/-- A chord between two strands has two ends. -/
theorem count_endsOn {l : Fin n → Fin m × Fin m} (hl : ∀ j, (l j).1 ≠ (l j).2) (a : Fin n) :
    ∑ s, (endsOn l s).count a = 2 := by
  have h : ∀ s, (endsOn l s).count a = if s ∈ ({(l a).1, (l a).2} : Finset (Fin m)) then 1 else 0 :=
    fun s => by
      rw [endsOn, List.count_reverse, List.Nodup.count ((List.nodup_finRange n).filter _)]
      simp
  simp only [h]
  rw [Finset.sum_boole, Nat.cast_id, Finset.filter_univ_mem, Finset.card_pair (hl a)]

/-- **A stack of chords**: the diagram whose ends are listed on each strand is the product of its
chords, the first one on top. -/
theorem prod_chord {l : Fin n → Fin m × Fin m} (hl : ∀ j, (l j).1 ≠ (l j).2) :
    (List.ofFn fun j => Diagram.chord (l j).1 (l j).2).prod = ofWords (endsOn l) := by
  induction n with
  | zero => exact ofOther_empty.symm
  | succ n ih =>
    let e : Fin 1 ⊕ Fin n → Fin (n + 1) := Sum.elim (fun _ => 0) Fin.succ
    have he : Function.Injective e := (Function.injective_of_subsingleton _).sumElim
      (Fin.succ_injective n) fun _ _ => (Fin.succ_ne_zero _).symm
    let w : Fin m → List (Fin 1) := fun s =>
      (if s = (l 0).1 then [0] else []) ++ if s = (l 0).2 then [0] else []
    have hw : ∀ s, endsOn l s =
        (((endsOn (fun j => l j.succ) s).map Sum.inr ++ (w s).map Sum.inl).map e) := fun s => by
      have h0 : (w s).map (e ∘ Sum.inl) = if s = (l 0).1 ∨ s = (l 0).2 then [0] else [] := by
        have h1 := hl 0
        have h2 := h1.symm
        simp only [w]
        split_ifs <;> simp_all [e]
      rw [List.map_append, List.map_map, List.map_map, h0, endsOn, endsOn, List.finRange_succ,
        List.filter_cons, List.filter_map, List.map_reverse]
      split_ifs with h1 h2 h2 <;> simp_all [e, Function.comp_def]
    rw [List.ofFn_succ, List.prod_cons, ih fun j => hl j.succ, ← ofOther_singleChord, funext hw,
      ofWords_map he]
    exact (ofWords_stack (count_strandWord (ChordWord.singleChord _ _))
      (count_endsOn fun j => hl j.succ)).symm

/-- The circle that goes down the strands in the order of a permutation with one cycle. -/
def downwards {π : Equiv.Perm (Fin m)} (hπ : ∀ i j, π.SameCycle i j) (i₀ : Fin m) :
    ClosingPattern (Fin m) 1 where
  walk _ := (closureStrands π i₀).map fun s => (s, false)
  sum_count s := by
    rw [Fin.sum_univ_one, List.map_map]
    refine (congrArg _ (List.map_id _)).trans ?_
    rw [(perm_closureStrands hπ i₀).count_eq, List.count_eq_one_of_mem (List.nodup_finRange m)
      (List.mem_finRange s)]

/-- **Closing up a list of chords** is the official closing of the product of the chords along the
circle that goes down the strands in the order of the permutation. -/
theorem isClosedUpDiagram_iff {π : Equiv.Perm (Fin m)} (hπ : ∀ i j, π.SameCycle i j) (i₀ : Fin m)
    {l : Fin n → Fin m × Fin m} (hl : ∀ j, (l j).1 ≠ (l j).2)
    (D : Canon.FiniteType.ChordDiagram Skeleton.circle n) :
    IsClosedUpDiagram π l D ↔ OnCircles.ofOther (k := 1) D =
      (downwards hπ i₀).close (List.ofFn fun j => Diagram.chord (l j).1 (l j).2).prod := by
  let w : ChordWord (Skeleton.strands m) (Fin n) :=
    ⟨Sum.elim (fun c => c.elim0) (endsOn l), fun a => (sum_strands _).trans (count_endsOn hl a)⟩
  have h : IsClosedUpDiagram π l (.mk (closedWord (downwards hπ i₀) w)) := by
    refine ⟨i₀, _, ?_, rfl⟩
    exact (List.flatMap_map _ _ _).trans (List.flatMap_congr fun s _ => List.reverse_reverse _)
  rw [prod_chord hl, show ofWords (endsOn l) = ofOther (.mk w) from rfl, ← ofOther_closedWord,
    OnCircles.ofOther_injective.eq_iff]
  exact ⟨fun hD => hD.unique hπ h, fun hD => hD ▸ h⟩

end Published2.Links.ChordClosure
