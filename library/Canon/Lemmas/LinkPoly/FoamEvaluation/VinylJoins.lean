/-
Joins of the events of two webs of words that differ in a segment.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.EventJoins
import Canon.Lemmas.LinkPoly.FoamEvaluation.EventPaths
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylEvents

/-!
# Joins along a changed segment

Two words share what is before and after a segment, and their choices there.  When in every strand
the events of the two segments are joined and every event outside goes through to itself, the
events of the two levels are joined, and up to parity the pairs with the down first are those at
the segment and the events outside.

* `GlFoam.Vinyl.isEventJoin_levelEvents`: the join.
-/

namespace GlFoam

namespace Vinyl

variable {k : ℕ} {C α β : Type*} [DecidableEq C] (i j : C)

/-- **Joins along a changed segment.** -/
theorem isEventJoin_levelEvents {A B S S' : List (ℕ × α)} {y : Fin k → C}
    {bA bS bS' bB : List Bool} (hA : bA.length = A.length) (hS : bS.length = S.length)
    (hS' : bS'.length = S'.length)
    (hlevel : bottomLevel (S'.map Prod.fst) (bottomLevel (A.map Prod.fst) y bA) bS' =
      bottomLevel (S.map Prod.fst) (bottomLevel (A.map Prod.fst) y bA) bS)
    {J : β → β → Prop} (hJ : ∀ ⦃u v⦄, J u v → J v u) {f g : α × Bool → β}
    (hout : ∀ r, ∀ e ∈ rankEvents i j r A y bA ++ rankEvents i j r B
      (bottomLevel (S.map Prod.fst) (bottomLevel (A.map Prod.fst) y bA) bS) bB, J (f e.2) (g e.2))
    {c : ℕ → ℤ}
    (hloc : ∀ r < k, IsEventJoin J
      ((rankEvents i j r S' (bottomLevel (A.map Prod.fst) y bA) bS').map (fun e => (e.1, f e.2)) ++
        turnEvents ((rankEvents i j r S (bottomLevel (A.map Prod.fst) y bA) bS).map
          fun e => (e.1, g e.2)))
      (c r)) :
    ∃ e, IsEventJoin J
      ((levelEvents i j (A ++ (S' ++ B)) y (bA ++ (bS' ++ bB))).map (fun e => (e.1, f e.2)) ++
        turnEvents ((levelEvents i j (A ++ (S ++ B)) y (bA ++ (bS ++ bB))).map
          fun e => (e.1, g e.2))) e ∧
      Even (e + (eventPoints false (levelEvents i j (A ++ (S ++ B)) y (bA ++ (bS ++ bB)))).length +
        ((List.range k).map fun r => c r + (eventPoints false
          (rankEvents i j r S (bottomLevel (A.map Prod.fst) y bA) bS)).length).sum) := by
  set z := bottomLevel (A.map Prod.fst) y bA with hz
  set v := bottomLevel (S.map Prod.fst) z bS with hv
  set P := fun r => rankEvents i j r A y bA
  set T := fun r => rankEvents i j r S z bS
  set T' := fun r => rankEvents i j r S' z bS'
  set Q := fun r => rankEvents i j r B v bB
  have e₀ : ∀ r, rankEvents i j r (A ++ (S ++ B)) y (bA ++ (bS ++ bB)) = P r ++ (T r ++ Q r) :=
    fun r => by rw [rankEvents_append i j r A _ y bA _ hA, rankEvents_append i j r S _ _ bS _ hS]
  have e₁ : ∀ r, rankEvents i j r (A ++ (S' ++ B)) y (bA ++ (bS' ++ bB)) =
      P r ++ (T' r ++ Q r) := fun r => by
    rw [rankEvents_append i j r A _ y bA _ hA, rankEvents_append i j r S' _ _ bS' _ hS', ← hz,
      hlevel]
  set d : ℕ → ℤ := fun r =>
    ((eventPoints false (P r)).length + (eventPoints false (Q r)).length : ℕ) + c r with hd
  have hrank : ∀ r ∈ List.range k, IsEventJoin J
      ((P r ++ (T' r ++ Q r)).map (fun e => (e.1, f e.2)) ++
        turnEvents ((P r ++ (T r ++ Q r)).map fun e => (e.1, g e.2)))
      (d r) := by
    intro r hr
    have thru : ∀ L : List (Bool × α × Bool), (∀ e ∈ L, J (f e.2) (g e.2)) →
        IsEventJoin J (L.map (fun e => (e.1, f e.2)) ++ turnEvents (L.map fun e => (e.1, g e.2)))
          ((eventPoints false L).length : ℤ) := by
      intro L hL
      have := IsEventJoin.through hJ (l := L.map fun e => (e.1, f e.2))
        (l' := L.map fun e => (e.1, g e.2))
        (by
          simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff,
            List.forall₂_same]
          exact fun e he => ⟨trivial, hL e he⟩)
      simpa [eventPoints_map f] using this
    have hP := thru (P r) fun e he => hout r e (List.mem_append_left _ he)
    have hQ := thru (Q r) fun e he => hout r e (List.mem_append_right _ he)
    have hm := hQ.insert (hloc r (List.mem_range.1 hr))
    have := hm.insert hP
    simp only [List.map_append, turnEvents_append, List.append_assoc] at this ⊢
    convert this using 1
    simp only [hd]
    push_cast
    ring
  refine ⟨((List.range k).map d).sum, ?_, ?_⟩
  · have := IsEventJoin.flatMap hrank
    simp only [levelEvents, List.map_flatMap, e₀, e₁]
    exact this
  · have hl : ∀ l : List ℕ,
        Even ((l.map d).sum + (eventPoints false (l.flatMap fun r => P r ++ (T r ++ Q r))).length +
          (l.map fun r => c r + ((eventPoints false (T r)).length : ℤ)).sum) := by
      intro l
      induction l with
      | nil => simp [eventPoints]
      | cons r l ih =>
        obtain ⟨n, hn⟩ := ih
        refine ⟨n + (eventPoints false (P r)).length + (eventPoints false (Q r)).length + c r +
          (eventPoints false (T r)).length, ?_⟩
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, eventPoints_append,
          List.length_append, hd] at hn ⊢
        push_cast at hn ⊢
        linarith
    simp only [levelEvents, e₀]
    exact hl _

end Vinyl

end GlFoam
