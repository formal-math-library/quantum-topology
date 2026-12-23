/-
The two strands at a crossing of a braid word.
-/
import Canon.Lemmas.Braid.Geometric

/-!
# The strands at a crossing of a braid word

* `Published2.Braid.crossingStrand`: the upper or lower strand at a crossing.
* `Published2.Braid.passages`: the crossings along a strand.
-/

namespace Published2.Braid

open _root_.Braid

variable {n : ℕ}

/-- The strand of the braid word `w` that passes over the crossing of the letter with index `e.1`
if `e.2` is false, and under it if `e.2` is true.  A strand is named by the place where it starts at
the top.  At a generator the strand from the left passes under the other one, at the inverse of a
generator it passes over. -/
def crossingStrand (w : List (Fin (n - 1) × Bool)) (e : Fin w.length × Bool) : Fin n :=
  (strandPerm (w.take e.1)).symm
    (if e.2 = (w.get e.1).2 then ⟨(w.get e.1).1, by omega⟩ else ⟨(w.get e.1).1 + 1, by omega⟩)

/-- The crossings that the strand `k` of the braid word `w` meets on its way down, each with the
information whether the strand passes under it. -/
def passages (w : List (Fin (n - 1) × Bool)) (k : Fin n) : List (Fin w.length × Bool) :=
  ((List.finRange w.length).product [false, true]).filter fun e => crossingStrand w e = k

/-- The passages of a strand are those for which it is the strand at the crossing. -/
theorem mem_passages {w : List (Fin (n - 1) × Bool)} {k : Fin n} {e : Fin w.length × Bool} :
    e ∈ passages w k ↔ crossingStrand w e = k := by
  obtain ⟨j, b⟩ := e
  cases b <;> simp [passages]

/-- A strand passes over or under a crossing once at most. -/
theorem nodup_passages (w : List (Fin (n - 1) × Bool)) (k : Fin n) : (passages w k).Nodup :=
  ((List.nodup_finRange _).product (by decide)).filter _

end Published2.Braid
