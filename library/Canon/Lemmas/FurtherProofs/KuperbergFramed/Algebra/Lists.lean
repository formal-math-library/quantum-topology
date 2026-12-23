/-
The lists of the crossings of a framed Heegaard diagram.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Data.List.FinRange

/-!
# The lists of the crossings of a diagram

The crossings of a framed Heegaard diagram stand in the lists of the circles which meet there. These
are the rearrangements of these lists when a circle or a block of crossings is brought to the front,
when the base point of a circle passes a crossing, and when a circle slides over another one.

## Main definitions

* `FurtherProofs.KuperbergFramed.crossingSign n`, `FurtherProofs.KuperbergFramed.signedSum`: the
  sign of a crossing, and sums with these signs.
* `FurtherProofs.KuperbergFramed.withCopies`: the crossings of a circle with copies of those which
  lie on another one.
-/

universe w

namespace FurtherProofs.KuperbergFramed

variable {X : Type w} {g : ℕ} {l l₁ l₂ u₁ u₂ : List X} {x : X}

/-- One member of a family of circles stands first. -/
theorem perm_ofFn_cons {Y : Type*} (f : Fin g → Y) (p : Fin g) :
    (List.ofFn f).Perm (f p :: ((List.finRange g).erase p).map f) := by
  rw [List.ofFn_eq_map, ← List.map_cons]
  exact (List.perm_cons_erase (List.mem_finRange p)).map f

/-- One member of a family of circles is replaced. -/
theorem perm_ofFn_update {Y : Type*} (f : Fin g → Y) (p : Fin g) (y : Y) :
    (List.ofFn (Function.update f p y)).Perm (y :: ((List.finRange g).erase p).map f) := by
  refine (perm_ofFn_cons _ p).trans ?_
  rw [Function.update_self, List.map_congr_left fun q hq => Function.update_of_ne
    (((List.nodup_finRange g).mem_erase_iff.1 hq).1) y f]

/-- A block of entries brought to the front. -/
theorem perm_block (l₁ x l₂ s : List X) :
    ((l₁ ++ (x ++ l₂)) ++ s).Perm (x ++ (l₁ ++ (l₂ ++ s))) := by
  rw [← List.append_assoc l₁, ← List.append_assoc x, ← List.append_assoc (x ++ l₁)]
  exact (List.perm_append_comm.append_right l₂).append_right s

/-- Blocks with the same entries in two lists. -/
theorem perm_block_iff {z z' s s' : List X} (hz : z.Perm z') :
    ((l₁ ++ (z ++ l₂)) ++ s).Perm ((u₁ ++ (z' ++ u₂)) ++ s') ↔
      ((l₁ ++ l₂) ++ s).Perm ((u₁ ++ u₂) ++ s') := by
  rw [(perm_block l₁ z l₂ s).congr_left, (perm_block u₁ z' u₂ s').congr_right,
    (hz.append_right _).congr_left, List.perm_append_left_iff, List.append_assoc,
    List.append_assoc]

/-- The first crossing of the first lower circle as its last one. -/
theorem perm_base_iff {m : ℤ} {L U : List (ℤ × List X)} :
    (((m, l ++ [x]) :: L).flatMap Prod.snd).Perm (U.flatMap Prod.snd) ↔
    (((m, x :: l) :: L).flatMap Prod.snd).Perm (U.flatMap Prod.snd) :=
  ((List.perm_append_singleton x l).append_right _).congr_left _

/-- The crossings of the circles with blocks are the blocks of the crossings. -/
theorem flatMap_blocks (B : X → List X) (U : List (ℤ × List X)) :
    (U.map fun a => (a.1, a.2.flatMap B)).flatMap Prod.snd = (U.flatMap Prod.snd).flatMap B := by
  rw [List.flatMap_map, List.flatMap_assoc]

section Signs

/-- The sign of a crossing: `1` when the exponent `n` of the antipode is even, `-1` when it is
odd. -/
def crossingSign (n : ℤ) : ℤ :=
  if Even n then 1 else -1

/-- The sum of `s x`, with the signs of the crossings, over a list of crossings. -/
def signedSum (n s : X → ℤ) (l : List X) : ℤ :=
  (l.map fun x => crossingSign (n x) * s x).sum

/-- The signed sum over a list with one more crossing. -/
theorem signedSum_cons (n s : X → ℤ) (x : X) (l : List X) :
    signedSum n s (x :: l) = crossingSign (n x) * s x + signedSum n s l :=
  rfl

end Signs

section Copies

variable [DecidableEq X]

/-- The crossings of a list, with the copy `s x` next to each crossing `x` of `c`: after it for an
even exponent of the antipode, before it for an odd one. -/
def withCopies (c : List X) (s : X → X) (n : X → ℤ) (l : List X) : List X :=
  l.flatMap fun x => if x ∈ c then (if Even (n x) then [x, s x] else [s x, x]) else [x]

/-- The copies stand beside the crossings of the list. -/
theorem withCopies_perm (c : List X) (s : X → X) (n : X → ℤ) (l : List X) :
    (withCopies c s n l).Perm (l ++ (l.filter (· ∈ c)).map s) := by
  induction l with
  | nil => exact .refl _
  | cons x l ih =>
    change ((if x ∈ c then (if Even (n x) then [x, s x] else [s x, x]) else [x]) ++
      withCopies c s n l).Perm _
    by_cases hx : x ∈ c
    · have h : (if x ∈ c then (if Even (n x) then [x, s x] else [s x, x]) else [x]).Perm
          [x, s x] := by
        rw [if_pos hx]
        split_ifs
        · exact .refl _
        · exact .swap _ _ _
      refine (h.append_right _).trans ?_
      rw [List.filter_cons_of_pos (by simpa using hx)]
      exact ((ih.cons (s x)).trans List.perm_middle.symm).cons x
    · rw [if_neg hx, List.filter_cons_of_neg (by simpa using hx)]
      exact ih.cons x

/-- With the copies of the crossings `c` on the one side, a list has the crossings of another one if
and only if it has them without the copies. -/
theorem perm_withCopies_iff {c r V : List X} {s : X → X} (n : X → ℤ)
    (hn : (c ++ (c.map s ++ r)).Nodup) :
    (c ++ (c.map s ++ r)).Perm (withCopies c s n V) ↔ (c ++ r).Perm V := by
  have h := withCopies_perm c s n V
  have hc : (c ++ (c.map s ++ r)).Perm ((c ++ r) ++ c.map s) := by
    rw [List.append_assoc]
    exact List.perm_append_comm.append_left c
  have key : V.Nodup → (∀ x ∈ c, x ∈ V) → (V.filter (· ∈ c)).Perm c := fun hV hx =>
    (List.perm_ext_iff_of_nodup (hV.filter _) hn.of_append_left).2 fun x => by
      simpa using hx x
  constructor
  · intro h'
    have hV : (V ++ (V.filter (· ∈ c)).map s).Nodup := (h'.trans h).nodup_iff.1 hn
    have hx : ∀ x ∈ c, x ∈ V := fun x hx => by
      have hx' : x ∈ V ++ (V.filter (· ∈ c)).map s :=
        (h'.trans h).subset (List.mem_append_left _ hx)
      refine (List.mem_append.1 hx').resolve_right fun hx'' => ?_
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx''
      have hz' : z ∈ c := by simpa using (List.mem_filter.1 hz).2
      exact List.disjoint_of_nodup_append hn hx (List.mem_append_left _ (List.mem_map_of_mem hz'))
    have h₁ := key hV.of_append_left hx
    exact (List.perm_append_right_iff (c.map s)).1
      (hc.symm.trans (h'.trans (h.trans ((h₁.map s).append_left V))))
  · intro h'
    have hV : V.Nodup := h'.nodup_iff.1 (hc.nodup_iff.1 hn).of_append_left
    have h₁ := key hV fun x hx => h'.subset (List.mem_append_left _ hx)
    exact hc.trans ((h'.append_right _).trans (((h₁.map s).symm.append_left V).trans h.symm))

omit [DecidableEq X] in
/-- Every crossing followed by its copy. -/
theorem perm_pairs (s : X → X) (c : List X) :
    (c ++ c.map s).Perm (c.flatMap fun x => [x, s x]) := by
  induction c with
  | nil => exact .refl _
  | cons x c ih => exact (List.perm_middle.trans (ih.cons (s x))).cons x

/-- The crossings with the copies. -/
theorem mem_withCopies {c l : List X} {s : X → X} {n : X → ℤ} {y : X} :
    y ∈ withCopies c s n l ↔ y ∈ l ∨ ∃ x ∈ l, x ∈ c ∧ s x = y := by
  rw [(withCopies_perm _ _ _ _).mem_iff, List.mem_append, List.mem_map]
  simp [and_assoc]

end Copies

end FurtherProofs.KuperbergFramed
