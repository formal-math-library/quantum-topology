/-
A square between two alpha lines with a bigon beyond the second one.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Distance
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Turn

/-!
# Gates

A gate is an unmarked square that joins two alpha lines, with a marked face beyond its edge on the
first line and an unmarked bigon beyond that on the second one.  There the first line can be slid
over the second one.

## Main definitions

* `FurtherProofs.BorderedSlides.gate`: the darts of the square and of the bigon.
* `FurtherProofs.BorderedSlides.HasTip`: the shape of a gate.
* `FurtherProofs.BorderedSlides.IsPocket`: the same off the marked faces.
* `FurtherProofs.BorderedSlides.IsGate`: the gates.
* `FurtherProofs.BorderedSlides.IsPocket.lines`: the map in which the two faces are marked.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap Sutured.Nice

namespace FurtherProofs.BorderedSlides

/-- The darts of the square of `t` and of the face beyond its other alpha edge. -/
def gate (M : SquareMap) (t : M.Dart) : Set M.Dart :=
  {t, M.sA t, M.sB t, M.sA (M.sB t), M.fA (M.sB t), M.sA (M.fA (M.sB t))}

/-- A union of alpha lines that only free beta lines cross. -/
structure IsFreeLine (L : LineMap) (c : Set L.toMap.Dart) : Prop where
  /-- It goes on along an edge. -/
  sA_mem : ∀ {x}, L.toMap.sA x ∈ c ↔ x ∈ c
  /-- It has two sides. -/
  fA_mem : ∀ {x}, L.toMap.fA x ∈ c ↔ x ∈ c
  /-- It goes on at a crossing. -/
  fB_mem : ∀ {x}, L.toMap.fB x ∈ c ↔ x ∈ c
  /-- It crosses free lines only. -/
  free : ∀ {x}, x ∈ c → ¬ L.fixedB x

/-- The face of `t` is a square, and the face beyond its other alpha edge is a bigon. -/
structure HasTip (M : SquareMap) (t : M.Dart) : Prop where
  /-- The face of `t` is a square. -/
  square : M.sB (M.sA t) = M.sA (M.sB t)
  /-- The face beyond its other alpha edge is a bigon. -/
  tip : M.sB (M.fA (M.sB t)) = M.sA (M.fA (M.sB t))
  /-- That edge has two ends. -/
  fB_ne : M.fB (M.sB t) ≠ M.sA (M.sB t)

/-- An unmarked square between two alpha lines, with an unmarked bigon beyond one of them. -/
structure IsPocket (L : LineMap) (t : L.toMap.Dart) : Prop extends HasTip L.toMap t where
  /-- The square is unmarked. -/
  not_marked : ¬ L.toMap.marked t
  /-- The bigon is unmarked. -/
  not_marked_tip : ¬ L.toMap.marked (L.toMap.fA (L.toMap.sB t))
  /-- The other alpha edge is on another line. -/
  exists_line : ∃ c, IsFreeLine L c ∧ L.toMap.sB t ∈ c ∧ t ∉ c

/-- An unmarked square between two alpha lines, with a marked face beyond the edge of `t` and an
unmarked bigon beyond the other one. -/
structure IsGate (L : LineMap) (t : L.toMap.Dart) : Prop extends IsPocket L t where
  /-- The face beyond the edge of `t` is marked. -/
  marked : L.toMap.marked (L.toMap.fA t)

variable {L : LineMap} {t : L.toMap.Dart}

/-- The darts of a gate are closed along alpha edges. -/
theorem sA_mem_gate {M : SquareMap} {t x : M.Dart} : M.sA x ∈ gate M t ↔ x ∈ gate M t := by
  suffices key : ∀ {x}, x ∈ gate M t → M.sA x ∈ gate M t from ⟨fun h => by simpa using key h, key⟩
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [gate]

namespace HasTip

variable {M : SquareMap} {t x y : M.Dart} (hg : HasTip M t)
include hg

/-- The darts of a gate are closed along beta edges. -/
theorem sB_mem_gate : M.sB x ∈ gate M t ↔ x ∈ gate M t := by
  suffices key : ∀ {x}, x ∈ gate M t → M.sB x ∈ gate M t from ⟨fun h => by simpa using key h, key⟩
  have h1 := congrArg M.sB hg.square
  have h2 := congrArg M.sB hg.tip
  rw [M.sB_sB] at h1 h2
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
  · simp [gate]
  · simp [gate, hg.square]
  · simp [gate]
  · simp [gate, ← h1]
  · simp [gate, hg.tip]
  · simp [gate, ← h2]

/-- A gate is a union of faces. -/
theorem mem_gate_iff (h : M.SameFace x y) : x ∈ gate M t ↔ y ∈ gate M t := by
  induction h with
  | refl => rfl
  | tail _ s ih =>
    rcases s with rfl | rfl
    exacts [ih.trans sA_mem_gate.symm, ih.trans hg.sB_mem_gate.symm]

end HasTip

namespace IsPocket

variable (hg : IsPocket L t)
include hg

/-- The faces of a gate are unmarked. -/
theorem not_marked_of_mem {x : L.toMap.Dart} (hx : x ∈ gate L.toMap t) : ¬ L.toMap.marked x := by
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [hg.not_marked, hg.not_marked_tip]

/-- The map in which the gate is marked and its beta edges are fixed. -/
@[reducible]
def lines : LineMap where
  toMap :=
    { L.toMap with
      marked := fun x => L.toMap.marked x ∨ x ∈ gate L.toMap t
      marked_sA := fun x => or_congr (L.toMap.marked_sA x) sA_mem_gate
      marked_sB := fun x => or_congr (L.toMap.marked_sB x) hg.sB_mem_gate }
  fixedA := L.fixedA
  fixedB x := L.fixedB x ∨ x ∈ gate L.toMap t ∨ L.toMap.fB x ∈ gate L.toMap t

/-- In this map the two sides of a beta edge are fixed together. -/
theorem fixedB_fB (hB : ∀ x, L.fixedB (L.toMap.fB x) ↔ L.fixedB x) (x : L.toMap.Dart) :
    hg.lines.fixedB (L.toMap.fB x) ↔ hg.lines.fixedB x := by
  refine or_congr (hB x) ?_
  rw [L.toMap.fB_fB, or_comm]

end IsPocket

/-- Beyond an alpha edge of a gate there is a marked face or the gate again. -/
theorem IsGate.marked_or_mem (hg : IsGate L t) {x : L.toMap.Dart}
    (hx : L.toMap.fA x ∈ gate L.toMap t) : L.toMap.marked x ∨ x ∈ gate L.toMap t := by
  obtain ⟨y, rfl⟩ : ∃ y, L.toMap.fA y = x := ⟨_, L.toMap.fA_fA x⟩
  rw [L.toMap.fA_fA] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl hg.marked
  · refine .inl ?_
    rw [← L.toMap.sA_fA]
    simpa using hg.marked
  all_goals
    right
    simp [gate, ← L.toMap.sA_fA]

end FurtherProofs.BorderedSlides
