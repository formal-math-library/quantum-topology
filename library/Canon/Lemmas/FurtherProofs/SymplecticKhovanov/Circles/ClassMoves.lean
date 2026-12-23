/-
Relations between small arcs and half twists of classes of graded submanifolds.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.ClassRelations

/-!
# Relations between small arcs and half twists

Small arcs and half twists act on graded submanifolds up to isotopy.  These are the relations
between them that hold for all classes, and those for their Floer cohomology.

## Main results

* `SeidelSmith.cupClass_succ`: a small arc passes a point.
* `SeidelSmith.rankClass_twistClass`, `SeidelSmith.rankClass_cupClass`: the ranks.
* `SeidelSmith.dottedClass_turn_snd`: half twists of small arcs in the second class.
-/

open Braid EmbeddedKahler Function Set SymplecticKhovanov

noncomputable section

namespace SeidelSmith

variable {n i j : ℕ} {b c : Bool} {X Y : Quotient isotopy}

theorem sizeClass_cupClass (i : ℕ) (X : Quotient isotopy) :
    sizeClass (cupClass i X) = sizeClass X + 1 := by
  obtain ⟨n, hn, A, rfl⟩ := exists_toClass_eq X
  rfl

theorem sizeClass_twistClass (j : ℕ) (b : Bool) (X : Quotient isotopy) :
    sizeClass (twistClass j b X) = sizeClass X := by
  obtain ⟨n, hn, A, rfl⟩ := exists_toClass_eq X
  rfl

/-- Half twists in both directions cancel. -/
theorem twistClass_not : twistClass j (!b) (twistClass j b X) = X := by
  obtain ⟨n, hn, A, rfl⟩ := exists_toClass_eq X
  obtain ⟨B, hB⟩ := exists_carries hn (halfTwist n j b) A
  rw [twistClass_toClass hn hB]
  exact twistClass_toClass hn (halfTwist_not n j b ▸ hB.inv)

/-- Half twists of points that are far apart commute. -/
theorem twistClass_comm (h : i + 2 ≤ j) :
    twistClass i b (twistClass j c X) = twistClass j c (twistClass i b X) := by
  obtain ⟨n, hn, A, rfl⟩ := exists_toClass_eq X
  obtain ⟨B, hB⟩ := exists_carries hn (halfTwist n j c) A
  obtain ⟨C, hC⟩ := exists_carries hn (halfTwist n i b) B
  obtain ⟨B', hB'⟩ := exists_carries hn (halfTwist n i b) A
  rw [twistClass_toClass hn hB, twistClass_toClass hn hC, twistClass_toClass hn hB']
  refine (twistClass_toClass hn ?_).symm
  have h1 := hB'.inv.mul (hB.mul hC)
  rwa [halfTwist_comm h, mul_inv_cancel_right] at h1

/-- **Half twists on the left** of a small arc. -/
theorem cupClass_twistClass_left (h : j + 2 ≤ i) (hi : i ≤ 2 * sizeClass X) :
    cupClass i (twistClass j b X) = twistClass j b (cupClass i X) := by
  obtain ⟨n, hn, A, rfl⟩ := exists_toClass_eq X
  change i ≤ 2 * n at hi
  obtain ⟨B, hB⟩ := exists_carries hn (halfTwist n j b) A
  obtain ⟨L, hL⟩ := exists_isArc hn hi A
  obtain ⟨M, hM⟩ := exists_isArc hn hi B
  rw [twistClass_toClass hn hB, cupClass_toClass hn hi hL, cupClass_toClass hn hi hM]
  refine (twistClass_toClass (by omega) ?_).symm
  rw [halfTwist_of_lt (by omega)] at hB ⊢
  exact hL.carries_left hn hi hM ⟨j, by omega⟩ h b hB

/-- **Half twists on the right** of a small arc. -/
theorem cupClass_twistClass_right (h : i ≤ j) (hj : j + 2 ≤ 2 * sizeClass X) :
    cupClass i (twistClass j b X) = twistClass (j + 2) b (cupClass i X) := by
  obtain ⟨n, hn, A, rfl⟩ := exists_toClass_eq X
  change j + 2 ≤ 2 * n at hj
  have hi : i ≤ 2 * n := by omega
  obtain ⟨B, hB⟩ := exists_carries hn (halfTwist n j b) A
  obtain ⟨L, hL⟩ := exists_isArc hn hi A
  obtain ⟨M, hM⟩ := exists_isArc hn hi B
  rw [twistClass_toClass hn hB, cupClass_toClass hn hi hL, cupClass_toClass hn hi hM]
  refine (twistClass_toClass (by omega) ?_).symm
  rw [halfTwist_of_lt (by omega)] at hB ⊢
  exact hL.carries_right hn hi hM ⟨j, by omega⟩ h b hB

/-- **A small arc passes a point.** -/
theorem cupClass_succ (b : Bool) (hi : i < 2 * sizeClass X) :
    cupClass (i + 1) X = twistClass i b (twistClass (i + 1) b (cupClass i X)) := by
  obtain ⟨n, hn, A, rfl⟩ := exists_toClass_eq X
  change i < 2 * n at hi
  obtain ⟨L, hL⟩ := exists_isArc hn hi.le A
  obtain ⟨M, hM⟩ := exists_isArc hn (show i + 1 ≤ 2 * n by omega) A
  have hm : 1 ≤ n + 1 := by omega
  obtain ⟨B, hB⟩ := exists_carries hm (halfTwist (n + 1) (i + 1) b) L
  rw [cupClass_toClass hn hi.le hL, cupClass_toClass hn (by omega) hM, twistClass_toClass hm hB]
  refine (twistClass_toClass hm ?_).symm
  have h1 := hB.inv.mul (hL.carries_pass hn hi hM b)
  rw [halfTwist_of_lt (by omega)] at h1 ⊢
  convert h1 using 1
  rw [eq_mul_inv_iff_mul_eq, ← map_mul]
  rfl

/-- **Half twists** of both classes keep the ranks. -/
theorem rankClass_twistClass (F : Type) [Field F] (hs : sizeClass X = sizeClass Y) :
    rankClass F (twistClass j b X) (twistClass j b Y) = rankClass F X Y := by
  obtain ⟨n, hn, A, rfl⟩ := exists_toClass_eq X
  obtain ⟨m, hm, B, rfl⟩ := exists_toClass_eq Y
  obtain rfl : n = m := hs
  obtain ⟨A', hA⟩ := exists_carries hn (halfTwist n j b) A
  obtain ⟨B', hB⟩ := exists_carries hn (halfTwist n j b) B
  rw [twistClass_toClass hn hA, twistClass_toClass hn hB]
  refine SameFloer.rankClass_eq hn hn ?_
  rw [sub_self]
  exact sameFloer_of_carries F hn hA hB

/-- **A snake** keeps the ranks. -/
theorem rankClass_cupClass (F : Type) [Field F] (hs : sizeClass X = sizeClass Y)
    (hi : i < 2 * sizeClass X) :
    rankClass F (cupClass i X) (cupClass (i + 1) Y) = rankClass F X Y := by
  obtain ⟨n, hn, A, rfl⟩ := exists_toClass_eq X
  obtain ⟨m, hm, B, rfl⟩ := exists_toClass_eq Y
  obtain rfl : n = m := hs
  change i < 2 * n at hi
  obtain ⟨L, hL⟩ := exists_isArc hn hi.le A
  obtain ⟨M, hM⟩ := exists_isArc hn (show i + 1 ≤ 2 * n by omega) B
  rw [cupClass_toClass hn hi.le hL, cupClass_toClass hn (by omega) hM]
  refine SameFloer.rankClass_eq hn (by omega) ?_
  rw [Nat.cast_succ, add_sub_cancel_left]
  exact sameFloer_snake_symm F hi hL hM

attribute [local instance] DottedSpace.addCommGroup DottedSpace.module in
/-- **The half twist of the two points of a small arc** of the second class moves the degree. -/
theorem dottedClass_turn_snd (F : Type) [Field F] (hs : sizeClass Y = sizeClass X + 1)
    (hi : i ≤ 2 * sizeClass X) :
    (dottedClass F Y (twistClass i b (cupClass i X))).IsSame (dottedClass F Y (cupClass i X))
      (if b then 1 else -1) := by
  obtain ⟨n, hn, A, rfl⟩ := exists_toClass_eq X
  obtain ⟨m, hm, B, rfl⟩ := exists_toClass_eq Y
  obtain rfl : m = n + 1 := hs
  obtain ⟨L, hL⟩ := exists_isArc hn hi A
  rw [cupClass_toClass hn hi hL, twistClass_toClass _ (hL.carries_halfTwist hn hi b)]
  generalize hs : (if b then (-1 : ℤ) else 1) = s
  have h1 : (B.shift (-s)).shift s = B := by simp [GradedSubmanifold.shift]
  have h2 : MovesMarks (F := F) (id : (Fin (2 * (n + 1)) → Matrix (Fin 2) (Fin 2) ℂ) → _) id 1 :=
    ⟨fun k => ⟨k.2, .inl ⟨fun _ => rfl, rfl⟩⟩, fun _ h => h⟩
  have h3 := ((sameMarked_shift hm (B.shift (-s)) L s).isSame_dottedClass hm hm h2).trans
    ((dottedClass_shift hm B L (-s)).relabel id 1)
  rw [h1] at h3
  have h4 : (dottedClass F (B.toClass hm) (L.toClass hm)).relabel id 1 =
      dottedClass F (B.toClass hm) (L.toClass hm) := by
    simp [DottedSpace.relabel]
  rw [h4] at h3
  convert h3 using 1
  rw [← hs]
  cases b <;> simp

end SeidelSmith
