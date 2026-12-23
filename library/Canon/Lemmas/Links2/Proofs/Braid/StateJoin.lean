/-
The smoothings of a partially closed braid word: the notion of the proofs and the official circles.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.CodeBridge

/-!
# The circles of the smoothings of a closed braid word

The proofs close all but the first `n` strands of a braid word `w`, smooth every letter, those in a
set `R` by a cup and a cap, and join the points between the letters along the segments of the
picture: `Grid.BraidGrid.StateJoin w n R`.  When no strand is cut, `n = 0`, the classes of joined
points are the circles of a state of the official diagram `Braid.closureDiagram w` of the closed
braid.

## Main results

* `Published2.Links.StateJoin.exists_circleEquiv`: the classes are the official circles.
* `Published2.Links.StateJoin.stateJoin_zero_iff`: what is left out when strands are cut.
-/

open Grid.BraidGrid Relation FloerLinks.GrigsbyNi.Braided

namespace Published2.Links.StateJoin

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) (R : Fin w.length → Bool)

/-- The state of the closed braid diagram that smooths the letters in `R` by a cup and a cap: it has
the value `true` at a letter `(i, b)` when `b` says whether the letter lies in `R`. -/
def state : (Braid.closureDiagram w).State :=
  fun t => (w.get t).2 == R t

/-- **The classes of joined points are the official circles.**  For every braid word `w` and every
set `R` of its letters, the classes of the points between the letters under the relation generated
by `Grid.BraidGrid.StateJoin w 0 R` correspond to the circles `Diagram.PD.Circle` of the state of
`Braid.closureDiagram w` that smooths the letters in `R` by a cup and a cap: the class of a point to
the circle through the arc at this point. -/
theorem exists_circleEquiv :
    ∃ e : Quotient (EqvGen.setoid (StateJoin w 0 R)) ≃ (Braid.closureDiagram w).Circle (state w R),
      ∀ x, e (Quotient.mk _ x) =
        (Braid.closureDiagram w).circleOf (state w R) (Braid.arcAt w x.2 x.1.val) := by
  have hR : (fun t => !smoothingChoice w w rfl (state w R) t) = R := funext fun t => by
    change (!((w.get t).2 != ((w.get t).2 == R t))) = R t
    cases (w.get t).2 <;> cases R t <;> rfl
  have h : ∀ x y, EqvGen (StateJoin w 0 R) x y ↔
      pointCircle w (state w R) x = pointCircle w (state w R) y := fun x y => by
    obtain ⟨a, rfl⟩ := colPoint_surjective x
    obtain ⟨c, rfl⟩ := colPoint_surjective y
    rw [pointCircle_colPoint, pointCircle_colPoint,
      circleOf_colArc_eq_iff w rfl (fun _ => rfl) (state w R) a c, hR]
  refine ⟨Equiv.ofBijective (Quotient.lift (pointCircle w (state w R)) fun x y => (h x y).1)
    ⟨?_, fun C => ?_⟩, fun x => rfl⟩
  · rintro ⟨x⟩ ⟨y⟩ hxy
    exact Quotient.sound ((h x y).2 hxy)
  · obtain ⟨e, rfl⟩ := (Braid.closureDiagram w).circleOf_surjective (state w R) C
    obtain ⟨i, rfl⟩ := colArc_surjective w w rfl e
    exact ⟨Quotient.mk _ (colPoint w i), pointCircle_colPoint w (state w R) i⟩

/-- When the first `n` strands are cut, the closing arcs of these strands are left out and nothing
else is changed. -/
theorem stateJoin_zero_iff (n : ℕ) (x y : Fin (w.length + 1) × Fin m) :
    StateJoin w 0 R x y ↔
      StateJoin w n R x y ∨ ∃ k : Fin m, (k : ℕ) < n ∧ x = (0, k) ∧ y = (Fin.last w.length, k) := by
  constructor
  · rintro (⟨t, k, h⟩ | ⟨t, h⟩ | ⟨t, h⟩ | ⟨k, -⟩)
    · exact .inl (.vertical t k h)
    · exact .inl (.lower t h)
    · exact .inl (.upper t h)
    · rcases lt_or_ge (k : ℕ) n with hk | hk
      · exact .inr ⟨k, hk, rfl, rfl⟩
      · exact .inl (.closing k hk)
  · rintro ((⟨t, k, h⟩ | ⟨t, h⟩ | ⟨t, h⟩ | ⟨k, -⟩) | ⟨k, -, rfl, rfl⟩)
    · exact .vertical t k h
    · exact .lower t h
    · exact .upper t h
    · exact .closing k (Nat.zero_le _)
    · exact .closing k (Nat.zero_le _)

end Published2.Links.StateJoin
