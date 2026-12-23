/-
The pairing of the sides of the triangles of a combinatorial triangulation is an involution.
-/
import Canon.Topology.Surface.MarkedSurface.Triangulation

/-!
# The pairing of sides

In a combinatorial triangulation at most two sides of triangles lie on one edge.  So the side that
`CombinatorialTriangulation.dualPairing` assigns to a side determines this side in turn.
-/

namespace Published2.Triangulation

variable (Δ : CombinatorialTriangulation)

/-- At most two sides lie on one edge. -/
theorem eq_or_eq_of_side_eq {p q r : Δ.Face × Fin 3} (hq : Δ.side q.1 q.2 = Δ.side p.1 p.2)
    (hr : Δ.side r.1 r.2 = Δ.side p.1 p.2) : p = q ∨ p = r ∨ q = r := by
  classical
  by_contra! h
  let g : Fin 3 → {s : Δ.Face × Fin 3 // Δ.side s.1 s.2 = Δ.side p.1 p.2} :=
    ![⟨p, rfl⟩, ⟨q, hq⟩, ⟨r, hr⟩]
  have hg : Function.Injective g := by
    intro i j hij
    have := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp_all [g, eq_comm]
  have h₃ := Nat.card_le_card_of_injective g hg
  have := Δ.card_side (Δ.side p.1 p.2)
  rw [Nat.card_fin] at h₃
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  omega

/-- A side and its partner lie on the same edge. -/
theorem side_dualPairing (p : Δ.Face × Fin 3) :
    Δ.side (Δ.dualPairing p).1 (Δ.dualPairing p).2 = Δ.side p.1 p.2 := by
  unfold CombinatorialTriangulation.dualPairing
  split_ifs with h
  · exact h.choose_spec.2
  · rfl

/-- The partner of a side is any other side on the same edge. -/
theorem dualPairing_eq {p q : Δ.Face × Fin 3} (h : q ≠ p) (hq : Δ.side q.1 q.2 = Δ.side p.1 p.2) :
    Δ.dualPairing p = q := by
  have hp : ∃ q, q ≠ p ∧ Δ.side q.1 q.2 = Δ.side p.1 p.2 := ⟨q, h, hq⟩
  have e : Δ.dualPairing p = hp.choose := dif_pos hp
  obtain h' | h' | h' := eq_or_eq_of_side_eq Δ hq hp.choose_spec.2
  · exact absurd h'.symm h
  · exact absurd h'.symm hp.choose_spec.1
  · rw [e, h']

/-- The pairing of the sides is an involution. -/
theorem dualPairing_involutive : Function.Involutive Δ.dualPairing := by
  intro p
  by_cases h : Δ.dualPairing p = p
  · rw [h, h]
  · exact dualPairing_eq Δ (Ne.symm h) (side_dualPairing Δ p).symm

end Published2.Triangulation
