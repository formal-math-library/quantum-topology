import Canon.Lemmas.FurtherProofs.HTriangulationLimit.Tables

/-!
# A pinched triangulation with the knot `5₂`

An ordered triangulation by 15 tetrahedra that is pinched at the tetrahedra `2` and `3`.  The edge
`01` of both belongs to the edge with the number `0`, which is the knot.

## Main definitions

* `FurtherProofs.HTriangulationLimit.fiveTwo`: the triangulation.

## Main results

* `FurtherProofs.HTriangulationLimit.exists_isPinched_fiveTwo`: it is pinched.
* `FurtherProofs.HTriangulationLimit.exists_angleWeight_fiveTwo`: some angles that may be zero
  give the weight `0` to the knot and `2π` to the other edges.
-/

noncomputable section

open QuantisationTheory.FiveTwo QuantumTeichmuller TuraevViro
open scoped Real

namespace FurtherProofs.HTriangulationLimit

/-- The side of a tetrahedron to which a side is glued. -/
def fiveTwoPartner : Fin 15 → Fin 4 → Fin 15 × Fin 4 :=
  ![![(3, 2), (1, 1), (2, 3), (1, 3)], ![(2, 2), (0, 1), (3, 3), (0, 3)],
    ![(5, 2), (4, 0), (1, 0), (0, 2)], ![(5, 1), (6, 1), (0, 0), (1, 2)],
    ![(2, 1), (9, 2), (8, 0), (7, 0)], ![(9, 0), (3, 0), (2, 0), (7, 3)],
    ![(9, 1), (3, 1), (10, 0), (14, 0)], ![(4, 3), (14, 2), (11, 2), (5, 3)],
    ![(4, 2), (13, 3), (10, 1), (9, 3)], ![(5, 0), (6, 0), (4, 1), (8, 3)],
    ![(6, 2), (8, 2), (12, 2), (11, 0)], ![(10, 3), (13, 1), (7, 2), (12, 1)],
    ![(12, 3), (11, 3), (10, 2), (12, 0)], ![(14, 3), (11, 1), (14, 1), (8, 1)],
    ![(6, 3), (13, 2), (7, 1), (13, 0)]]

/-- **The triangulation.** -/
def fiveTwo : OrderedTriangulation where
  Tet := Fin 15
  sign := ![1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1]
  partner s := fiveTwoPartner s.1 s.2
  partner_involutive := by unfold Function.Involutive; decide +kernel
  sign_partner := by decide +kernel

/-- Every side is glued to another one. -/
theorem isClosed_fiveTwo : fiveTwo.IsClosed := by
  show ∀ s : Fin 15 × Fin 4, fiveTwoPartner s.1 s.2 ≠ s
  decide +kernel

/-- The numbers of the faces. -/
def fiveTwoFace : Fin 15 → Fin 4 → Fin 30 :=
  ![![0, 1, 2, 3], ![4, 1, 5, 3], ![6, 7, 4, 2], ![8, 9, 0, 5], ![7, 10, 11, 12], ![13, 8, 6, 14],
    ![15, 9, 16, 17], ![12, 18, 19, 14], ![11, 20, 21, 22], ![13, 15, 10, 22], ![16, 21, 23, 24],
    ![24, 25, 19, 26], ![27, 26, 23, 27], ![28, 25, 29, 20], ![17, 29, 18, 28]]

/-- The numbers of the edges. -/
def fiveTwoEdge : Fin 15 → Fin 6 → Fin 16 :=
  ![![0, 1, 2, 0, 3, 4], ![0, 1, 2, 0, 5, 4], ![0, 2, 5, 3, 4, 6], ![0, 2, 3, 5, 4, 7],
    ![8, 9, 10, 2, 5, 6], ![3, 5, 4, 8, 6, 7], ![11, 2, 3, 12, 10, 7], ![3, 5, 13, 8, 9, 2],
    ![9, 12, 14, 8, 10, 5], ![9, 12, 10, 8, 6, 7], ![15, 9, 14, 11, 3, 10], ![3, 14, 13, 15, 9, 11],
    ![15, 3, 14, 15, 3, 15], ![12, 14, 13, 5, 12, 11], ![5, 12, 13, 11, 2, 12]]

/-- The edges of the triangulation are numbered by the table. -/
theorem exists_edgeEquiv_fiveTwo : ∃ E : Fin 16 ≃ fiveTwo.Edge,
    ∀ (k : Fin 15) q, fiveTwo.edge k (tetEdge q) = E (fiveTwoEdge k q) :=
  exists_edgeEquiv (X := fiveTwo) (Equiv.refl (Fin 15)) (P := fiveTwoPartner)
    (fun _ _ => rfl) (by decide +kernel) fiveTwoEdge (by decide +kernel)
    ![(0, 0), (0, 1), (0, 2), (0, 4), (0, 5), (1, 4), (2, 5), (3, 5), (4, 0), (4, 1), (4, 2),
      (6, 0), (6, 3), (7, 2), (8, 2), (10, 0)]
    (fun x => (![![(0, 0), (0, 1), (0, 2), (1, 3), (0, 4), (0, 5)],
        ![(0, 0), (0, 1), (0, 2), (2, 0), (1, 4), (0, 5)],
        ![(0, 0), (0, 2), (1, 4), (0, 4), (1, 5), (2, 5)],
        ![(1, 0), (1, 2), (0, 4), (1, 4), (0, 5), (3, 5)],
        ![(4, 0), (4, 1), (4, 2), (2, 1), (2, 2), (2, 5)],
        ![(2, 3), (3, 3), (3, 4), (7, 3), (2, 5), (3, 5)],
        ![(6, 0), (3, 1), (3, 2), (6, 3), (9, 2), (3, 5)],
        ![(5, 0), (5, 1), (7, 2), (4, 0), (4, 1), (4, 3)],
        ![(9, 0), (9, 1), (8, 2), (4, 0), (4, 2), (4, 4)],
        ![(4, 1), (6, 3), (4, 2), (8, 3), (5, 4), (5, 5)],
        ![(10, 0), (8, 0), (8, 2), (6, 0), (6, 2), (8, 4)],
        ![(7, 0), (13, 1), (7, 2), (10, 0), (7, 4), (10, 3)],
        ![(10, 0), (12, 4), (10, 2), (12, 0), (10, 4), (11, 3)],
        ![(8, 1), (8, 2), (14, 2), (8, 5), (14, 5), (14, 3)],
        ![(7, 1), (13, 4), (7, 2), (6, 0), (6, 1), (6, 3)]] :
        Fin 15 → Fin 6 → Fin 15 × Fin 6) x.1 x.2)
    (fun x => (![![0, 0, 0, 3, 0, 0], ![1, 1, 1, 2, 0, 1], ![1, 1, 1, 1, 2, 0], ![2, 2, 1, 1, 1, 0],
        ![0, 0, 0, 2, 2, 1], ![2, 2, 2, 2, 1, 1], ![0, 3, 2, 0, 2, 1], ![3, 3, 0, 1, 1, 3],
        ![2, 2, 0, 1, 1, 3], ![1, 1, 1, 2, 2, 2], ![0, 3, 1, 1, 3, 2], ![4, 2, 1, 1, 2, 2],
        ![1, 5, 2, 2, 4, 2], ![3, 1, 2, 4, 2, 2], ![4, 3, 1, 1, 4, 1]] :
        Fin 15 → Fin 6 → ℕ) x.1 x.2)
    (by decide +kernel) (by unfold TableStep; decide +kernel)

/-- **The triangulation is pinched.** -/
theorem exists_isPinched_fiveTwo : ∃ w, IsPinched fiveTwo (2 : Fin 15) (3 : Fin 15) w := by
  obtain ⟨e, he⟩ := exists_faceEquiv (X := fiveTwo) (.refl (Fin 15)) (P := fiveTwoPartner)
    (fun _ _ => rfl) fiveTwoFace (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨_, isPinched_of_table (τ := .refl (Fin 15)) he isClosed_fiveTwo (c := 2) (c' := 3)
    (by decide) (by decide +kernel)
    (surjective_formValue ![2, 5, 4, 0, 11, 6, 9, 12, 20, 10, 21, 24, 26, 28, 17]
      ![0, 0, 1, 1, 1, 2, 2, 0, 0, 2, 1, 0, 0, 0, 0] (by unfold formValue; decide +kernel))
    (v := fun f => if f = 8 ∨ f = 9 ∨ f = 13 ∨ f = 15 then 1 else 0) (p := Pi.single 22 1)
    (q := fun f => if f = 0 ∨ f = 4 then -1 else
      if f = 2 ∨ f = 5 ∨ f = 6 ∨ f = 8 ∨ f = 22 then 1 else 0)
    (fun h => by simpa using congrFun h 8) (by unfold formValue; decide +kernel)
    (fun y h1 h2 => ⟨y 8, ?_⟩) (fun y h1 => ?_) (by unfold formValue; decide +kernel)
    (by unfold formValue; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩
  · simp [formValue, fiveTwoFace, Fin.forall_fin_succ] at h1 h2
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := h1
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := h2
    intro f
    fin_cases f <;> simp <;> linarith
  · simp [formValue, fiveTwoFace, Fin.forall_fin_succ] at h1
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := h1
    simp [fiveTwoFace]
    linarith

open Classical in
/-- **The limit.**  Some angles, two of them zero at the pinched tetrahedra, give the weight `0` to
the knot and `2π` to the other edges. -/
theorem exists_angleWeight_fiveTwo : ∃ a : fiveTwo.Tet → Fin 3 → ℝ,
    (∀ t j, 0 ≤ a t j) ∧ (∀ t, ∑ j, a t j = π) ∧ a (2 : Fin 15) 0 = 0 ∧ a (3 : Fin 15) 0 = 0 ∧
      angleWeight a = Function.update (fun _ : fiveTwo.Edge => 2 * π)
        (fiveTwo.edge (0 : Fin 15) (tetEdge 0)) 0 := by
  obtain ⟨E, hE⟩ := exists_edgeEquiv_fiveTwo
  let N : Fin 15 → Fin 3 → ℕ :=
    ![![0, 2, 0], ![0, 2, 0], ![0, 2, 0], ![0, 2, 0], ![2, 0, 0], ![0, 2, 0], ![2, 0, 0],
      ![0, 0, 2], ![0, 2, 0], ![2, 0, 0], ![2, 0, 0], ![0, 2, 0], ![1, 1, 0], ![0, 2, 0],
      ![0, 0, 2]]
  refine ⟨_, fun t j => by positivity, fun t => ?_, ?_, ?_, (angleWeight_of_table
    (τ := Equiv.refl (Fin 15)) hE N 0 (by decide +kernel)).trans (by rw [hE]; rfl)⟩
  · have h : ∀ k, ∑ j, N k j = 2 := by decide +kernel
    rw [← Finset.sum_mul, ← Nat.cast_sum, h]
    push_cast
    ring
  · exact mul_eq_zero_of_left (Nat.cast_eq_zero.2 rfl) _
  · exact mul_eq_zero_of_left (Nat.cast_eq_zero.2 rfl) _

end FurtherProofs.HTriangulationLimit

end
