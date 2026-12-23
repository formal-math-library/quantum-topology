import Canon.Lemmas.FurtherProofs.HTriangulationLimit.Tables

/-!
# A pinched triangulation with the figure-eight knot

An ordered triangulation by 14 tetrahedra that is pinched at the tetrahedra `2` and `3`.  The edge
`01` of both belongs to the edge with the number `0`, which is the knot.

## Main definitions

* `FurtherProofs.HTriangulationLimit.figureEight`: the triangulation.

## Main results

* `FurtherProofs.HTriangulationLimit.exists_isPinched_figureEight`: it is pinched.
* `FurtherProofs.HTriangulationLimit.exists_angleWeight_figureEight`: some angles that may be zero
  give the weight `0` to the knot and `2π` to the other edges.
-/

noncomputable section

open QuantisationTheory.FiveTwo QuantumTeichmuller TuraevViro
open scoped Real

namespace FurtherProofs.HTriangulationLimit

/-- The side of a tetrahedron to which a side is glued. -/
def figureEightPartner : Fin 14 → Fin 4 → Fin 14 × Fin 4 :=
  ![![(3, 2), (1, 1), (2, 3), (1, 3)], ![(2, 2), (0, 1), (3, 3), (0, 3)],
    ![(4, 2), (13, 2), (1, 0), (0, 2)], ![(4, 1), (5, 0), (0, 0), (1, 2)],
    ![(12, 1), (3, 0), (2, 0), (6, 1)], ![(3, 1), (12, 0), (8, 0), (7, 3)],
    ![(9, 3), (4, 3), (7, 1), (11, 0)], ![(13, 3), (6, 2), (10, 2), (5, 3)],
    ![(5, 2), (11, 2), (10, 0), (9, 2)], ![(11, 3), (12, 3), (8, 3), (6, 0)],
    ![(8, 2), (13, 1), (7, 2), (11, 1)], ![(6, 3), (10, 3), (8, 1), (9, 0)],
    ![(5, 1), (4, 0), (13, 0), (9, 1)], ![(12, 2), (10, 1), (2, 1), (7, 0)]]

/-- **The triangulation.** -/
def figureEight : OrderedTriangulation where
  Tet := Fin 14
  sign := ![1, -1, 1, -1, -1, -1, 1, 1, 1, 1, -1, 1, -1, 1]
  partner s := figureEightPartner s.1 s.2
  partner_involutive := by unfold Function.Involutive; decide +kernel
  sign_partner := by decide +kernel

/-- Every side is glued to another one. -/
theorem isClosed_figureEight : figureEight.IsClosed := by
  show ∀ s : Fin 14 × Fin 4, figureEightPartner s.1 s.2 ≠ s
  decide +kernel

/-- The numbers of the faces. -/
def figureEightFace : Fin 14 → Fin 4 → Fin 28 :=
  ![![0, 1, 2, 3], ![4, 1, 5, 3], ![6, 7, 4, 2], ![8, 9, 0, 5], ![10, 8, 6, 11], ![9, 12, 13, 14],
    ![15, 11, 16, 17], ![18, 16, 19, 14], ![13, 20, 21, 22], ![23, 24, 22, 15], ![21, 25, 19, 26],
    ![17, 26, 20, 23], ![12, 10, 27, 24], ![27, 25, 7, 18]]

/-- The numbers of the edges. -/
def figureEightEdge : Fin 14 → Fin 6 → Fin 15 :=
  ![![0, 1, 2, 0, 3, 4], ![0, 1, 2, 0, 5, 4], ![0, 2, 5, 3, 4, 6], ![0, 2, 3, 5, 4, 7],
    ![3, 5, 4, 8, 6, 7], ![9, 10, 11, 2, 3, 7], ![10, 3, 5, 12, 13, 8], ![9, 10, 5, 2, 14, 13],
    ![12, 8, 14, 9, 11, 3], ![12, 13, 8, 8, 9, 10], ![9, 14, 5, 12, 14, 11], ![8, 9, 14, 10, 3, 12],
    ![13, 8, 6, 10, 11, 7], ![2, 14, 5, 13, 6, 11]]

/-- The edges of the triangulation are numbered by the table. -/
theorem exists_edgeEquiv_figureEight : ∃ E : Fin 15 ≃ figureEight.Edge,
    ∀ (k : Fin 14) q, figureEight.edge k (tetEdge q) = E (figureEightEdge k q) :=
  exists_edgeEquiv (X := figureEight) (Equiv.refl (Fin 14)) (P := figureEightPartner)
    (fun _ _ => rfl) (by decide +kernel) figureEightEdge (by decide +kernel)
    ![(0, 0), (0, 1), (0, 2), (0, 4), (0, 5), (1, 4), (2, 5), (3, 5), (4, 3), (5, 0), (5, 1),
      (5, 2), (6, 3), (6, 4), (7, 4)]
    (fun x => (![![(0, 0), (0, 1), (0, 2), (1, 3), (0, 4), (0, 5)],
        ![(0, 0), (0, 1), (0, 2), (2, 0), (1, 4), (0, 5)],
        ![(0, 0), (0, 2), (1, 4), (0, 4), (1, 5), (2, 5)],
        ![(1, 0), (1, 2), (0, 4), (1, 4), (0, 5), (3, 5)],
        ![(2, 3), (3, 3), (3, 4), (4, 3), (2, 5), (3, 5)],
        ![(5, 0), (5, 1), (5, 2), (3, 1), (3, 2), (3, 5)],
        ![(7, 1), (4, 0), (4, 1), (6, 3), (6, 4), (4, 3)],
        ![(5, 0), (5, 1), (10, 2), (13, 0), (7, 4), (6, 4)],
        ![(9, 0), (9, 2), (10, 4), (5, 0), (5, 2), (5, 4)],
        ![(6, 3), (6, 4), (12, 1), (6, 5), (8, 3), (12, 3)],
        ![(7, 0), (13, 1), (13, 2), (11, 5), (7, 4), (8, 4)],
        ![(9, 3), (9, 4), (10, 1), (9, 5), (8, 5), (6, 3)],
        ![(9, 1), (4, 3), (4, 4), (5, 1), (5, 2), (4, 5)],
        ![(2, 1), (7, 4), (2, 2), (7, 5), (2, 5), (12, 4)]] :
        Fin 14 → Fin 6 → Fin 14 × Fin 6) x.1 x.2)
    (fun x => (![![0, 0, 0, 3, 0, 0], ![1, 1, 1, 2, 0, 1], ![1, 1, 1, 1, 2, 0], ![2, 2, 1, 1, 1, 0],
        ![2, 2, 2, 0, 1, 1], ![0, 0, 0, 3, 2, 1], ![2, 3, 3, 0, 0, 1], ![1, 1, 4, 3, 0, 1],
        ![2, 3, 2, 1, 1, 3], ![1, 1, 2, 2, 2, 2], ![2, 2, 3, 2, 1, 2], ![3, 3, 3, 3, 4, 1],
        ![2, 1, 2, 1, 1, 2], ![2, 1, 2, 2, 1, 2]] :
        Fin 14 → Fin 6 → ℕ) x.1 x.2)
    (by decide +kernel) (by unfold TableStep; decide +kernel)

/-- **The triangulation is pinched.** -/
theorem exists_isPinched_figureEight : ∃ w, IsPinched figureEight (2 : Fin 14) (3 : Fin 14) w := by
  obtain ⟨e, he⟩ := exists_faceEquiv (X := figureEight) (.refl (Fin 14)) (P := figureEightPartner)
    (fun _ _ => rfl) figureEightFace (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨_, isPinched_of_table (τ := .refl (Fin 14)) he isClosed_figureEight (c := 2) (c' := 3)
    (by decide) (by decide +kernel)
    (surjective_formValue ![2, 5, 4, 0, 6, 9, 11, 18, 20, 22, 19, 17, 10, 7]
      ![0, 0, 1, 1, 2, 2, 0, 0, 1, 0, 1, 0, 3, 2] (by unfold formValue; decide +kernel))
    (v := fun f => if f = 8 ∨ f = 9 ∨ f = 10 ∨ f = 12 then 1 else 0) (p := Pi.single 14 1)
    (q := fun f => if f = 0 ∨ f = 4 ∨ f = 14 then -1 else
      if f = 2 ∨ f = 5 ∨ f = 6 ∨ f = 8 then 1 else 0)
    (fun h => by simpa using congrFun h 8) (by unfold formValue; decide +kernel)
    (fun y h1 h2 => ⟨y 8, ?_⟩) (fun y h1 => ?_) (by unfold formValue; decide +kernel)
    (by unfold formValue; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩
  · simp [formValue, figureEightFace, Fin.forall_fin_succ] at h1 h2
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h1
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := h2
    intro f
    fin_cases f <;> simp <;> linarith
  · simp [formValue, figureEightFace, Fin.forall_fin_succ] at h1
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h1
    simp [figureEightFace]
    linarith

open Classical in
/-- **The limit.**  Some angles, two of them zero at the pinched tetrahedra, give the weight `0` to
the knot and `2π` to the other edges. -/
theorem exists_angleWeight_figureEight : ∃ a : figureEight.Tet → Fin 3 → ℝ,
    (∀ t j, 0 ≤ a t j) ∧ (∀ t, ∑ j, a t j = π) ∧ a (2 : Fin 14) 0 = 0 ∧ a (3 : Fin 14) 0 = 0 ∧
      angleWeight a = Function.update (fun _ : figureEight.Edge => 2 * π)
        (figureEight.edge (0 : Fin 14) (tetEdge 0)) 0 := by
  obtain ⟨E, hE⟩ := exists_edgeEquiv_figureEight
  let N : Fin 14 → Fin 3 → ℕ :=
    ![![0, 2, 0], ![0, 2, 0], ![0, 2, 0], ![0, 2, 0], ![0, 2, 0], ![2, 0, 0], ![0, 2, 0],
      ![0, 2, 0], ![0, 2, 0], ![2, 0, 0], ![2, 0, 0], ![2, 0, 0], ![2, 0, 0], ![0, 2, 0]]
  refine ⟨_, fun t j => by positivity, fun t => ?_, ?_, ?_, (angleWeight_of_table
    (τ := Equiv.refl (Fin 14)) hE N 0 (by decide +kernel)).trans (by rw [hE]; rfl)⟩
  · have h : ∀ k, ∑ j, N k j = 2 := by decide +kernel
    rw [← Finset.sum_mul, ← Nat.cast_sum, h]
    push_cast
    ring
  · exact mul_eq_zero_of_left (Nat.cast_eq_zero.2 rfl) _
  · exact mul_eq_zero_of_left (Nat.cast_eq_zero.2 rfl) _

end FurtherProofs.HTriangulationLimit

end
