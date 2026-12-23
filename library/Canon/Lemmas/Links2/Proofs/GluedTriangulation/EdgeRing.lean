/-
The number of flags around an edge of a gluing of tetrahedra is the degree of the edge.
-/
import Canon.Lemmas.Links2.Proofs.EdgeDegree.Walk
import Canon.Lemmas.Links2.Proofs.GluedTriangulation.Simplices
import Canon.Lemmas.NormalSurfaces.Crushing.SignedEdges
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.EdgeRings

/-!
# The flags around an edge and the degree

`Canon.TetrahedralGluing.halfRing` counts the double steps of the walk of a flag around an edge.
Each double step crosses one triangle at the edge, so for signed gluings, the only ones for which
the proofs use it, the number is the degree `Published2.EdgeDegree.degree` of the edge.  In general
it is twice the degree if the gluing glues the edge to itself reversed.

## Main results

* `Published2.Links.GluedTriangulation.halfRing_flagEdge`: the number for an arbitrary gluing.
* `Published2.Links.GluedTriangulation.halfRing_eq_degree`: the number for a signed gluing.
-/

noncomputable section

open Function

namespace Published2.Links.GluedTriangulation

open Published2.EdgeDegree (degree simplex)

variable (G : Canon.TetrahedralGluing)

/-- A double step of a flag is a step of the walk in the other direction. -/
theorem ringStep_edgeStep (x : G.Flag) : G.ringStep ((pairing G).edgeStep x) = x := by
  have h : ∀ y : G.Flag, G.ringStep y = TetrahedralGluing.edgeFlip ((pairing G).edgeCross y) :=
    fun y => by
      change G.move 3 (G.move 2 y) = _
      rw [G.move_of_ne (show (2 : Fin 4) ≠ 3 by decide), G.move_three]
      simp [TetrahedralGluing.edgeFlip, TetrahedralGluing.edgeCross, mul_assoc]
  rw [h, TetrahedralGluing.edgeStep, TetrahedralGluing.edgeCross_edgeCross,
    TetrahedralGluing.edgeFlip_edgeFlip]

/-- The walk of a flag and the walk in the other direction return at the same time. -/
theorem minimalPeriod_ringStep (x : G.Flag) :
    minimalPeriod G.ringStep x = (pairing G).cycleLength x := by
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
  have h : LeftInverse G.ringStep^[n] (pairing G).edgeStep^[n] :=
    LeftInverse.iterate (ringStep_edgeStep G) n
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · exact (G.ringStep.injective.iterate n) ((h x).trans hx.symm)
  · exact (congrArg G.ringStep^[n] hx.symm).trans (h x)

/-- The number of double steps is the same for the flags with one edge. -/
theorem minimalPeriod_move {j : Fin 4} (hj : j ∈ ({0, 2, 3} : Finset (Fin 4))) (x : G.Flag) :
    minimalPeriod G.ringStep (G.move j x) = minimalPeriod G.ringStep x := by
  have key : ∀ n x, IsPeriodicPt G.ringStep n x → IsPeriodicPt G.ringStep n (G.move j x) := by
    intro n x hx
    have hx' : IsPeriodicPt G.ringStep.symm n x :=
      (congrArg G.ringStep.symm^[n] hx.symm).trans
        (LeftInverse.iterate G.ringStep.symm_apply_apply n x)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · refine hx.map (g := G.move 0) fun y => ?_
      change G.move 0 (G.move 3 (G.move 2 y)) = G.move 3 (G.move 2 (G.move 0 y))
      rw [G.move_zero_comm (.inr rfl), G.move_zero_comm (.inl rfl)]
    · refine hx'.map (g := G.move 2) fun y => ?_
      change G.move 2 (G.move 2 (G.move 3 y)) = G.move 3 (G.move 2 (G.move 2 y))
      rw [G.move_move, G.move_move]
    · refine hx'.map (g := G.move 3) fun y => ?_
      rfl
  exact minimalPeriod_eq_minimalPeriod_iff.2 fun n =>
    ⟨fun h => by simpa only [G.move_move] using key n _ h, key n x⟩

open Classical in
/-- **The number of double steps around an edge** is the degree of the edge, or twice the degree if
the gluing glues the edge to itself reversed. -/
theorem halfRing_flagEdge (x : G.Flag) :
    G.halfRing (G.flagEdge x) =
      (if (pairing G).endPair (x.1, x.2 0, x.2 1) = (pairing G).endPair (x.1, x.2 1, x.2 0) then 2
        else 1) * degree (pairing G) (simplex (pairing G) x.1 {x.2 0, x.2 1}) := by
  rw [← EdgeDegree.cycleLength_eq, Canon.TetrahedralGluing.halfRing, ← minimalPeriod_ringStep]
  have hc : G.cell {0, 2, 3} (G.edgeBase (G.flagEdge x)) = G.cell {0, 2, 3} x :=
    G.cellEquivEdge.injective (G.flagEdge_edgeBase _)
  exact congrArg (Canon.TetrahedralGluing.Cell.lift (fun y => minimalPeriod G.ringStep y)
    fun _ hj y => minimalPeriod_move G hj y) hc

/-- **The number of double steps around an edge of a signed gluing** is the degree of the edge. -/
theorem halfRing_eq_degree {σ : G.Tetrahedron → ℤˣ} (hσ : G.IsSigned σ) (t : G.Tetrahedron)
    (a b : Fin 4) (h : a ≠ b) :
    G.halfRing (G.edge t a b h) = degree (pairing G) (simplex (pairing G) t {a, b}) := by
  classical
  obtain ⟨π, rfl, rfl⟩ : ∃ π : Equiv.Perm (Fin 4), π 0 = a ∧ π 1 = b := by
    revert a b
    decide
  have hμ : NormalSurfaces.IsSigning (pairing G) fun t => if σ t = 1 then 0 else 1 := fun f => by
    have := hσ f
    rcases Int.units_eq_one_or (σ f.1) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign (G.vertexMap f)) with h2 | h2 <;>
      simp_all
    decide
  have hrev := NormalSurfaces.hasNoReversedEdge_of_isSigning hμ
  refine (halfRing_flagEdge G (t, π)).trans ?_
  rw [if_neg (hrev t _ _ h), one_mul]

end Published2.Links.GluedTriangulation
