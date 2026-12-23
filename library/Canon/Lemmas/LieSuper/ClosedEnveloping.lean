import Canon.LieSuper.ClosedUniversalWeightSystem
import Canon.Lemmas.LieSuper.BasedEnveloping

/-!
# The values of the universal weight system on the classes of closed diagrams

The universal weight system of a metrized Lie superalgebra `g` on the space of closed Jacobi
diagrams, evaluated on the class of a diagram: the image in `U(g)` of the tensor of the diagram, in
any homogeneous basis, for any numbering of the trivalent vertices and any cut of the Wilson loop.

## Main statements

* `LieSuperalgebraB.closedUniversalWeightSystem_of`: the value on the class of a diagram is the
  value of a presentation of the diagram.
* `LieSuperalgebraB.closedUniversalWeightSystem_eq_envelopingValue`: the value in any homogeneous
  basis, for any numbering of the trivalent vertices.
* `LieSuperalgebraB.closedUniversalWeightSystem_iso`, `closedUniversalWeightSystem_swapSlots`,
  `closedUniversalWeightSystem_ihx`, `closedUniversalWeightSystem_fuse`: independence of the cut,
  and the relations AS, IHX and STU, read on the classes of diagrams.
-/

noncomputable section

namespace LieSuperalgebraB

open Jacobi Jacobi.Diagram LieSuper

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

section Closed

variable [FiniteDimensional K L] [CharZero K]

/-- The value of the universal weight system on the class of a diagram is the image in `U(g)` of
the tensor of the diagram, read from the base point of its presentation. -/
theorem closedUniversalWeightSystem_of (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L)
    (D : TangleDiagram Unit) :
    g.closedUniversalWeightSystem B (TangleSpace.of K _ D) = g.basedEnvelopingValue B D :=
  TangleSpace.lift_of _ _ _ _ _ _ D

/-- The universal weight system on a closed diagram, computed in any homogeneous basis of a
metrized Lie superalgebra and for any numbering of the trivalent vertices: the image in `U(g)` of
the tensor of the diagram, with its legs numbered along the Wilson loop. -/
theorem closedUniversalWeightSystem_eq_envelopingValue (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (D : TangleDiagram Unit) {n : ℕ} (e : D.V ≃ Fin n) :
    g.closedUniversalWeightSystem B (TangleSpace.of K _ D) = g.envelopingValue B b (D.graph.map
      (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3))) D.legIndex)) := by
  rw [closedUniversalWeightSystem_of, basedEnvelopingValue_eq_envelopingValue h b D e]

/-- The universal weight system vanishes when the form does not metrize the Lie superalgebra. -/
theorem closedUniversalWeightSystem_of_not_isMetrized (h : ¬ g.IsMetrized B)
    (D : TangleDiagram Unit) : g.closedUniversalWeightSystem B (TangleSpace.of K _ D) = 0 := by
  rw [closedUniversalWeightSystem_of, basedEnvelopingValue_of_not_isMetrized h]

/-- The universal weight system of a metrized Lie superalgebra takes the value `1` on a closed
diagram without trivalent vertices and without legs: the circle without chords. -/
theorem closedUniversalWeightSystem_eq_one (h : g.IsMetrized B) (D : TangleDiagram Unit)
    [IsEmpty D.V] (hL : D.legs () = []) :
    g.closedUniversalWeightSystem B (TangleSpace.of K _ D) = 1 := by
  rw [closedUniversalWeightSystem_eq_envelopingValue h g.finiteHomogeneousBasis D
    (Fintype.equivFin D.V)]
  exact envelopingValue_eq_one B _ Fintype.card_eq_zero (by rw [hL]; rfl) _

/-- The universal weight system of a metrized Lie superalgebra on a closed diagram without
trivalent vertices and with two legs, the circle with one chord: the Casimir element of the form,
the sum of the Casimir coefficients times the products of the images of two basis vectors, in any
homogeneous basis. -/
theorem closedUniversalWeightSystem_eq_sum_casimirMatrix (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (D : TangleDiagram Unit) [IsEmpty D.V]
    (hL : (D.legs ()).length = 2) :
    g.closedUniversalWeightSystem B (TangleSpace.of K _ D) =
      ∑ i, ∑ j, casimirMatrix B b.basis i j •
        (UniversalEnveloping.ι g (b.basis i) * UniversalEnveloping.ι g (b.basis j)) := by
  rw [closedUniversalWeightSystem_eq_envelopingValue h b D (Fintype.equivFin D.V)]
  exact envelopingValue_eq_sum_casimirMatrix B b Fintype.card_eq_zero hL _

/-- The universal weight system takes the same value on identified closed diagrams: it does not
depend on the point at which the Wilson loop is cut, nor on the names of the vertices. -/
theorem closedUniversalWeightSystem_iso {D E : TangleDiagram Unit}
    (hDE : TangleDiagram.Iso (fun _ => SiteKind.circle) D E) :
    g.closedUniversalWeightSystem B (TangleSpace.of K _ E) =
      g.closedUniversalWeightSystem B (TangleSpace.of K _ D) := by
  rw [closedUniversalWeightSystem_of, closedUniversalWeightSystem_of,
    basedEnvelopingValue_iso hDE]

/-- AS for the universal weight system on closed diagrams: reversing the cyclic order at a
trivalent vertex changes the sign. -/
theorem closedUniversalWeightSystem_swapSlots (D : TangleDiagram Unit) (v : D.V) {i j : Fin 3}
    (hij : i ≠ j) :
    g.closedUniversalWeightSystem B (TangleSpace.of K _ (D.swapSlots v i j)) =
      -g.closedUniversalWeightSystem B (TangleSpace.of K _ D) := by
  rw [closedUniversalWeightSystem_of, closedUniversalWeightSystem_of,
    basedEnvelopingValue_swapSlots D v hij]

/-- IHX for the universal weight system on closed diagrams. -/
theorem closedUniversalWeightSystem_ihx (D : TangleDiagram Unit) {v v' : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (v', 0)) (hvw : v ≠ v') :
    g.closedUniversalWeightSystem B (TangleSpace.of K _ D) =
      g.closedUniversalWeightSystem B
          (TangleSpace.of K _ (D.ihxSwap v v' 1 hD (by decide))) +
        g.closedUniversalWeightSystem B
          (TangleSpace.of K _ (D.ihxSwap v v' 2 hD (by decide))) := by
  simp only [closedUniversalWeightSystem_of]
  exact basedEnvelopingValue_ihx D hD hvw

/-- STU for the universal weight system on closed diagrams: for two legs `p`, `q` that follow
each other on the Wilson loop, the value on the diagram in which they are merged at a new
trivalent vertex is the difference of the values on the diagram and on the diagram with `p` and
`q` exchanged. -/
theorem closedUniversalWeightSystem_fuse (D : TangleDiagram Unit) {l₁ l₂ : List D.L}
    {pl ql : D.L} (hpq : pl ≠ ql) (hl : D.legs () = l₁ ++ pl :: ql :: l₂) :
    g.closedUniversalWeightSystem B (TangleSpace.of K _ (D.fuse pl ql hpq)) =
      g.closedUniversalWeightSystem B (TangleSpace.of K _ D) -
        g.closedUniversalWeightSystem B
          (TangleSpace.of K _ (D.permLegs (Equiv.swap pl ql))) := by
  simp only [closedUniversalWeightSystem_of]
  exact basedEnvelopingValue_fuse D hpq hl

end Closed

section Representation

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [FiniteDimensional K L] [CharZero K]

/-- The supertrace of the image of the universal weight system of a closed diagram under a
homomorphism of algebras from `U(g)` to the matrices that restricts to `ρ` on `g`: in any
homogeneous basis and for any numbering of the trivalent vertices, the sum over the labellings
of the legs of the coefficient of the tensor times the supertrace of the product of the matrices
of the labels along the Wilson loop. -/
theorem supertrace_algHom_closedUniversalWeightSystem (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (ε : κ → ZMod 2) {ρ : L →ₗ[K] Matrix κ κ K}
    (Φ : UniversalEnveloping g →ₐ[K] Matrix κ κ K)
    (hΦ : ∀ x, Φ (UniversalEnveloping.ι g x) = ρ x) (D : TangleDiagram Unit) {n : ℕ}
    (e : D.V ≃ Fin n) :
    Matrix.supertrace ε (Φ (g.closedUniversalWeightSystem B (TangleSpace.of K _ D))) =
      g.closedValue B b ε ρ (D.graph.map (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3))) D.legIndex)) := by
  rw [closedUniversalWeightSystem_eq_envelopingValue h b D e]
  exact supertrace_algHom_envelopingValue b ε Φ hΦ _

end Representation

end LieSuperalgebraB
