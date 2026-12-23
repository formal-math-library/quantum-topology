import Canon.LieSuper.EnvelopingValue
import Canon.Lemmas.LieSuper.EnvelopingValue

/-!
# The value of a based presentation of a closed diagram does not depend on the presentation

The element of the universal enveloping superalgebra `U(g)` that a presentation of a closed Jacobi
diagram gives for a metrized Lie superalgebra `g` does not depend on the homogeneous basis, on
the numbering of the trivalent vertices or on the point at which the Wilson loop is cut, and it
respects the relations AS, IHX and STU. This is what makes the universal weight system a map on
the space of closed diagrams.

## Main statements

* `LieSuperalgebraB.basedEnvelopingValue_eq_envelopingValue`: the value in any homogeneous basis,
  for any numbering of the trivalent vertices.
* `LieSuperalgebraB.basedEnvelopingValue_iso`, `basedEnvelopingValue_swapSlots`,
  `basedEnvelopingValue_ihx`, `basedEnvelopingValue_fuse`: independence of the cut, and the
  relations AS, IHX and STU.
-/

noncomputable section

namespace LieSuperalgebraB

open Jacobi Jacobi.Diagram LieSuper

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  [FiniteDimensional K L] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- The value of a presentation on a closed diagram, computed in any homogeneous basis of a
metrized Lie superalgebra and for any numbering of the trivalent vertices: the image in `U(g)` of
the tensor of the diagram, with its legs numbered along the Wilson loop. -/
theorem basedEnvelopingValue_eq_envelopingValue (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (D : TangleDiagram Unit) {n : ℕ} (e : D.V ≃ Fin n) :
    g.basedEnvelopingValue B D = g.envelopingValue B b (D.graph.map
      (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3))) D.legIndex)) := by
  unfold basedEnvelopingValue
  rw [if_pos h, envelopingValue_eq_of_basis b]
  exact envelopingValue_map_eq_of_numbering h b D _ e

/-- The value of a presentation vanishes when the form does not metrize the Lie superalgebra. -/
theorem basedEnvelopingValue_of_not_isMetrized (h : ¬ g.IsMetrized B)
    (D : TangleDiagram Unit) : g.basedEnvelopingValue B D = 0 := by
  unfold basedEnvelopingValue
  rw [if_neg h]

/-- A linear form on the value of the value of a presentation on a closed diagram: the state sum
of the diagram with the factor that the linear form gives to the lists of labels. -/
theorem dual_basedEnvelopingValue (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (ξ : Module.Dual K (UniversalEnveloping g)) (D : TangleDiagram Unit) :
    ξ (g.basedEnvelopingValue B D) =
      TangleDiagram.closedSum b.degree (casimirMatrix B b.basis)
        (fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k))
        (wordWeight g b.basis ξ) D := by
  rw [basedEnvelopingValue_eq_envelopingValue h b D (Fintype.equivFin D.V),
    dual_envelopingValue_map h b ξ D]

/-- The value of a presentation takes the same value on identified closed diagrams: it does not
depend on the point at which the Wilson loop is cut, nor on the names of the vertices. -/
theorem basedEnvelopingValue_iso [CharZero K] {D E : TangleDiagram Unit}
    (hDE : TangleDiagram.Iso (fun _ => SiteKind.circle) D E) :
    g.basedEnvelopingValue B E = g.basedEnvelopingValue B D := by
  by_cases h : g.IsMetrized B
  · have _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    set b := g.finiteHomogeneousBasis with hb'
    have hb := b.mem_part
    have hG := h.isUnit_det_toMatrix b.basis
    refine eq_of_forall_dual_apply_eq (K := K) fun ξ => ?_
    classical
    rw [dual_basedEnvelopingValue h b ξ, dual_basedEnvelopingValue h b ξ]
    exact TangleDiagram.closedSum_iso_of_stuOn _ _ _ _
      (fun i j (hij : b.degree i ≠ b.degree j) => casimirMatrix_eq_zero h hb hG hij)
      (casimirMatrix_symm h hb hG)
      (fun i j k (hijk : b.degree i + b.degree j + b.degree k ≠ 0) =>
        structure_eq_zero h hb hijk)
      (structure_swap_left hb) (structure_swap_right h hb) (structure_jacobi h hb hG)
      (stuOn_wordWeight h b ξ) hDE
  · rw [basedEnvelopingValue_of_not_isMetrized h,
      basedEnvelopingValue_of_not_isMetrized h]

/-- AS for the value of a presentation on closed diagrams: reversing the cyclic order at a
trivalent vertex changes the sign. -/
theorem basedEnvelopingValue_swapSlots (D : TangleDiagram Unit) (v : D.V) {i j : Fin 3}
    (hij : i ≠ j) :
    g.basedEnvelopingValue B (D.swapSlots v i j) = -g.basedEnvelopingValue B D := by
  by_cases h : g.IsMetrized B
  · set b := g.finiteHomogeneousBasis with hb'
    have hb := b.mem_part
    have hG := h.isUnit_det_toMatrix b.basis
    refine eq_of_forall_dual_apply_eq (K := K) fun ξ => ?_
    classical
    rw [map_neg, dual_basedEnvelopingValue h b ξ, dual_basedEnvelopingValue h b ξ]
    exact TangleDiagram.closedSum_swapSlots _ _ _ _
      (fun i j (hij : b.degree i ≠ b.degree j) => casimirMatrix_eq_zero h hb hG hij)
      (casimirMatrix_symm h hb hG) (structure_swap_left hb) (structure_swap_right h hb) D v hij
  · rw [basedEnvelopingValue_of_not_isMetrized h,
      basedEnvelopingValue_of_not_isMetrized h, neg_zero]

/-- IHX for the value of a presentation on closed diagrams. -/
theorem basedEnvelopingValue_ihx (D : TangleDiagram Unit) {v v' : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (v', 0)) (hvw : v ≠ v') :
    g.basedEnvelopingValue B D =
      g.basedEnvelopingValue B (D.ihxSwap v v' 1 hD (by decide)) +
        g.basedEnvelopingValue B (D.ihxSwap v v' 2 hD (by decide)) := by
  by_cases h : g.IsMetrized B
  · set b := g.finiteHomogeneousBasis with hb'
    have hb := b.mem_part
    have hG := h.isUnit_det_toMatrix b.basis
    refine eq_of_forall_dual_apply_eq (K := K) fun ξ => ?_
    classical
    rw [map_add, dual_basedEnvelopingValue h b ξ, dual_basedEnvelopingValue h b ξ,
      dual_basedEnvelopingValue h b ξ]
    exact TangleDiagram.closedSum_ihx _ _ _ _
      (fun i j (hij : b.degree i ≠ b.degree j) => casimirMatrix_eq_zero h hb hG hij)
      (casimirMatrix_symm h hb hG)
      (fun i j k (hijk : b.degree i + b.degree j + b.degree k ≠ 0) =>
        structure_eq_zero h hb hijk)
      (structure_jacobi h hb hG) D hD hvw
  · simp only [basedEnvelopingValue_of_not_isMetrized h, add_zero]

/-- STU for the value of a presentation on closed diagrams: for two legs `p`, `q` that follow
each other on the Wilson loop, the value on the diagram in which they are merged at a new
trivalent vertex is the difference of the values on the diagram and on the diagram with `p` and
`q` exchanged. -/
theorem basedEnvelopingValue_fuse (D : TangleDiagram Unit) {l₁ l₂ : List D.L}
    {pl ql : D.L} (hpq : pl ≠ ql) (hl : D.legs () = l₁ ++ pl :: ql :: l₂) :
    g.basedEnvelopingValue B (D.fuse pl ql hpq) =
      g.basedEnvelopingValue B D -
        g.basedEnvelopingValue B (D.permLegs (Equiv.swap pl ql)) := by
  by_cases h : g.IsMetrized B
  · set b := g.finiteHomogeneousBasis with hb'
    have hb := b.mem_part
    have hG := h.isUnit_det_toMatrix b.basis
    refine eq_of_forall_dual_apply_eq (K := K) fun ξ => ?_
    classical
    rw [map_sub, dual_basedEnvelopingValue h b ξ, dual_basedEnvelopingValue h b ξ,
      dual_basedEnvelopingValue h b ξ]
    exact TangleDiagram.closedSum_fuse_of_stuOn _ _ _ _
      (fun i j (hij : b.degree i ≠ b.degree j) => casimirMatrix_eq_zero h hb hG hij)
      (casimirMatrix_symm h hb hG)
      (fun i j k (hijk : b.degree i + b.degree j + b.degree k ≠ 0) =>
        structure_eq_zero h hb hijk)
      D hpq hl (stuOn_wordWeight h b ξ _ _)
  · simp only [basedEnvelopingValue_of_not_isMetrized h, sub_zero]

end LieSuperalgebraB
