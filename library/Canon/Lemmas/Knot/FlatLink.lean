/-
Links lying in a horizontal plane have a plane diagram without crossings.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Diagram.OfLink

/-!
# Flat links

A parametrized link contained in the plane `z = 0` of `ℝ³` projects vertically onto an embedded
plane curve, so it has a plane diagram without crossings.  This applies to the unknot and to the
trivial links.

## Main results

* `Knot.exists_isDiagramOf_crossingNumber_eq_zero_of_flat`: a link in the plane `z = 0` has a
  diagram with no crossing.
* `Knot.unknot_apply_two`, `Knot.unlink_apply_two`: the unknot and the trivial links lie in that
  plane.
-/

open scoped Manifold ContDiff

namespace Knot

variable {n : ℕ}

/-- The planar part of the velocity of a link contained in the plane `z = 0` vanishes nowhere. -/
theorem vertProj_deriv_ne_zero_of_flat
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hflat : ∀ i t, L i t 2 = 0) (i : Fin n) (t : ℝ) :
    Diagram.vertProj (deriv (L i) t) ≠ 0 := by
  intro h0
  apply L.deriv_ne_zero i t
  have hd : DifferentiableAt ℝ (L i) t := (L.contDiff i).differentiable (by simp) t
  have h2 : deriv (L i) t 2 = 0 := by
    rw [deriv_euclidean_apply hd]
    have : (fun x => L i x 2) = fun _ => (0 : ℝ) := funext fun x => hflat i x
    rw [this]
    exact deriv_const t 0
  have e : (0 : EuclideanSpace ℝ (Fin 3)) 2 = 0 := rfl
  have hz : Diagram.vertProj (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext k
    fin_cases k <;> simp [Diagram.vertProj]
  exact Diagram.eq_of_vertProj_eq_of_apply_two_eq (h0.trans hz.symm) (h2.trans e.symm)

/-- Two points of the circles with the same vertical projection on a link contained in the plane
`z = 0` are the same point. -/
theorem sameParam_of_vertProj_eq_of_flat
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hflat : ∀ i t, L i t 2 = 0) (i j : Fin n) (s t : ℝ)
    (h : Diagram.vertProj (L i s) = Diagram.vertProj (L j t)) : Diagram.SameParam i j s t :=
  L.injective (Diagram.eq_of_vertProj_eq_of_apply_two_eq h ((hflat i s).trans (hflat j t).symm))

/-- A link contained in the plane `z = 0` has a plane diagram without crossings. -/
theorem exists_isDiagramOf_crossingNumber_eq_zero_of_flat
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hflat : ∀ i t, L i t 2 = 0) :
    ∃ D : Diagram.PlaneDiagram n, D.IsDiagramOf L ∧ D.crossingNumber = 0 :=
  ⟨Diagram.PlaneDiagram.ofLinkInjective L (vertProj_deriv_ne_zero_of_flat L hflat)
      (sameParam_of_vertProj_eq_of_flat L hflat),
    Diagram.PlaneDiagram.isDiagramOf_ofLinkInjective L _ _,
    Diagram.PlaneDiagram.crossingNumber_ofLinkInjective L _ _⟩

/-- The unknot lies in the plane `z = 0`. -/
theorem unknot_apply_two (i : Fin 1) (t : ℝ) : unknot i t 2 = 0 := by
  simp [unknot, unknotCurve]

/-- The trivial links lie in the plane `z = 0`. -/
theorem unlink_apply_two (n : ℕ) (i : Fin n) (t : ℝ) : unlink n i t 2 = 0 := by
  simp [unlink, unlinkCurve]

/-- The unknot has a plane diagram without crossings. -/
theorem exists_isDiagramOf_unknot_crossingNumber_eq_zero :
    ∃ D : Diagram.PlaneDiagram 1, D.IsDiagramOf unknot ∧ D.crossingNumber = 0 :=
  exists_isDiagramOf_crossingNumber_eq_zero_of_flat unknot unknot_apply_two

/-- The trivial link with `n` components has a plane diagram without crossings. -/
theorem exists_isDiagramOf_unlink_crossingNumber_eq_zero (n : ℕ) :
    ∃ D : Diagram.PlaneDiagram n, D.IsDiagramOf (unlink n) ∧ D.crossingNumber = 0 :=
  exists_isDiagramOf_crossingNumber_eq_zero_of_flat (unlink n) (unlink_apply_two n)

end Knot
