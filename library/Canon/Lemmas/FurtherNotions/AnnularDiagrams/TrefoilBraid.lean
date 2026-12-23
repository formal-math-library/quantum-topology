/-
The closed braid with two strands and three crossings in the thickened annulus.
-/
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.FurtherNotions.AnnularDiagrams.Outward

/-!
# A closed braid in the thickened annulus

The closed braid with two strands and three negative crossings runs twice round the thickened
annulus.  Its projection is that of the left trefoil, moved along the rays from the origin, so it
has the annular diagrams read off the latter.

## Main definitions

* `Knot.closedTrefoilBraid`: the closed braid.

## Main results

* `Diagram.AnnularPD.Presents.isDiagramOf_closedTrefoilBraid`: its diagrams.
-/

open Real
open scoped ContDiff Manifold

noncomputable section

open Diagram Diagram.Example TrefoilProjection

namespace Knot

/-- The distance from the axis of the closed braid. -/
def trefoilBraidRadius (t : ℝ) : ℝ := 3 / 2 + cos (3 * t) / 4

/-- The coordinates of the projected closed braid. -/
theorem moveOutward_trefoilPlaneCurve (t : ℝ) : moveOutward (trefoilPlaneCurve t) =
    !₂[trefoilBraidRadius t * cos (2 * t), trefoilBraidRadius t * sin (2 * t)] := by
  have h1 := one_le_radius t
  have h2 : ‖trefoilPlaneCurve t‖ = 2 + cos (3 * t) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [trefoilPlaneCurve, norm_eq_abs, sq_abs]
    exact (congrArg sqrt (radius_sq t)).trans (sqrt_sq (by linarith))
  have h3 : (2 + cos (3 * t)) ≠ 0 := by linarith
  rw [moveOutward, h2]
  ext a
  fin_cases a <;> simp [trefoilPlaneCurve, x, y, trefoilBraidRadius] <;> field_simp <;> ring

theorem trefoilPlane_ne_zero (i : Fin 1) (t : ℝ) : trefoilPlane i t ≠ 0 := fun h => by
  have h' : trefoilPlaneCurve t = 0 := h
  have h1 := radius_sq t
  rw [show x t = 0 from congrFun (congrArg WithLp.ofLp h') 0,
    show y t = 0 from congrFun (congrArg WithLp.ofLp h') 1] at h1
  nlinarith [one_le_radius t]

/-- The point of the closed braid at the parameter `t`. -/
def trefoilBraidCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[trefoilBraidRadius t * cos (2 * t), trefoilBraidRadius t * sin (2 * t),
    1 / 2 + sin (3 * t) / 4]

theorem trefoilBraidCurve_eq (t : ℝ) :
    (trefoilBraidCurve t 0 = trefoilPlane.outward trefoilPlane_ne_zero 0 t 0 ∧
      trefoilBraidCurve t 1 = trefoilPlane.outward trefoilPlane_ne_zero 0 t 1) ∧
      trefoilBraidCurve t 2 = 1 / 2 + z t / 4 := by
  have h := moveOutward_trefoilPlaneCurve t
  exact ⟨⟨(congrFun (congrArg WithLp.ofLp h) 0).symm, (congrFun (congrArg WithLp.ofLp h) 1).symm⟩,
    rfl⟩

/-- **The closed braid with two strands and three negative crossings** in the thickened annulus. -/
def closedTrefoilBraid : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => trefoilBraidCurve)
    (fun _ => by
      rw [contDiff_euclidean]
      intro i
      fin_cases i <;> simp [trefoilBraidCurve, trefoilBraidRadius] <;> fun_prop)
    (fun _ t => by
      have h := (trefoilPlane.outward trefoilPlane_ne_zero).periodic 0 t
      ext i
      fin_cases i
      · exact (trefoilBraidCurve_eq _).1.1.trans
          ((congrArg (· 0) h).trans (trefoilBraidCurve_eq _).1.1.symm)
      · exact (trefoilBraidCurve_eq _).1.2.trans
          ((congrArg (· 1) h).trans (trefoilBraidCurve_eq _).1.2.symm)
      · exact congrArg (1 / 2 + · / 4) (z_periodic t))
    (fun _ t h => by
      have hd : HasDerivAt trefoilBraidCurve 0 t := h ▸ DifferentiableAt.hasDerivAt (by
        refine (contDiff_euclidean (n := 1).2 fun i => ?_).differentiable (by simp) t
        fin_cases i <;> simp [trefoilBraidCurve, trefoilBraidRadius] <;> fun_prop)
      refine (trefoilPlane.outward trefoilPlane_ne_zero).deriv_ne_zero 0 t
        (HasDerivAt.deriv (hasDerivAt_euclidean_iff.2 fun i => ?_))
      have h' := hasDerivAt_euclidean_iff.1 hd
      fin_cases i
      · exact (h' 0).congr_of_eventuallyEq (.of_forall fun s => (trefoilBraidCurve_eq s).1.1.symm)
      · exact (h' 1).congr_of_eventuallyEq (.of_forall fun s => (trefoilBraidCurve_eq s).1.2.symm))
    (fun i j s t h => by
      refine ⟨Subsingleton.elim i j, ?_⟩
      by_contra hne
      have h01 : trefoilPlane.outward trefoilPlane_ne_zero 0 s =
          trefoilPlane.outward trefoilPlane_ne_zero 0 t := by
        ext a
        fin_cases a
        · exact (trefoilBraidCurve_eq s).1.1.symm.trans
            ((congrArg (· 0) h).trans (trefoilBraidCurve_eq t).1.1)
        · exact (trefoilBraidCurve_eq s).1.2.symm.trans
            ((congrArg (· 1) h).trans (trefoilBraidCurve_eq t).1.2)
      obtain ⟨-, -, hz, h1⟩ :=
        trefoilPlaneCurve_double_point (PlaneDiagram.outward_eq_iff.1 h01) hne
      have h2 := (trefoilBraidCurve_eq s).2.symm.trans
        ((congrArg (· 2) h).trans (trefoilBraidCurve_eq t).2)
      rcases h1 with h1 | h1 <;> linarith)

theorem isAnnular_closedTrefoilBraid : closedTrefoilBraid.IsAnnular := fun i t => by
  have h := sin_sq_add_cos_sq (2 * t)
  have h1 := neg_one_le_cos (3 * t)
  have h2 := cos_le_one (3 * t)
  have hsq : trefoilBraidCurve t 0 ^ 2 + trefoilBraidCurve t 1 ^ 2 = trefoilBraidRadius t ^ 2 := by
    simp only [trefoilBraidCurve, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination trefoilBraidRadius t ^ 2 * h
  show (1 < trefoilBraidCurve t 0 ^ 2 + trefoilBraidCurve t 1 ^ 2 ∧
    trefoilBraidCurve t 0 ^ 2 + trefoilBraidCurve t 1 ^ 2 < 4) ∧
    0 < 1 / 2 + sin (3 * t) / 4 ∧ 1 / 2 + sin (3 * t) / 4 < 1
  rw [hsq, trefoilBraidRadius]
  exact ⟨⟨by nlinarith, by nlinarith⟩, by linarith [neg_one_le_sin (3 * t)],
    by linarith [sin_le_one (3 * t)]⟩

end Knot

namespace Diagram

open Knot

/-- The projection of the closed braid is that of the left trefoil, moved outwards. -/
theorem isProjectionOf_closedTrefoilBraid :
    (trefoilPlane.outward trefoilPlane_ne_zero).IsProjectionOf closedTrefoilBraid := by
  refine ⟨fun i t => ?_, fun i j s t h hne => ?_⟩
  · obtain rfl := Subsingleton.elim i 0
    ext a
    fin_cases a
    exacts [(trefoilBraidCurve_eq t).1.1.symm, (trefoilBraidCurve_eq t).1.2.symm]
  · have h' := trefoilPlane_isProjectionOf.2 i j s t (PlaneDiagram.outward_eq_iff.1 h) hne
    refine h'.trans ?_
    show z t < z s ↔ 1 / 2 + z t / 4 < 1 / 2 + z s / 4
    constructor <;> intro <;> linarith

/-- **The diagrams of the closed braid**: all annular codes read off the projected trefoil. -/
theorem AnnularPD.Presents.isDiagramOf_closedTrefoilBraid {A : AnnularPD}
    {o : A.toPD.Orientation} (h : A.Presents o trefoilPlane) :
    A.IsDiagramOf o closedTrefoilBraid :=
  ⟨closedTrefoilBraid, trefoilPlane.outward trefoilPlane_ne_zero,
    ⟨1, fun _ => closedTrefoilBraid, fun i => (closedTrefoilBraid.contMDiff i).comp contMDiff_snd,
      Link.ext fun _ _ => rfl, rfl, fun _ => isAnnular_closedTrefoilBraid⟩,
    isProjectionOf_closedTrefoilBraid, h.outward⟩

end Diagram

end
