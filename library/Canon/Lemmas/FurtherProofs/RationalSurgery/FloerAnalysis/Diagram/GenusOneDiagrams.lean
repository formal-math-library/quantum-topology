/-
Admissible and inadmissible pointed diagrams of genus one on the torus of two angles.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diagram.TorusCircles

/-!
# Genus one pointed diagrams

Diagrams with one circle of each family on the torus.  Nothing here mentions moves.

* `FloerAnalysis.GenusOneDiagrams.crossDiagram a`: a meridian and the longitude at the angle `a`.
-/

open scoped Manifold ContDiff Real Topology
open Set HeegaardFloer

namespace FurtherProofs.RationalSurgery.FloerAnalysis.GenusOneDiagrams

open _root_.FloerAnalysis
open TorusCircles

/-- The torus of two angles as a Riemann surface. -/
theorem riemannSurface_angleTorus : RiemannSurface AngleTorus :=
  { toIsManifold := inferInstance, toT2Space := inferInstance }

/-- The longitude at the angle `a` and the meridian at `π`, with the basepoint `(0, -π / 2)`. -/
@[reducible] noncomputable def crossDiagram (a : ℝ) (ha : Circle.exp a ≠ 1) : PointedDiagram where
  genus := 1
  k := 1
  d := 1
  d_add_one := rfl
  d_pos := one_pos
  Surface := AngleTorus
  riemannSurface := riemannSurface_angleTorus
  nonemptySurface := ⟨AngleTorus.mk 1 1⟩
  isOfType := Surface.isOfType_torus
  lower := meridianCurve (Circle.exp π)
  upper := longitudeCurve (Circle.exp a)
  w := fun _ => AngleTorus.mk 1 (Circle.exp (-(π / 2)))
  lower_isSmoothEmbedding := isSmoothEmbedding_meridianCurve _
  upper_isSmoothEmbedding := isSmoothEmbedding_longitudeCurve _
  lower_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  upper_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  transverse := fun i j s t _ => velocity_cross _ _ i j s t
  w_injective := fun i j _ => Subsingleton.elim i j
  w_notMem := fun m h => by
    rcases h with h | h
    · have h' := congrArg (fun u : Circle => (u : ℂ).im) (mem_meridian.1 h)
      simp [AngleTorus.mk, Circle.coe_exp] at h'
    · exact ha (mem_longitude.1 h).symm
  lower_component := fun p hp =>
    ⟨0, mem_compl_meridian (p := AngleTorus.mk 1 (Circle.exp (-(π / 2))))
      (fun h => by
        have h' := congrArg (fun u : Circle => (u : ℂ).im) h
        simp [AngleTorus.mk, Circle.coe_exp] at h')
      (fun h => hp (mem_meridian.2 h)), fun _ _ => Subsingleton.elim _ _⟩
  upper_component := fun p hp =>
    ⟨0, mem_compl_longitude (p := AngleTorus.mk 1 (Circle.exp (-(π / 2))))
      (fun h => ha h.symm) (fun h => hp (mem_longitude.2 h)),
      fun _ _ => Subsingleton.elim _ _⟩

/-- The second basepoint `(π / 2, 0)` of the diagram of the unknot. -/
noncomputable def secondPoint : AngleTorus := AngleTorus.mk (Circle.exp (π / 2)) 1

/-- Two angles less than a full turn apart give different points of the circle. -/
theorem exp_ne_exp {x y : ℝ} (h : x ≠ y) (h' : |x - y| < 2 * π) :
    Circle.exp x ≠ Circle.exp y := by
  intro he
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he
  have h1 : |(n : ℝ)| < 1 := by
    rw [hn, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at h'
    nlinarith [Real.two_pi_pos]
  have h2 : |n| < 1 := by exact_mod_cast h1
  rw [abs_lt] at h2
  have h3 : n = 0 := by omega
  exact h (by rw [hn, h3]; simp)

/-- The angle `π` is not `0`. -/
theorem exp_pi_ne_one : Circle.exp π ≠ 1 :=
  Circle.exp_zero ▸ exp_ne_exp Real.pi_ne_zero
    (by rw [sub_zero, abs_of_pos Real.pi_pos]; linarith [Real.pi_pos])

end FurtherProofs.RationalSurgery.FloerAnalysis.GenusOneDiagrams
