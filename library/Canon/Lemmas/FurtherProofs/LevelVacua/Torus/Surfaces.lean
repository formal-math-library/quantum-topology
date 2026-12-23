/-
Spheres and tori with marked points on one line.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Basic

/-!
# Spheres and tori with marked points on one line

The sphere marked at its poles and at points of the meridian of longitude `π`, and the torus
`ℝ² / ℤ²` marked at points of the circle `x₁ = 1 / 2`.  The torus is glued from the sphere.

## Main definitions

* `LevelVacua.meridianSphere`, `LevelVacua.meridianLabeled`: the sphere, without and with labels.
* `LevelVacua.circleTorus`, `LevelVacua.circleLabeled`: the torus, without and with labels.
* `LevelVacua.circleGlueing`: the glueing of the sphere onto the torus.
-/

noncomputable section

open BordismB BordismB.MarkedSurface BordismB.SphereTorus Manifold
open scoped Manifold ContDiff

namespace LevelVacua

/-- The direction of growing colatitude at a point of the sphere other than the poles. -/
def meridianRay (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)) :=
  Module.Ray.map (collapseFrame (Function.invFunOn collapse (Set.range seam)ᶜ x)) (planeRay 0)

/-- **The sphere marked at its poles** and at the points of colatitude `π t`, `t ∈ M`, and
longitude `π`. -/
def meridianSphere (M : Finset ℝ) : MarkedSurface :=
  markedPoleSphere 0 (M.image fun t => sphPt !₂[t, 1 / 2]) meridianRay

/-- **The torus marked at the points** `(t, 1 / 2)`, `t ∈ M`. -/
def circleTorus (M : Finset ℝ) : MarkedSurface := by
  classical exact markedTorusWith (M.image fun t => FlatTorus.proj !₂[t, 1 / 2]) fun _ => planeRay 0

variable {Λ : Type}

/-- The marked sphere with the labels `x`, `y` at the poles and `f t` at the colatitude `π t`. -/
def meridianLabeled (M : Finset ℝ) (x : Λ) (f : ℝ → Λ) (y : Λ) : Labeled Λ :=
  Labeled.mk (meridianSphere M) fun p => by
    classical
    exact if p = northPoint 0 _ meridianRay then x else if p = southPoint 0 _ meridianRay then y
      else f (Real.arccos ((p.1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).1 2) / Real.pi)

/-- The marked torus with the label `f t` at the point `(t, 1 / 2)`, for `0 ≤ t < 1`. -/
def circleLabeled (M : Finset ℝ) (f : ℝ → Λ) : Labeled Λ :=
  Labeled.mk (circleTorus M) fun p => f (FlatTorus.lift (p.1 : FlatTorus 2) 0)

/-- The glueing of the marked sphere onto the marked torus. -/
def circleGlueing (M : Finset ℝ) (hM : ∀ t ∈ M, 0 < t ∧ t < 1) :
    (meridianSphere M).Glueing (northPoint 0 _ _) (southPoint 0 _ _) poleGlueingMap
      (circleTorus M) := by
  classical
  have hc : ∀ t ∈ M, FlatTorus.proj !₂[t, 1 / 2] ∉ Set.range seam ∧
      collapse (FlatTorus.proj !₂[t, 1 / 2]) = sphPt !₂[t, 1 / 2] := fun t ht => by
    have hf : Int.fract t = t := Int.fract_eq_self.2 ⟨(hM t ht).1.le, (hM t ht).2⟩
    refine ⟨fun h => ?_, (collapse_proj _).trans (congrArg sphPt ?_)⟩
    · rw [range_seam] at h
      have h0 : FlatTorus.lift (FlatTorus.proj !₂[t, 1 / 2]) 0 = 0 := by simpa using h
      rw [lift_proj_apply] at h0
      exact (hM t ht).1.ne' (hf.symm.trans h0)
    · ext i
      fin_cases i
      exacts [hf, rfl]
  refine torusGlueing 0 _ meridianRay _ _ rfl (fun y => ?_) fun y hy => ?_
  · simp only [Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(hc t ht).1, t, ht, (hc t ht).2.symm⟩
    · rintro ⟨hy, t, ht, h⟩
      exact ⟨t, ht, bijOn_collapse_compl_range_seam.injOn (hc t ht).1 hy ((hc t ht).2.trans h)⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hy
    rw [meridianRay, bijOn_collapse_compl_range_seam.injOn.leftInvOn_invFunOn (hc t ht).1]

/-- Its collapse is that of the torus. -/
theorem collapse_circleGlueing (M : Finset ℝ) (hM : ∀ t ∈ M, 0 < t ∧ t < 1) :
    (circleGlueing M hM).collapse = collapse :=
  rfl

end LevelVacua

end
