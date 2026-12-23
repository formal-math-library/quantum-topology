/-
Discs in a 2-handlebody, and the values of two-cochains on them.
-/
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Disc
import Canon.Lemmas.FurtherNotions.SpinSurface.ConeMap

/-!
# Discs in a 2-handlebody

Let `W` be the 2-handlebody of a tube `T` in the 3-sphere.  A component of the tube gives three
discs of `W`: the cone in the ball on a parallel, the core of the handle, and the disc across the
tube.  A two-cochain has a value on the last one, and on the sphere made of the first two.

## Main definitions

* `FurtherNotions.QuadraticCorrection.crossValue φ x i`: the value on the disc across the tube.
* `FurtherNotions.QuadraticCorrection.capValue φ y i`: the value on the core closed by the cone.
-/

open Set Metric AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.QuadraticCorrection

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

section Discs

variable (T : Knot.Tube L) (i : Fin m)

/-- The cones in the ball on the parallels `θ ↦ T i (θ, w)`. -/
def coneFamily : C(ℂ × closedBall (0 : ℂ) 1, closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  toFun p := ⟨‖(p.2 : ℂ)‖ • (T i (Complex.arg p.2, p.1) : EuclideanSpace ℝ (Fin 4)), by
    rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, norm_norm]
    exact mem_closedBall_zero_iff.1 p.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p => ?_) _
    by_cases hp : (p.2 : ℂ) = 0
    · have h : Filter.Tendsto (fun p : ℂ × closedBall (0 : ℂ) 1 => ‖(p.2 : ℂ)‖) (nhds p)
          (nhds 0) := by
        have := (continuous_subtype_val.comp (continuous_snd (X := ℂ)
          (Y := closedBall (0 : ℂ) 1))).norm.tendsto p
        rwa [Function.comp_apply, hp, norm_zero] at this
      rw [ContinuousAt, hp, norm_zero, zero_smul, tendsto_zero_iff_norm_tendsto_zero]
      simpa only [norm_smul, norm_eq_of_mem_sphere, mul_one, norm_norm] using h
    · refine (by fun_prop : Continuous fun p : ℂ × closedBall (0 : ℂ) 1 =>
        ‖(p.2 : ℂ)‖).continuousAt.smul (continuous_subtype_val.continuousAt.comp ?_)
      exact ContinuousAt.comp (f := fun p : ℂ × closedBall (0 : ℂ) 1 => ((p.2 : ℂ), p.1))
        (g := fun q : ℂ × ℂ => T i (Complex.arg q.1, q.2))
        ((SpinSurface.continuousOn_apply_arg T i).continuousAt
          ((isOpen_ne_fun continuous_fst continuous_const).mem_nhds hp)) (by fun_prop)

/-- The cone in the ball on the parallel `θ ↦ T i (θ, w)`. -/
def coneDisc (w : ℂ) : C(closedBall (0 : ℂ) 1, closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (coneFamily T i).comp ⟨fun z => (w, z), by fun_prop⟩

/-- The disc of radius `r` across a tube. -/
def crossDisc (r : ℝ) : C(closedBall (0 : ℂ) 1, closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  toFun c := ⟨T i (0, r * c), sphere_subset_closedBall (T i (0, r * c)).2⟩
  continuous_toFun := (continuous_subtype_val.comp ((T.contMDiff i).continuous.comp
    (by fun_prop))).subtype_mk _

end Discs

variable {T : Knot.Tube L} {W : Type} [TopologicalSpace W]
  (φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W)

/-- The map of the ball. -/
def ballMap : C(closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, W) where
  toFun p := φ (Kirby.Trace.ball _ p)
  continuous_toFun := φ.continuous.comp (continuous_quot_mk.comp continuous_inl)

/-- The map of a handle. -/
def handleMap (i : Fin m) : C(closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1, W) where
  toFun q := φ (Kirby.Trace.handle _ i q)
  continuous_toFun := φ.continuous.comp (continuous_quot_mk.comp
    (continuous_inr.comp (by fun_prop)))

/-- The disc of a handle parallel to its core. -/
def coreDisc (i : Fin m) (w : closedBall (0 : ℂ) 1) : C(closedBall (0 : ℂ) 1, W) :=
  (handleMap φ i).comp ⟨fun z => (z, w), by fun_prop⟩

variable {G : Type*} [AddCommGroup G]

/-- The value of a two-cochain on the disc across a tube. -/
def crossValue (x : singularCochain W G 2) (i : Fin m) : G :=
  discValue x ((ballMap φ).comp (crossDisc T i 2))

/-- The value of a two-cochain on the core of a handle closed by a cone in the ball. -/
def capValue (y : singularCochain W G 2) (i : Fin m) : G :=
  discValue y ((ballMap φ).comp (coneDisc T i 0)) -
    discValue y (coreDisc φ i ⟨0, mem_closedBall_self zero_le_one⟩)

end FurtherNotions.QuadraticCorrection

end
