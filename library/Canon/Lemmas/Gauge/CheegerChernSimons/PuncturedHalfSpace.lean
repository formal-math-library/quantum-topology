/-
The half-space without its axis, with a loop in the boundary around the axis.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Canon.Lemmas.FundamentalGroup.Circle

/-!
# The punctured half-space

* `Gauge.PuncturedHalfSpace`: the half-space without the axis where the coordinates `1`, `2`
  vanish.
* `Gauge.PuncturedHalfSpace.loop`: the unit circle around the axis in the boundary plane.
* `Gauge.PuncturedHalfSpace.stretchRep`: a representation of the fundamental group that sends
  this loop to `diag (2, 1/2)`.
-/

open scoped Manifold ContDiff
open Set Matrix

noncomputable section

namespace Gauge

/-- The half-space without the axis where the coordinates `1` and `2` vanish. -/
def PuncturedHalfSpace : TopologicalSpace.Opens (EuclideanHalfSpace 3) :=
  ⟨{x | ((x.1 1 : ℂ) + x.1 2 * Complex.I) ≠ 0}, isOpen_ne_fun (by fun_prop) (by fun_prop)⟩

namespace PuncturedHalfSpace

instance : T2Space PuncturedHalfSpace :=
  haveI : T2Space (EuclideanHalfSpace 3) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  inferInstance

instance : SigmaCompactSpace PuncturedHalfSpace := by
  haveI : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  haveI : LocallyCompactSpace (EuclideanHalfSpace 3) :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0) :
      IsClosed {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x 0}).locallyCompactSpace
  haveI : LocallyCompactSpace PuncturedHalfSpace := PuncturedHalfSpace.isOpen.locallyCompactSpace
  infer_instance

/-- The unit vector at time `t` of the loop. -/
def vec (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, Real.cos (t * (2 * Real.pi)), Real.sin (t * (2 * Real.pi))]

/-- The point at time `t` of the loop, in the half-space. -/
def halfPoint (t : ℝ) : EuclideanHalfSpace 3 := ⟨vec t, by simp [vec]⟩

/-- The point at time `t` of the loop. -/
def point (t : ℝ) : PuncturedHalfSpace :=
  ⟨halfPoint t, by
    change ((Real.cos (t * (2 * Real.pi)) : ℂ) + Real.sin (t * (2 * Real.pi)) * Complex.I) ≠ 0
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    exact Complex.exp_ne_zero _⟩

theorem contDiff_vec : ContDiff ℝ ∞ vec := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [vec] <;> fun_prop

theorem continuous_point : Continuous point := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  unfold vec
  fun_prop

/-- The unit circle in the boundary plane, around the axis. -/
def loop : Path (point 0) (point 0) where
  toFun t := point t
  continuous_toFun := continuous_point.comp continuous_subtype_val
  source' := by simp
  target' := by
    refine Subtype.ext (Subtype.ext ?_)
    simp [point, halfPoint, vec]

theorem loop_extend_eqOn : EqOn loop.extend point (Icc 0 1) := fun t ht => by
  rw [Path.extend_apply _ ht]
  rfl

theorem contMDiff_point : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ point := by
  refine contMDiff_iff_target.2 ⟨continuous_point, fun y => ?_⟩
  have : extChartAt (𝓡∂ 3) y ∘ point = vec := funext fun t => rfl
  rw [this]
  exact (contMDiff_iff_contDiff.2 contDiff_vec).contMDiffOn

theorem contMDiffOn_loop : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ loop.extend (Icc 0 1) :=
  contMDiff_point.contMDiffOn.congr loop_extend_eqOn

/-- The velocity of the loop is tangent to the boundary. -/
theorem mfderivWithin_loop_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (show EuclideanSpace ℝ (Fin 3) from
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 3) loop.extend (Icc 0 1) t (1 : ℝ)) 0 = 0 := by
  rw [mfderivWithin_congr loop_extend_eqOn (loop_extend_eqOn ht)]
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 3) point (Icc 0 1) t :=
    (contMDiff_point.mdifferentiable (by simp) t).mdifferentiableWithinAt
  have e : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 3) point (Icc 0 1) t = fderivWithin ℝ vec (Icc 0 1) t := by
    simp [mfderivWithin, hd]
    rfl
  have hv : DifferentiableWithinAt ℝ vec (Icc 0 1) t :=
    (contDiff_vec.differentiable (by simp) t).differentiableWithinAt
  have hz : HasDerivWithinAt (fun s => vec s 0) 0 (Icc 0 1) t := by
    have : (fun s => vec s 0) = fun _ => (0 : ℝ) := funext fun s => by simp [vec]
    rw [this]
    exact hasDerivWithinAt_const t _ _
  have hp := ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    |>.comp_hasFDerivWithinAt t hv.hasFDerivWithinAt).hasDerivWithinAt
  rw [e]
  exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv (Icc 0 1) hp hz

/-- Every point of the loop is in the boundary. -/
theorem loop_extend_mem_boundary {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    loop.extend t ∈ (𝓡∂ 3).boundary PuncturedHalfSpace := by
  rw [loop_extend_eqOn ht, ModelWithCorners.boundary, Set.mem_ofPred_eq,
    ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  change (0 : ℝ) = vec t 0
  simp [vec]

/-- The angle around the axis. -/
def angle : C(PuncturedHalfSpace, Circle) :=
  ⟨fun x => ⟨((x.1.1 1 : ℂ) + x.1.1 2 * Complex.I) / (‖((x.1.1 1 : ℂ) + x.1.1 2 * Complex.I)‖ : ℝ),
    mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
      exact div_self (norm_ne_zero_iff.2 x.2))⟩, by
    refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun x => ?_) _
    exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 x.2)⟩

theorem angle_point (t : ℝ) : angle (point t) = Circle.exp (t * (2 * Real.pi)) := by
  refine Subtype.ext ?_
  change ((Real.cos (t * (2 * Real.pi)) : ℂ) + Real.sin (t * (2 * Real.pi)) * Complex.I) /
      (‖((Real.cos (t * (2 * Real.pi)) : ℂ) + Real.sin (t * (2 * Real.pi)) * Complex.I)‖ : ℝ) = _
  rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I,
    Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one, Circle.coe_exp]

/-- The diagonal matrix `diag (2, 1/2)`. -/
def stretch : SpecialLinearGroup (Fin 2) ℂ := ⟨!![2, 0; 0, 1 / 2], by simp [det_fin_two]⟩

/-- The representation sending the class of a loop that winds `k` times around the axis to
`diag (2, 1/2) ^ k`. -/
def stretchRep : FundamentalGroup PuncturedHalfSpace (point 0) →*
    SpecialLinearGroup (Fin 2) ℂ :=
  ((zpowersHom _ stretch).comp (Circle.fundamentalGroupEquiv _).toMonoidHom).comp
    (FundamentalGroup.mapOfEq angle
      (show angle (point 0) = Circle.exp 0 by rw [angle_point, zero_mul]))

theorem stretchRep_loop :
    stretchRep (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loop)) = stretch := by
  simp only [stretchRep, MonoidHom.comp_apply]
  rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  have hl : ((loop.map angle.continuous).cast
      (show Circle.exp 0 = angle (point 0) by rw [angle_point, zero_mul]) (show Circle.exp 0 =
        angle (point 0) by rw [angle_point, zero_mul])) = Circle.loop 0 1 := by
    refine Path.ext (funext fun t => ?_)
    change angle (point t) = Circle.exp (0 + ((1 : ℤ) : ℝ) * t * (2 * Real.pi))
    rw [angle_point]
    simp
  rw [hl]
  change stretch ^ Multiplicative.toAdd (Circle.fundamentalGroupEquiv (Circle.exp 0)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)))) = _
  rw [Circle.fundamentalGroupEquiv_loop]
  simp

end PuncturedHalfSpace

end Gauge

end
