/-
Area forms on the plane, and the one-point group.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian
import Canon.Lemmas.Analysis.AlternatingBilinear
import Canon.Lemmas.Analysis.SobolevCircle.Valued
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Area forms on the plane

A multiple of the area form of the plane by a function is a two-form; it is closed, it is
nondegenerate where the function does not vanish, and it is not smooth if the function jumps.

## Main definitions

* `LoopGauge.areaForm`: the two-form `f dx ∧ dy`.
* `LoopGauge.unitCharts`, `LoopGauge.unitForm`: the one-point group as a Lie group.
-/

open Filter SobolevCircle
open scoped Manifold ContDiff Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace LoopGauge

/-- The determinant of two vectors of the plane. -/
def planeDet : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) -
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- The two-form `f dx ∧ dy` on the plane. -/
def areaForm (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : TangentSpace 𝓘(ℝ, ℝ × ℝ) x [⋀^Fin 2]→L[ℝ] ℝ :=
  show (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ from ContinuousLinearMap.toTwoForm (f x • planeDet)

/-- The values of the area form. -/
theorem areaForm_apply (f : ℝ × ℝ → ℝ) (x u v : ℝ × ℝ) :
    (show (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ from areaForm f x) ![u, v] =
      f x * (u.1 * v.2 - u.2 * v.1) := by
  show ContinuousLinearMap.toTwoForm (f x • planeDet) ![u, v] = _
  rw [ContinuousLinearMap.toTwoForm_apply_pair]
  simp [planeDet]
  ring

/-- Every two-form on the plane is closed. -/
theorem extDeriv_plane (σ : (x : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) x [⋀^Fin 2]→L[ℝ] ℝ) :
    Manifold.extDeriv 𝓘(ℝ, ℝ × ℝ) σ = 0 := by
  have key : ∀ w : Fin 3 → ℝ × ℝ, ¬ LinearIndependent ℝ w := fun w hw => by
    have := hw.fintype_card_le_finrank
    simp at this
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine AlternatingMap.map_linearDependent
    (Manifold.extDeriv 𝓘(ℝ, ℝ × ℝ) σ x).toAlternatingMap (v : Fin 3 → ℝ × ℝ) fun h => ?_
  exact key _ h

/-- An area form with positive density is nondegenerate. -/
theorem eq_zero_of_areaForm {f : ℝ × ℝ → ℝ} (hf : ∀ x, 0 < f x) (x v : ℝ × ℝ)
    (h : ∀ w : ℝ × ℝ, (show (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ from areaForm f x) ![v, w] = 0) : v = 0 := by
  have h1 := h (0, 1)
  have h2 := h (1, 0)
  rw [areaForm_apply] at h1 h2
  simp only [mul_one, mul_zero, sub_zero, zero_sub, mul_eq_zero, (hf x).ne', false_or,
    neg_eq_zero] at h1 h2
  exact Prod.ext h1 h2

/-- The density of a jump, one to the left of the axis and two from there on. -/
def jump (x : ℝ × ℝ) : ℝ := if x.1 < 0 then 1 else 2

/-- The jump is positive. -/
theorem jump_pos (x : ℝ × ℝ) : 0 < jump x := by
  rw [jump]
  split <;> norm_num

/-- An area form with a jump is not smooth. -/
theorem not_isSmoothForm_areaForm_jump :
    ¬ Manifold.IsSmoothForm 𝓘(ℝ, ℝ × ℝ) (areaForm jump) := fun h => by
  have hc : Continuous jump := by
    have h' : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
        (show (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ from areaForm jump x) :=
      (Manifold.isSmoothForm_self_iff _).1 h
    have h'' := (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ
        ![((1 : ℝ), (0 : ℝ)), (0, 1)]).continuous.comp
      h'.continuous
    refine h''.congr fun x => ?_
    exact (areaForm_apply _ _ _ _).trans (by simp)
  have hlim : Tendsto (fun n : ℕ => ((-(1 / ((n : ℝ) + 1)), (0 : ℝ)) : ℝ × ℝ)) atTop (𝓝 (-0, 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.neg.prodMk_nhds tendsto_const_nhds
  have h2 : Tendsto (fun n : ℕ => jump (-(1 / ((n : ℝ) + 1)), 0)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun n => (if_pos ?_).symm
    simp only [Left.neg_neg_iff]
    positivity
  have := tendsto_nhds_unique ((hc.tendsto _).comp hlim) h2
  simp [jump] at this

/-- The functions with values in the zero space form one point. -/
theorem subsingleton_vec {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Subsingleton V] (t : ℝ) : Subsingleton (Vec V t) :=
  have : IsEmpty (Fin (Module.finrank ℝ V)) := by
    rw [Module.finrank_zero_of_subsingleton]
    infer_instance
  ⟨fun _ _ => funext fun i => isEmptyElim i⟩

/-- The charts of the one-point group. -/
@[instance_reducible]
def unitCharts : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Unit := ChartedSpace.ofDiscreteTopology

attribute [local instance] unitCharts

/-- The one-point group is a Lie group. -/
theorem lieGroup_unit : LieGroup (𝓡 0) ∞ Unit :=
  have := IsManifold.of_discreteTopology (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 0)) ∞ (M := Unit)
  { contMDiff_mul := contMDiff_of_subsingleton
    contMDiff_inv := contMDiff_of_subsingleton }

attribute [local instance] lieGroup_unit

/-- The form on the zero Lie algebra of the one-point group. -/
def unitForm : LieGroup.OrthogonalStructure (𝓡 0) Unit where
  form := 0
  nondegenerate := ⟨fun X _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) X 0,
    fun X _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) X 0⟩
  isSymm := ⟨fun _ _ => rfl⟩
  adjoint_invariant _ _ _ := rfl

end LoopGauge
