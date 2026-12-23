/-
The self-dual curvature of a connection as a section.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution

/-!
# The self-dual curvature as a section

The self-dual curvature of a smooth connection on a four-manifold is a smooth section of the bundle
of the values of the deformation operator.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.values_read_selfDualCurvature`: the self-dual
  curvature in a gauge.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isSmooth_selfDualCurvature`: smoothness.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open FurtherProofs.PropertyP (selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} [BoundarylessManifold I M]
  {F : QuaternionBundle T} {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

/-- **The self-dual curvature in a gauge.** -/
theorem values_read_selfDualCurvature {k : T.Index} (x : T.piece k) (hA : F.forms.IsDiffAt A x) :
    F.values.read k (selfDualForm (F.selfDualCurvature A)) x = selfDualForm
      (PropertyP.selfDualCurvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A)) x := by
  ext i : 1
  refine (F.values_turn_apply k x _ i).trans (Fin.cases ?_ (fun i => ?_) i)
  · simp [PropertyP.valueTurn, Pi.single_apply, selfDualForm]
  · have h := PropertyP.selfDual_rotated_eq (T.turn_mem k x)
      (F := fun p q => F.turn k x (F.curvature A p q x))
      (fun p q => by rw [F.curvature_swap, map_neg]) i
    have h1 : PropertyP.rotated (T.turn k x) (fun p q => F.turn k x (F.curvature A p q x)) =
        fun i j => PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) i j x :=
      funext fun i => funext fun j => sum_turn_curvature hA i j
    have h2 (j : Fin 3) : PropertyP.selfDual (fun p q => F.turn k x (F.curvature A p q x)) j =
        F.turn k x (F.selfDualCurvature A j x) := (map_add (F.turn k x) _ _).symm
    rw [h1] at h
    simp only [h2] at h
    refine Eq.trans ?_ h.symm
    simp [PropertyP.valueTurn, selfDualForm, Fin.sum_univ_succ]

/-- **The self-dual curvature of a smooth connection is smooth.** -/
theorem isSmooth_selfDualCurvature (hA : F.forms.IsSmooth A) :
    F.values.IsSmooth (selfDualForm (F.selfDualCurvature A)) := fun k x hx => by
  refine ContMDiffAt.contMDiffWithinAt ?_
  have h1 : ContMDiff I 𝓘(ℝ, PropertyP.FormSpace) ∞ (selfDualForm
      (PropertyP.selfDualCurvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A))) := by
    refine (PiLp.contDiff_toLp (n := ∞)).contMDiff.comp (contMDiff_pi_space.2
      (Fin.cases contMDiff_const fun i => ?_))
    have h2 := PropertyP.contMDiff_curvature (T.isLocalFrameOn_gaugeFrame k) (A := F.localForm k A)
      fun i y => isSmoothAt_forms_iff.1 (hA.isSmoothAt y) i
    exact (h2 _ _).add (h2 _ _)
  exact contMDiffAt_subtype_iff.1 ((h1 ⟨x, hx⟩).congr_of_eventuallyEq
    (.of_forall fun y => values_read_selfDualCurvature y (hA.isDiffAt y)))

end FurtherProofs.InstantonKnot.QuaternionBundle
