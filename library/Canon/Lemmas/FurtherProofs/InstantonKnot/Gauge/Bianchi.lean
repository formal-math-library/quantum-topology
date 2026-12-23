/-
The identity of Bianchi on a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Curl
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PieceBracket
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Bianchi
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution

/-!
# The identity of Bianchi

On an oriented Riemannian three-manifold the curvature of a connection is a one-form with values in
the bundle.  By the identity of Bianchi its covariant divergence is zero.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.starCurvature`: the curvature as a one-form.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.isConnection_starCurvature`: it is smooth.
* `FurtherProofs.InstantonKnot.QuaternionBundle.divergence_starCurvature`: the identity of
  Bianchi.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 3} {F : QuaternionBundle T}
  {A : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {k : T.Index}

variable (F A) in
/-- The curvature of the connection `A` as a one-form. -/
def starCurvature (x : M) : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
  WithLp.toLp 2 fun i => F.curvature A (i + 1) (i + 2) x

variable [BoundarylessManifold I M]

/-- The curvature in a gauge. -/
theorem read_starCurvature (hA : F.forms.IsSmooth A) (x : T.piece k) (i : Fin 3) :
    F.forms.read k (F.starCurvature A) x i =
      PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) (i + 1) (i + 2) x := by
  rw [← sum_turn_curvature (hA.isDiffAt _), MetricBundle.read, MetricBundle.forms_turn_apply]
  have h2 := eq_mul_sub_mul_of_mem (T.turn_mem k x) i
  have h3 (i : Fin 3) : F.curvature A i i x = 0 := by
    have h := F.curvature_swap A i i x
    rwa [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h
  simp only [Fin.sum_univ_three, h2, starCurvature, h3, map_zero, smul_zero, Fin.isValue,
    show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
    F.curvature_swap A 1 0 x, F.curvature_swap A 2 1 x, F.curvature_swap A 0 2 x, map_neg]
  module

/-- The curvature of a smooth connection is a smooth form with imaginary values. -/
theorem isConnection_starCurvature (hA : F.IsConnection A) :
    F.IsConnection (F.starCurvature A) := by
  refine ⟨fun k x hx => ContMDiffAt.contMDiffWithinAt ?_, fun x i =>
    re_curvature hA.2 (hA.1.isDiffAt x) _ _⟩
  have h (i : Fin 3) := PropertyP.contMDiff_curvature (T.isLocalFrameOn_gaugeFrame k)
    (A := F.localForm k A) (fun i y => isSmoothAt_forms_iff.1 (hA.1.isSmoothAt y) i) (i + 1) (i + 2)
  exact contMDiffAt_subtype_iff.1 (((PiLp.contDiff_toLp (n := ∞)).contMDiff.comp
    (contMDiff_pi_space.2 h) ⟨x, hx⟩).congr_of_eventuallyEq
      (.of_forall fun y => PiLp.ext (read_starCurvature hA.1 y)))

/-- **The identity of Bianchi**: the covariant divergence of the curvature is zero. -/
theorem divergence_starCurvature (hA : F.IsConnection A) (x : M) :
    F.divergence (F.starCurvature A) x + ∑ i, ⁅A x i, F.starCurvature A x i⁆ = 0 := by
  set k := T.index x
  let y : T.piece k := ⟨x, T.mem_source_index x⟩
  have hw := (isConnection_starCurvature hA).1
  have h1 := (F.recentre hA.1).turn_divergence (k := k) y.2 (a := F.starCurvature A)
    (hw.isDiffAt x)
  have h2 (i : Fin 3) (v : ℍ[ℝ]) : ∑ p, T.turn k x i p • (F.recentre hA.1).form k p x v =
      ⁅F.localForm k A i y, v⁆ := by
    have h (p : Fin 3) : (F.recentre hA.1).form k p x v =
        ⁅F.potential k p x + F.turn k x (A x p), v⁆ := by
      have h' : (F.recentre hA.1).form k p x v =
        F.form k p x v + F.turn k x ⁅A x p, (F.turn k x).symm v⁆ := rfl
      rw [h', F.form_apply, F.turn_lie, LinearIsometryEquiv.apply_symm_apply, Ring.lie_def,
        Ring.lie_def, Ring.lie_def, add_mul, mul_add, add_sub_add_comm]
    simp only [h, localForm, Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_sub,
      Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm]
    rfl
  have h3 (i : Fin 3) :
      frameDeriv (T.gauge k) i (fun y => F.forms.read k (F.starCurvature A) y i) x =
        frameDeriv (T.gaugeFrame k) i (PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k)
          (F.localForm k A) (i + 1) (i + 2)) y := by
    have hd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => F.forms.read k (F.starCurvature A) y i) y :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℍ[ℝ]) i : _ →L[ℝ] ℍ[ℝ]).differentiableAt
        |>.comp_mdifferentiableAt ((MetricBundle.isDiffAt_iff y.2).1 (hw.isDiffAt x))
    rw [← MetricFrame.frameDeriv_gaugeFrame_eq hd i]
    exact congrArg (fun f => frameDeriv (T.gaugeFrame k) i f y)
      (funext fun y => read_starCurvature hA.1 y i)
  have h4 := PropertyP.bianchi (T.isLocalFrameOn_gaugeFrame k) (A := F.localForm k A)
    (fun i x => isSmoothAt_forms_iff.1 (hA.1.isSmoothAt x) i) 0 1 2 y
  rw [← divergence_recentre hA.1]
  refine (F.turn k x).injective (h1.trans ?_)
  have h5 (i : Fin 3) : (F.recentre hA.1).forms.read k (F.starCurvature A) x i =
      PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) (i + 1) (i + 2) y :=
    read_starCurvature hA.1 y i
  rw [map_zero]
  refine (Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·) (congrArg₂ (· + ·) (h3 i)
    (congrArg _ (h5 i))) ((congrArg (fun v => ∑ p, T.turn k x i p • (F.recentre hA.1).form k p x v)
      (h5 i)).trans (h2 i _))).trans ?_
  have h6 (i : Fin 3) : PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) i i y
      = 0 := by
    have h := PropertyP.curvature_neg (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) i i y
    rwa [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h
  have h7 := PropertyP.curvature_neg (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A)
  have h8 (i m : Fin 3) : T.bracket k i i m y = 0 := by linarith [T.bracket_swap k i i m y]
  simp only [Fin.sum_univ_three, T.structureFunction_gaugeFrame, h6, h7 0 1, h7 1 2, h7 2 0, h8,
    T.bracket_swap k 0 1, T.bracket_swap k 1 2, T.bracket_swap k 2 0, smul_zero,
    show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at h4 ⊢
  linear_combination (norm := module) h4

end FurtherProofs.InstantonKnot.QuaternionBundle
