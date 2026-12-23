/-
The domain of a gauge as a framed manifold.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Basic
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# The domain of a gauge

The domain of a gauge is a manifold with a smooth global frame.  So everything that is known of
framed manifolds applies to it.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.piece`: the domain of a gauge.
* `FurtherProofs.InstantonKnot.MetricFrame.gaugeFrame`: its frame.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.isLocalFrameOn_gaugeFrame`: the frame is smooth.
* `FurtherProofs.InstantonKnot.MetricFrame.frameDeriv_gaugeFrame`: derivatives along it.
-/

open scoped Manifold ContDiff Topology
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

namespace MetricFrame

variable (T : MetricFrame I M n) (k : T.Index)

/-- The domain of a gauge. -/
def piece : Opens M := ⟨T.source k, T.isOpen_source k⟩

/-- The frame of a gauge on its domain. -/
def gaugeFrame (i : Fin n) (x : T.piece k) : TangentSpace I x :=
  (∑ j, T.turn k x i j • T.frame j (x : M) : TangentSpace I (x : M))

/-- **The domain of a gauge is a framed manifold.** -/
theorem isLocalFrameOn_gaugeFrame [FiniteDimensional ℝ E] :
    IsLocalFrameOn I E ∞ (T.gaugeFrame k) univ where
  linearIndependent {x} _ := (T.isLocalFrameOn k).linearIndependent x.2
  generating {x} _ := (T.isLocalFrameOn k).generating x.2
  contMDiffOn i := by
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    have hinv (x : T.piece k) : (mfderiv I I (Subtype.val : T.piece k → M) x).IsInvertible := by
      rw [mfderiv_opens_subtype_val]
      exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
    refine contMDiffOn_univ.2 fun x => ?_
    have h := ContMDiffAt.mpullback_vectorField_preimage (I := I) (I' := I) (n := ∞) (m := ∞)
      (f := (Subtype.val : T.piece k → M)) (x₀ := x)
      (((T.isLocalFrameOn k).contMDiffOn i).contMDiffAt ((T.isOpen_source k).mem_nhds x.2))
      (contMDiff_subtype_val x) (hinv x) (by simp)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    have hy : VectorField.mpullback I I (Subtype.val : T.piece k → M)
        (fun x => ∑ j, T.turn k x i j • T.frame j x) y = T.gaugeFrame k i y := by
      rw [VectorField.mpullback_apply, mfderiv_opens_subtype_val]
      exact congrFun (congrArg DFunLike.coe ContinuousLinearMap.inverse_id) (T.gaugeFrame k i y)
    simp only [hy]

/-- **Derivatives along the frame of a gauge.** -/
theorem frameDeriv_gaugeFrame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V}
    {x : T.piece k} (hf : MDifferentiableAt I 𝓘(ℝ, V) f x) (i : Fin n) :
    frameDeriv (T.gaugeFrame k) i (fun y => f y) x =
      ∑ j, T.turn k x i j • frameDeriv T.frame j f x := by
  have h1 : mfderiv I 𝓘(ℝ, V) (fun y : T.piece k => f y) x = mfderiv I 𝓘(ℝ, V) f (x : M) := by
    have h2 := mfderiv_comp (I' := I) x hf
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    rw [mfderiv_opens_subtype_val] at h2
    exact h2
  unfold frameDeriv gaugeFrame
  rw [h1]
  exact (map_sum (mfderiv I 𝓘(ℝ, V) f (x : M)) _ _).trans
    (Finset.sum_congr rfl fun j _ => map_smul _ _ _)

end MetricFrame

end FurtherProofs.InstantonKnot
