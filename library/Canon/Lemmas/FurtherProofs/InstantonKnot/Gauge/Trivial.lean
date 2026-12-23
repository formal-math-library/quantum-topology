/-
Functions as sections of trivial bundles.
-/
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Identification

/-!
# Trivial bundles

The sections of a trivial bundle are the functions, and the bundle is flat.  Trivial bundles over
cylinders are trivial, and identifications of manifolds identify trivial bundles.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_eq_const`: functions whose gradient is zero.
* `FurtherProofs.InstantonKnot.MetricBundle.extDeriv_gradient_trivial`: gradients are closed.
* `FurtherProofs.InstantonKnot.MetricBundle.cylinder_trivial`,
  `FurtherProofs.InstantonKnot.MetricFrame.IsIdentification.trivial`: cylinders and
  identifications.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {f : M → V} {x : M}

namespace MetricBundle

/-- **A function whose gradient is zero** is constant. -/
theorem exists_eq_const [ConnectedSpace M] (hf : ContMDiff I 𝓘(ℝ, V) ∞ f)
    (h : (trivial T V).gradient f = 0) : ∃ r, f = fun _ => r := by
  have h1 (x : M) (j : Fin n) : frameDeriv T.frame j f x = 0 :=
    (deriv_trivial j f x).symm.trans
      (congrArg (fun a : PiLp 2 fun _ : Fin n => V => a j) (congrFun h x))
  have h2 (x : M) : mfderiv I 𝓘(ℝ, V) f x = 0 := by
    refine ContinuousLinearMap.coe_injective
      (((T.isLocalFrameOn _).toBasisAt (T.mem_source_index x)).ext fun i => ?_)
    rw [IsLocalFrameOn.toBasisAt_coe, ContinuousLinearMap.coe_coe, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul]
    exact (congrArg (fun v : V => T.turn (T.index x) x i j • v) (h1 x j)).trans (smul_zero _)
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  exact ⟨f x, funext fun y => eq_of_mfderiv_eq_zero_of_isPreconnected isOpen_univ
    isPreconnected_univ (fun z _ => hf.mdifferentiable (by simp) z) (fun z _ => h2 z) (mem_univ y)
    (mem_univ x)⟩

/-- The trivial bundle over a cylinder. -/
theorem cylinder_trivial : (trivial T V).cylinder = trivial T.cylinder V := by
  unfold cylinder
  congr
  funext k i
  exact Fin.cases rfl (fun _ => rfl) i

variable [FiniteDimensional ℝ V]

/-- The trivial bundle is flat. -/
theorem curvatureMap_trivial (i j : Fin n) (x : M) : (trivial T V).curvatureMap i j x = 0 := by
  have h (k : T.Index) (i : Fin n) : (trivial T V).gaugeForm k i = fun _ => 0 := by
    funext y
    ext
    simp [gaugeForm_apply]
  have h1 (k : T.Index) (i j : Fin n) : (trivial T V).gaugeCurvature k i j x = 0 := by
    simp [gaugeCurvature, h, frameDeriv_fun_const, Ring.lie_def]
  ext
  simp [curvatureMap, h1]

/-- **Gradients are closed.** -/
theorem extDeriv_gradient_trivial [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    (hf : ContMDiffAt I 𝓘(ℝ, V) ∞ f x) (i j : Fin n) :
    (trivial T V).extDeriv ((trivial T V).gradient f) i j x = 0 := by
  rw [extDeriv_gradient (isSmoothAt_trivial.2 hf), curvatureMap_trivial]
  rfl

end MetricBundle

/-- **Trivial bundles are identified.** -/
theorem MetricFrame.IsIdentification.trivial {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {T' : MetricFrame J N n}
    {j : OpenPartialHomeomorph N M} (h : T'.IsIdentification T j) :
    (MetricBundle.trivial T' V).IsIdentification (MetricBundle.trivial T V) j where
  toIsIdentification := h
  contMDiffAt_transition _ _ _ := contMDiffAt_const (c := ContinuousLinearMap.id ℝ V)
  transition_form {k l x} i p _ _ _ := by
    have h1 : (MetricBundle.trivial T' V).transition (MetricBundle.trivial T V) j k l =
      fun _ => .id ℝ V := rfl
    simp [h1, frameDeriv_fun_const]

end FurtherProofs.InstantonKnot
