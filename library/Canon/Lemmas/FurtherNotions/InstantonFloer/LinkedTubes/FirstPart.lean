/-
Solutions of the equation of the extended Hessian of a flat connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CovariantDivergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Extended
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Perturbed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Test

/-!
# The first part of a solution

The extended Hessian of a flat connection carries a pair `(f, a)` to the divergence of `a` and the
one-form `*da - df`.  If the second part of the image is orthogonal to the exact one-forms and the
first part vanishes, then so does `f`.

The Hessian of a perturbation whose gradient vanishes gives such right hand sides.

## Main results

* `FurtherNotions.InstantonFloer.LinkedTubes.fst_eq_zero_of_hessian`: the theorem.
* `FurtherNotions.InstantonFloer.LinkedTubes.integral_inner_hessianTerm_covForm`: the right hand sides.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory FurtherProofs.InstantonKnot

noncomputable section

namespace FurtherNotions.InstantonFloer.LinkedTubes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **The first part of a solution** of the equation of the extended Hessian of a flat connection
vanishes, if the right hand side is orthogonal to the exact one-forms. -/
theorem fst_eq_zero_of_hessian (hA : F.IsConnection A)
    (hc : ∀ i x, F.curvature A (i + 1) (i + 2) x = 0)
    (hi : Function.Injective (F.hessian hA.1)) {v r : SmoothSection F.imaginaryPairs}
    (h : F.hessian hA.1 v = r) (h0 : ∀ x, (r x).1.fst = 0)
    (hr : ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) →
      ∫ x, ⟪(r x).1.snd, F.covForm A f x⟫ ∂T.volume = 0) (x : N) : (v x).1.fst = 0 := by
  have hf := QuaternionBundle.isSmooth_imaginaryPairs.1 v.isSmooth
  set f : N → ℍ[ℝ] := fun x => (v x).1.fst
  let g : SmoothSection F.imaginaryPairs := .mk _ (fun x => ⟨WithLp.toLp 2 (f x, 0), (v x).2.1,
    zero_mem _⟩) (QuaternionBundle.isSmooth_imaginaryPairs.2 ⟨hf.1, MetricBundle.isSmooth_zero⟩)
  set w := F.hessian hA.1 g
  have h1 (i j : Fin 3) (x : N) : F.forms.deriv i 0 x j = 0 := by
    have h := F.forms.deriv_const_smul (f := 0) (i := i) (MetricBundle.isSmooth_zero.isDiffAt x) 0
    simp only [zero_smul] at h
    exact congrArg (fun a => a j) h
  have h2 : (fun y => (g y).1.snd) = 0 := rfl
  have hw1 : (fun x => (w x).1.fst) = 0 := funext fun x => by
    refine (QuaternionBundle.hessian_fst hA.1 g x).trans ?_
    have h3 (i : Fin 3) : (g x).1.snd i = 0 := rfl
    simp [h2, MetricBundle.divergence, h1, h3, Ring.lie_def]
  have hw2 : (fun x => (w x).1.snd) = (-1 : ℝ) • F.covForm A f :=
      funext fun x => PiLp.ext fun i => by
    refine (QuaternionBundle.hessian_snd hA.1 g x i).trans ?_
    have h3 (i : Fin 3) : (g x).1.snd i = 0 := rfl
    have h4 : (fun y => (g y).1.fst) = f := rfl
    simp [h2, QuaternionBundle.covExtDeriv, MetricBundle.extDeriv, h1, h3, h4, Ring.lie_def]
  have hw3 (x : N) : (F.hessian hA.1 w x).1.snd = 0 := PiLp.ext fun i => by
    refine (QuaternionBundle.hessian_snd hA.1 w x i).trans ?_
    have h3 : F.covForm A 0 x = 0 := by
      have h := congrFun (F.covForm_smul A (φ := 0) MetricBundle.isSmooth_zero 0) x
      simpa using h
    rw [hw2, hw1, QuaternionBundle.covExtDeriv_smul
      ((QuaternionBundle.isSmooth_covForm hA.1 hf.1).isDiffAt x),
      QuaternionBundle.covExtDeriv_covForm (hA.1.isDiffAt x) (hf.1.isSmoothAt x), hc, h3]
    simp [Ring.lie_def]
  have h3 : ⟪w, w⟫ = 0 := by
    have h4 := QuaternionBundle.isSymmetric_hessian hA.1 v w
    have h5 := QuaternionBundle.isSymmetric_hessian hA.1 g w
    have h6 : ⟪v, F.hessian hA.1 w⟫ = ⟪g, F.hessian hA.1 w⟫ := by
      rw [SmoothSection.inner_def, SmoothSection.inner_def]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      show ⟪(v x).1.fst, (F.hessian hA.1 w x).1.fst⟫ + ⟪(v x).1.snd, (F.hessian hA.1 w x).1.snd⟫ =
        ⟪(v x).1.fst, (F.hessian hA.1 w x).1.fst⟫ + ⟪(g x).1.snd, (F.hessian hA.1 w x).1.snd⟫
      rw [hw3, inner_zero_right, inner_zero_right]
    refine h5.trans (h6.symm.trans (h4.symm.trans ?_))
    rw [h, SmoothSection.inner_def, ← neg_eq_zero, ← hr f hf.1 fun x => (v x).2.1, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show -(⟪(r x).1.fst, (w x).1.fst⟫ + ⟪(r x).1.snd, (w x).1.snd⟫) = _
    rw [h0, inner_zero_left, congrFun hw2 x]
    simp
  have h4 : g = 0 := hi ((inner_self_eq_zero.1 h3).trans (map_zero _).symm)
  exact congrArg (fun u : SmoothSection F.imaginaryPairs => (u x).1.fst) h4

/-- **The Hessian of a perturbation** whose gradient vanishes is orthogonal to the exact one-forms.
-/
theorem integral_inner_hessianTerm_covForm {S : SliceTerm F} (hA : F.IsConnection A)
    (h0 : ∀ x, S.toFun A x = 0) (w : SmoothSection F.imaginaryPairs) {f : N → ℍ[ℝ]}
    (hf : F.IsSmooth f) (hf0 : ∀ x, (f x).re = 0) :
    ∫ x, ⟪(S.hessianTerm hA w x).1.snd, F.covForm A f x⟫ ∂T.volume = 0 := by
  refine (S.integral_inner_deriv hA (isConnection_snd w) (hA.covForm hf hf0)).trans
    (integral_eq_zero_of_ae (ae_of_all _ fun x => ?_))
  have h : S.deriv A (F.covForm A f) x = 0 := PiLp.ext fun i => by
    rw [S.deriv_covForm hA hf hf0, h0]
    simp [Ring.lie_def]
  exact (congrArg (⟪_, ·⟫) h).trans (inner_zero_right _)

end FurtherNotions.InstantonFloer.LinkedTubes
