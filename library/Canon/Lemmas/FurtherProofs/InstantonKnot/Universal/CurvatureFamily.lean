/-
The curvature of a smooth family of connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.CurvatureForm

/-!
# The curvature of families of connections

The curvature of a connection is a form with two indices.  It depends smoothly on the parameters of
a smooth family of connections, and its derivative is the covariant exterior derivative of the
derivative of the connection.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.isSmoothFamily_curvatureForm`: smoothness.
* `FurtherProofs.InstantonKnot.QuaternionBundle.fderiv_curvature`: the derivative.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

@[simp]
theorem curvatureForm_apply (x : M) (i j : Fin n) : F.curvatureForm A x i j = F.curvature A i j x :=
  rfl

/-- The covariant derivative of a smooth section is smooth. -/
theorem isSmooth_covForm {f : M → ℍ[ℝ]} (hA : F.forms.IsSmooth A) (hf : F.IsSmooth f) :
    F.forms.IsSmooth (F.covForm A f) := by
  have h := (MetricBundle.isSmooth_gradient hf).add
    ((F.isParallelPairing_mul.flip.forms.isSmooth hf hA).sub
      (F.isParallelPairing_mul.forms.isSmooth hf hA))
  exact h

/-- The covariant exterior derivative of a smooth form is smooth. -/
theorem isSmooth_covExtDeriv {a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.forms.IsSmooth A)
    (ha : F.forms.IsSmooth a) : F.forms.forms.IsSmooth fun x =>
      WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => F.covExtDeriv A a i j x := by
  have hm := F.isParallelPairing_mul.forms.flip.forms.flip
  have h1 := ((MetricBundle.isSmooth_gradient ha).add (hm.isSmooth hA ha)).sub
    (F.isParallel_swapForm.isSmooth (hm.isSmooth ha hA))
  refine (congrArg F.forms.forms.IsSmooth (funext fun x => ?_)).mp
    (h1.sub (F.isParallel_swapForm.isSmooth h1))
  ext i : 1
  ext j : 1
  show F.forms.deriv i a x j + A x i * a x j - a x j * A x i -
    (F.forms.deriv j a x i + A x j * a x i - a x i * A x j) = F.covExtDeriv A a i j x
  rw [covExtDeriv, MetricBundle.extDeriv, Ring.lie_def, Ring.lie_def]
  abel

variable [BoundarylessManifold I M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {U : Set P} {p : P} {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **The curvature of a smooth family of connections** is a smooth family. -/
theorem isSmoothFamily_curvatureForm (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B) :
    F.forms.forms.IsSmoothFamily U fun p => F.curvatureForm (B p) := by
  have h1 := (hB.gradient hU).add
    (F.isParallelPairing_mul.forms.flip.forms.flip.isSmoothFamily hB hB)
  have h2 := ((isSmooth_curvatureForm (F := F) MetricBundle.isSmooth_zero).isSmoothFamily.add
    (h1.sub (F.isParallel_swapForm.isSmoothFamily h1)))
  refine h2.congr fun p hp x => ?_
  ext i : 1
  ext j : 1
  refine (curvature_eq ((hB.isSmooth hp).isDiffAt x) i j).trans ?_
  rw [MetricBundle.extDeriv, Ring.lie_def, add_assoc, sub_add_sub_comm]
  rfl

/-- **The derivative of the curvature** is the covariant exterior derivative of the derivative of
the connection. -/
theorem fderiv_curvature [I.Boundaryless] (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
    (hp : p ∈ U) (v : P) (i j : Fin n) (x : M) :
    fderiv ℝ (fun q => F.curvature (B q) i j x) p v =
      F.covExtDeriv (B p) (fun y => fderiv ℝ (fun q => B q y) p v) i j x := by
  have hd (i : Fin n) : HasFDerivAt (fun q => B q x i)
      ((PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) i).comp (fderiv ℝ (fun q => B q x) p)) p :=
    (PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) i : _ →L[ℝ] ℍ[ℝ]).hasFDerivAt.comp p
      (((hB.contDiffOn x).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have h0 : DifferentiableAt ℝ (fun q => F.forms.gradient (B q) x) p :=
    (((hB.gradient hU).contDiffOn x).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have h1 (i : Fin n) : DifferentiableAt ℝ (fun q => F.forms.deriv i (B q) x) p :=
    differentiableWithinAt_univ.1 ((differentiableWithinAt_piLp 2).1 h0.differentiableWithinAt i)
  have hD (i j : Fin n) : HasFDerivAt (fun q => F.forms.deriv i (B q) x j)
      ((PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) j).comp
        (fderiv ℝ (fun q => F.forms.deriv i (B q) x) p)) p :=
    (PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) j : _ →L[ℝ] ℍ[ℝ]).hasFDerivAt.comp p (h1 i).hasFDerivAt
  have h : HasFDerivAt (fun q => F.curvature (B q) i j x) _ p :=
    ((((hD i j).sub (hD j i)).const_add (F.curvature 0 i j x)).add
      (((hd i).mul' (hd j)).sub ((hd j).mul' (hd i)))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq =>
          curvature_eq ((hB.isSmooth hq).isDiffAt x) i j)
  rw [h.fderiv]
  simp [covExtDeriv, MetricBundle.extDeriv, hB.fderiv_deriv hU hp, Ring.lie_def]
  abel

theorem fderiv_curvatureForm [I.Boundaryless] (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
    (hp : p ∈ U) (v : P) (i j : Fin n) (x : M) :
    fderiv ℝ (fun q => F.curvatureForm (B q) x) p v i j =
      F.covExtDeriv (B p) (fun y => fderiv ℝ (fun q => B q y) p v) i j x := by
  rw [← fderiv_curvature hU hB hp]
  have h : DifferentiableAt ℝ (fun q => F.curvatureForm (B q) x) p :=
    (((isSmoothFamily_curvatureForm hU hB).contDiffOn x).contDiffAt
      (hU.mem_nhds hp)).differentiableAt (by simp)
  exact (congrArg (· v) ((PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) j).hasFDerivAt.comp p
    ((PiLp.proj 2 (fun _ : Fin n => PiLp 2 fun _ : Fin n => ℍ[ℝ]) i).hasFDerivAt.comp p
      h.hasFDerivAt)).fderiv).symm

end FurtherProofs.InstantonKnot.QuaternionBundle
