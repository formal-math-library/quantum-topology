/-
The exterior derivative of the form which belongs to a section between two connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Defect
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel

/-!
# The form of a section between two connections

Let `h = ∇f + A f - f B` be the defect of the section `f` between the connections `A` and `B`.  The
form `f* h` generalises the difference of `B` and the transform of `A` by `f`, which it is for
sections of norm one.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.isSmooth_defect`: the defect is smooth.
* `FurtherProofs.InstantonKnot.QuaternionBundle.covExtDeriv_star_mul_defect`: the exterior
  derivative of the form `f* h`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {a b : M → PiLp 2 fun _ : Fin n => V} {x : M}

theorem extDeriv_add (ha : F.forms.IsDiffAt a x) (hb : F.forms.IsDiffAt b x) (i j : Fin n) :
    F.extDeriv (fun y => a y + b y) i j x = F.extDeriv a i j x + F.extDeriv b i j x := by
  rw [extDeriv, deriv_add ha hb, deriv_add ha hb, PiLp.add_apply, PiLp.add_apply, extDeriv,
    extDeriv]
  abel

theorem extDeriv_sub (ha : F.forms.IsDiffAt a x) (hb : F.forms.IsDiffAt b x) (i j : Fin n) :
    F.extDeriv (fun y => a y - b y) i j x = F.extDeriv a i j x - F.extDeriv b i j x := by
  rw [extDeriv, deriv_sub ha hb, deriv_sub ha hb, PiLp.sub_apply, PiLp.sub_apply, extDeriv,
    extDeriv]
  abel

end MetricBundle

namespace QuaternionBundle

variable {F : QuaternionBundle T} {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f : M → ℍ[ℝ]} {x : M}

omit [FiniteDimensional ℝ E] in
/-- The defect as a sum of forms. -/
private theorem defect_eq (A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (f : M → ℍ[ℝ]) :
    F.defect A B f = fun y => F.gradient f y + mapForm n ((LinearMap.mul ℝ ℍ[ℝ]).flip (f y)) (A y) -
      mapForm n (LinearMap.mul ℝ ℍ[ℝ] (f y)) (B y) := rfl

theorem isSmooth_defect (hA : F.forms.IsSmooth A) (hB : F.forms.IsSmooth B) (hf : F.IsSmooth f) :
    F.forms.IsSmooth (F.defect A B f) := by
  rw [defect_eq]
  exact ((MetricBundle.isSmooth_gradient hf).add
    (F.isParallelPairing_mul.flip.forms.isSmooth hf hA)).sub
      (F.isParallelPairing_mul.forms.isSmooth hf hB)

theorem isDiffAt_defect (hA : F.forms.IsDiffAt A x) (hB : F.forms.IsDiffAt B x)
    (hf : F.IsSmoothAt f x) : F.forms.IsDiffAt (F.defect A B f) x := by
  rw [defect_eq]
  exact (hf.gradient.isDiffAt.add
    (F.isParallelPairing_mul.flip.forms.isDiffAt hf.isDiffAt hA)).sub
      (F.isParallelPairing_mul.forms.isDiffAt hf.isDiffAt hB)

variable [BoundarylessManifold I M]

/-- The exterior derivative of the defect. -/
theorem extDeriv_defect (hA : F.forms.IsDiffAt A x) (hB : F.forms.IsDiffAt B x)
    (hf : F.IsSmoothAt f x) (i j : Fin n) : F.extDeriv (F.defect A B f) i j x =
      ⁅F.curvature 0 i j x, f x⁆ +
        (A x j * F.deriv i f x - A x i * F.deriv j f x + F.extDeriv A i j x * f x) -
        (F.deriv i f x * B x j - F.deriv j f x * B x i + f x * F.extDeriv B i j x) := by
  have hfd := hf.isDiffAt
  have h1 : F.forms.IsDiffAt (fun y => mapForm n ((LinearMap.mul ℝ ℍ[ℝ]).flip (f y)) (A y)) x :=
    F.isParallelPairing_mul.flip.forms.isDiffAt hfd hA
  have h2 : F.forms.IsDiffAt (fun y => mapForm n (LinearMap.mul ℝ ℍ[ℝ] (f y)) (B y)) x :=
    F.isParallelPairing_mul.forms.isDiffAt hfd hB
  have h3 : F.extDeriv (F.gradient f) i j x = ⁅F.curvature 0 i j x, f x⁆ := by
    have h := covExtDeriv_covForm (F := F) (A := 0) (MetricBundle.isSmooth_zero.isDiffAt x) hf i j
    rwa [covExtDeriv_zero, covForm_zero] at h
  rw [defect_eq, MetricBundle.extDeriv_sub (hf.gradient.isDiffAt.add h1) h2,
    MetricBundle.extDeriv_add hf.gradient.isDiffAt h1, h3]
  have h4 := F.isParallelPairing_mul.flip.extDeriv hfd hA (i := i) (j := j)
  have h5 := F.isParallelPairing_mul.extDeriv hfd hB (i := i) (j := j)
  simp only [LinearMap.flip_apply, LinearMap.mul_apply'] at h4 h5
  exact congrArg₂ (· - ·) (congrArg₂ (· + ·) rfl h4) h5

/-- **The exterior derivative of the form `f* h`.** -/
theorem covExtDeriv_star_mul_defect (hA : F.forms.IsDiffAt A x) (hB : F.forms.IsDiffAt B x)
    (hA0 : ∀ i, (A x i).re = 0) (hB0 : ∀ i, (B x i).re = 0) (hf : F.IsSmoothAt f x) (i j : Fin n) :
    F.covExtDeriv B (fun y => WithLp.toLp 2 fun k => star (f y) * F.defect A B f y k) i j x =
      star (F.defect A B f x i) * F.defect A B f x j -
        star (F.defect A B f x j) * F.defect A B f x i +
        star (f x) * (F.curvature A i j x * f x - f x * F.curvature B i j x) := by
  have hst : F.IsDiffAt (fun y => star (f y)) x := F.isParallel_star.isDiffAt hf.isDiffAt
  have h1 := F.isParallelPairing_mul.extDeriv hst (isDiffAt_defect hA hB hf) (i := i) (j := j)
  have h2 : ∀ k, F.deriv k (fun y => star (f y)) x = star (F.deriv k f x) := fun k =>
    F.isParallel_star.deriv hf.isDiffAt k
  have h3 : ∀ k, star (F.deriv k f x) = star (F.defect A B f x k) + star (f x) * A x k -
      B x k * star (f x) := fun k => by
    simp only [defect_apply, star_add, star_sub, star_mul, Quaternion.star_eq_neg.2 (hA0 k),
      Quaternion.star_eq_neg.2 (hB0 k)]
    noncomm_ring
  simp only [LinearMap.mul_apply', h2, h3, extDeriv_defect hA hB hf] at h1
  rw [covExtDeriv]
  refine (congrArg₂ (· - ·) (congrArg₂ (· + ·) h1 rfl) rfl).trans ?_
  rw [curvature_eq hA, curvature_eq hB]
  simp only [defect_apply, Ring.lie_def]
  noncomm_ring

end QuaternionBundle

end FurtherProofs.InstantonKnot
