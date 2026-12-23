/-
The curvature of a connection as a smooth two-form.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution

/-!
# The curvature as a two-form

The curvature of a connection is a one-form with values in the one-forms.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.curvatureForm`: the curvature as a two-form.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.isSmooth_curvatureForm`: it is smooth.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- The curvature as a one-form with values in the one-forms. -/
def curvatureForm (F : QuaternionBundle T) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : M) :
    PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => F.curvature A i j x

variable [BoundarylessManifold I M] {F : QuaternionBundle T}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The curvature in a gauge. -/
theorem forms_read_curvatureForm {k : T.Index} (x : T.piece k) (hA : F.forms.IsDiffAt A x)
    (i j : Fin n) : F.forms.forms.read k (F.curvatureForm A) x i j =
      PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) i j x := by
  have h1 : F.forms.forms.read k (F.curvatureForm A) x i =
    ∑ p, T.turn k x i p • F.forms.turn k x (F.curvatureForm A x p) := rfl
  have h2 (p : Fin n) : F.forms.turn k x (F.curvatureForm A x p) j =
    ∑ q, T.turn k x j q • F.turn k x (F.curvature A p q x) := rfl
  rw [← sum_turn_curvature hA, h1]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, h2, Finset.smul_sum, smul_smul]

/-- **The curvature of a smooth connection is smooth.** -/
theorem isSmooth_curvatureForm (hA : F.forms.IsSmooth A) :
    F.forms.forms.IsSmooth (F.curvatureForm A) := fun k x hx => by
  refine ContMDiffAt.contMDiffWithinAt ?_
  have h1 := PropertyP.contMDiff_curvature (T.isLocalFrameOn_gaugeFrame k) (A := F.localForm k A)
    fun i y => isSmoothAt_forms_iff.1 (hA.isSmoothAt y) i
  have h2 : ContMDiff I 𝓘(ℝ, PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℍ[ℝ]) ∞
      fun y : T.piece k => F.forms.forms.read k (F.curvatureForm A) y := by
    refine ((PiLp.contDiff_toLp (n := ∞)).contMDiff.comp (contMDiff_pi_space.2 fun i =>
      (PiLp.contDiff_toLp (n := ∞)).contMDiff.comp (contMDiff_pi_space.2 fun j => h1 i j))).congr
        fun y => ?_
    exact PiLp.ext fun i => PiLp.ext fun j => forms_read_curvatureForm y (hA.isDiffAt y) i j
  exact contMDiffAt_subtype_iff.1 (h2 ⟨x, hx⟩)

end FurtherProofs.InstantonKnot.QuaternionBundle
