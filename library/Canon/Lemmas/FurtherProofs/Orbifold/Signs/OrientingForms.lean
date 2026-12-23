/-
Two-forms over four-orbifolds which give self-dual two-forms for all metrics.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FormSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Datum

/-!
# Orienting two-forms

A two-form without zeros whose square is not negative has a self-dual part without zeros, for every
metric.  So it chooses orientations of the linearised equations for all metrics at once.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.IsOrientingForm`: two-forms without zeros whose square is
  not negative.
* `FurtherProofs.Orbifold.IsPulledBackAt`: two-forms which are pulled back, up to a positive
  factor.
* `FurtherProofs.Orbifold.QuaternionBundle.TwoForm.IsPartOf`: the self-dual part, of length one.
-/

open scoped Manifold Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M]

/-- The two-form with the components `a` is smooth and has no zeros, and its square is not
negative. -/
structure MetricFrame.IsOrientingForm (T : MetricFrame I M 4) (a : M → Matrix (Fin 4) (Fin 4) ℝ) :
    Prop where
  isSmooth : (MetricBundle.trivial T ℝ).forms.forms.IsSmooth
    fun x => WithLp.toLp 2 fun i => WithLp.toLp 2 (a x i)
  transpose_eq (x : M) : (a x).transpose = -a x
  nonneg (x : M) : 0 ≤ a x 0 1 * a x 2 3 - a x 0 2 * a x 1 3 + a x 0 3 * a x 1 2
  ne_zero (x : M) : a x ≠ 0

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
  [TopologicalSpace M'] [OrbifoldSpace I' M']

/-- At the point `x` the two-form with the components `b` is a positive multiple of the pull-back of
`a` along `j`. -/
def IsPulledBackAt (T' : MetricFrame I' M' 4) (T : MetricFrame I M 4)
    (j : OpenPartialHomeomorph M' M) (a : M → Matrix (Fin 4) (Fin 4) ℝ) (x : M')
    (b : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ e, IsLift j x e ∧ ∃ c > (0 : ℝ), let B := T'.cover.derivMatrix T.cover e (lift x)
    c • b = B * a (j x) * B.transpose

variable [MeasurableSpace E'] [BorelSpace E'] [I'.Boundaryless] [MeasurableSpace M'] [BorelSpace M']

/-- The self-dual two-form `w` is the self-dual part of the pull-back of `a` along `j`, made of
length one. -/
def QuaternionBundle.TwoForm.IsPartOf {T' : MetricFrame I' M' 4} {F : QuaternionBundle T'}
    (w : F.TwoForm) (T : MetricFrame I M 4) (j : OpenPartialHomeomorph M' M)
    (a : M → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ x ∈ j.source, ∃ b, IsPulledBackAt T' T j a x b ∧ ∀ i, PropertyP.selfDual b i = w.toFun x i

end FurtherProofs.Orbifold
