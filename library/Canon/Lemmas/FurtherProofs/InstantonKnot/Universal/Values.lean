/-
The values of the universal classes on tangent vectors at an irreducible connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Horizontal
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SlantForm

/-!
# Values of the universal classes

The square of the curvature of the universal connection gives forms on the irreducible connections
of a closed manifold: a two-form for each field of bivectors, and at each point of the manifold a
four-form.  Their values on tangent vectors are those of the horizontal parts, and along smooth
families they are the forms of the connection which the horizontal vectors give.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.surfaceValue`: the two-form.
* `FurtherProofs.InstantonKnot.QuaternionBundle.pointValue`: the four-form.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.slantForm_gaugeForm`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.pointForm_gaugeForm`: the values on families.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Module Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

section Definitions

variable (F : QuaternionBundle T) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ])

/-- The curvature of the horizontal vectors on the horizontal parts of the tangent vectors `b` and
`c`. -/
def horizontalCurvature (b c : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : M → ℍ[ℝ] :=
  F.verticalCurvature A (F.horizontalPart A b) (F.horizontalPart A c)

/-- The value at the connection `A` and the point `x` of the four-form for the point on four tangent
vectors. -/
def pointValue (b : Fin 4 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : M) : ℝ :=
  ⟪F.horizontalCurvature A (b 0) (b 1) x, F.horizontalCurvature A (b 2) (b 3) x⟫ -
    ⟪F.horizontalCurvature A (b 0) (b 2) x, F.horizontalCurvature A (b 1) (b 3) x⟫ +
      ⟪F.horizontalCurvature A (b 0) (b 3) x, F.horizontalCurvature A (b 1) (b 2) x⟫

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The value at the connection `A` of the two-form for the field `β` on two tangent vectors. -/
def surfaceValue (β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ)
    (b c : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : ℝ :=
  ∫ x, ∑ i, ∑ j, β x i j * (⟪F.horizontalCurvature A b c x, F.curvature A i j x⟫ -
    2 * ⟪F.horizontalPart A b x i, F.horizontalPart A c x j⟫) ∂T.volume

end Definitions

variable [T.HasGreen] [I.Boundaryless] {F : QuaternionBundle T} {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P} {p : P}
  {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
  (hB0 : ∀ p ∈ U, ∀ x i, (B p x i).re = 0) (hirr : ∀ p ∈ U, F.IsIrreducible (B p)) (hp : p ∈ U)
include hU hB hB0 hirr hp

/-- **The two-form along a family** is that of the connection given by the horizontal vectors. -/
theorem slantForm_gaugeForm [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    (β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) (v w : P) :
    F.slantForm β B (F.gaugeForm B) p v w = F.surfaceValue (B p) β
      (fun x => fderiv ℝ (fun q => B q x) p v) fun x => fderiv ℝ (fun q => B q x) p w := by
  have h := localCurvature_gaugeForm hU hB hB0 hirr hp v w
  have h1 := mixedCurvature_gaugeForm hU hB hB0 hirr hp
  simp only [slantForm, congrFun h, h1]
  rfl

/-- **The four-form along a family.** -/
theorem pointForm_gaugeForm (v : Fin 4 → P) (x : M) :
    pointForm (fun q => F.gaugeForm B q x) p (v 0) (v 1) (v 2) (v 3) =
      F.pointValue (B p) (fun i x => fderiv ℝ (fun q => B q x) p (v i)) x := by
  have h v w := congrFun (localCurvature_gaugeForm hU hB hB0 hirr hp v w) x
  simp only [pointForm, h]
  rfl

end FurtherProofs.InstantonKnot.QuaternionBundle
