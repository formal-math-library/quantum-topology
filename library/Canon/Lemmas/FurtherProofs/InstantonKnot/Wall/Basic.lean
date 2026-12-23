/-
Line bundles of constant curvature over the product of a surface and a plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Riemann
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Values
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Operator

/-!
# Line bundles of constant curvature

Four-manifolds which are locally the product of a surface of constant curvature and a flat plane,
such as the product of a round sphere and a flat torus, and bundles over them whose curvature is a
constant combination of the area forms of the two factors.

## Main definitions

* `FurtherProofs.InstantonKnot.planeForm`: the area form of a coordinate plane.
* `FurtherProofs.InstantonKnot.MetricFrame.IsSurfaceTimesPlane`: the manifolds.
* `FurtherProofs.InstantonKnot.MetricBundle.HasConstantCurvature`: the bundles.
* `FurtherProofs.InstantonKnot.MetricBundle.formDeformation`: the operator `(d*, d⁺)` on one-forms
  with values in a bundle.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The area form of the plane of the coordinates `a` and `b`. -/
def planeForm (a b : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.single a b 1 - Matrix.single b a 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The last two vectors of the frame are parallel, and the surfaces orthogonal to them have the
curvature `κ`. -/
structure MetricFrame.IsSurfaceTimesPlane (T : MetricFrame I M 4) (κ : ℝ) : Prop where
  turn {k : T.Index} {x : M} (hk : x ∈ T.source k) (i : Fin 4) {j : Fin 4} (hj : 2 ≤ j) :
    T.turn k x i j = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
  connection {k : T.Index} {x : M} (hk : x ∈ T.source k) (i m : Fin 4) {j : Fin 4} (hj : 2 ≤ j) :
    T.connection k i x j m = 0
  riemann {k : T.Index} {x : M} (hk : x ∈ T.source k) (i j : Fin 4) :
    T.riemann k i j x = (κ * planeForm 0 1 i j) • planeForm 0 1

omit [FiniteDimensional ℝ E] in
/-- The rotations from the frame to the gauges turn the first plane. -/
theorem MetricFrame.IsSurfaceTimesPlane.exists_turn_eq {κ : ℝ} (hT : T.IsSurfaceTimesPlane κ)
    {k : T.Index} {x : M} (hk : x ∈ T.source k) : ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      T.turn k x = !![a, -b, 0, 0; b, a, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  have h1 := T.turn_mul_transpose k x
  have h2 := (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k x)).2
  have ht (i : Fin 4) : T.turn k x i 2 = (1 : Matrix (Fin 4) (Fin 4) ℝ) i 2 ∧
    T.turn k x i 3 = (1 : Matrix (Fin 4) (Fin 4) ℝ) i 3 := ⟨hT.turn hk i le_rfl,
      hT.turn hk i (by decide)⟩
  generalize T.turn k x = t at *
  have h3 (i : Fin 4) := congrFun (congrFun h1 i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, (ht _).1, (ht _).2] at h3
  have h00 := h3 0
  have h11 := h3 1
  have h22 := h3 2
  have h33 := h3 3
  simp at h00 h11 h22 h33
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, ht] at h2
  rw [mul_self_add_mul_self_eq_zero] at h22 h33
  have h4 : (t 0 0 - t 1 1) * (t 0 0 - t 1 1) + (t 0 1 + t 1 0) * (t 0 1 + t 1 0) = 0 := by
    linear_combination h00 + h11 - 2 * h2
  obtain ⟨h5, h6⟩ := mul_self_add_mul_self_eq_zero.1 h4
  have h7 : t 1 1 = t 0 0 := by linear_combination -h5
  have h8 : t 0 1 = -t 1 0 := by linear_combination h6
  refine ⟨t 0 0, t 1 0, by rw [h8] at h00; linear_combination h00, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ht, h22, h33, h7, h8]

/-- The map `n` is a parallel complex structure of the bundle, and the curvature is `c₁ n` on the
first two vectors of the frame and `-c₂ n` on the last two. -/
structure MetricBundle.HasConstantCurvature (F : MetricBundle T V) (n : V →ₗ[ℝ] V) (c₁ c₂ : ℝ) :
    Prop where
  isParallel : IsParallel F F n
  apply_apply (p : V) : n (n p) = -p
  inner_apply (p q : V) : ⟪n p, q⟫ = -⟪p, n q⟫
  gaugeCurvature {k : T.Index} {x : M} (hk : x ∈ T.source k) (i j : Fin 4) (p : V) :
    F.gaugeCurvature k i j x p = (c₁ * planeForm 0 1 i j - c₂ * planeForm 2 3 i j) • n p

/-- The operator `(d*, d⁺)` on one-forms with values in a bundle. -/
def MetricBundle.formDeformation [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    [BorelSpace M] (F : MetricBundle T V) :
    F.forms.jets →L[ℝ] Lp (PiLp 2 fun _ : Fin 4 => V) 2 T.volume :=
  F.forms.diracOperator (valueSymbol V) 0

end FurtherProofs.InstantonKnot
