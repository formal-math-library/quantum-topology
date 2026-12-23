/-
Metrics whose matrices are products.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.One

/-!
# Products of metrics

Two metrics on a manifold which are given by matrices in the frames have a product.  Where one of
them is that of the frames it is the other one.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.instMul`: the product.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.mul`: products of smooth families.
-/

open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- The matrices of a product in a gauge. -/
private theorem Stretch.turned_mul (G G' : T.Stretch) (k : T.Index) (x : M) (i j : Fin n) :
    (T.turn k x * (G.toFun x * G'.toFun x) * (T.turn k x).transpose) i j =
      ∑ l, G.turned k x i l * G'.turned k x l j := by
  rw [← Matrix.mul_apply, turned, turned]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (T.turn k x).transpose, transpose_mul_of_mem (T.turn_mem k x), one_mul]

instance Stretch.instMul : Mul T.Stretch where
  mul G G' :=
    { toFun x := G.toFun x * G'.toFun x
      det_pos x := by
        rw [Matrix.det_mul]
        exact mul_pos (G.det_pos x) (G'.det_pos x)
      contMDiffOn k i j := by
        simp_rw [G.turned_mul G']
        exact contMDiffOn_finsetSum fun l _ =>
          (G.contMDiffOn_turned k i l).mul (G'.contMDiffOn_turned k l j) }

@[simp]
theorem Stretch.mul_toFun (G G' : T.Stretch) (x : M) :
    (G * G').toFun x = G.toFun x * G'.toFun x := rfl

/-- **Products of smooth families** of metrics. -/
theorem IsSmoothFamily.mul {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G G' : P → T.Stretch} (hG : IsSmoothFamily G) (hG' : IsSmoothFamily G') :
    IsSmoothFamily fun s => G s * G' s := fun k i j =>
  (contMDiffOn_finsetSum fun l _ => (hG k i l).mul (hG' k l j)).congr fun z _ =>
    (G z.1).turned_mul (G' z.1) k z.2 i j

end FurtherProofs.InstantonKnot.MetricFrame
