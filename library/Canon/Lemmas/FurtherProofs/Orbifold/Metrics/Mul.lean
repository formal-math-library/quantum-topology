/-
Metrics of an orbifold whose matrices are products.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Mul
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Family

/-!
# Products of metrics of an orbifold

Two metrics of an orbifold which are given by matrices in the frames have a product.  Where one of
them is that of the frames it is the other one.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.Stretch.instMul`: the product.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily.mul`: products of smooth families.
-/

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

instance Stretch.instMul : Mul T.Stretch where
  mul G G' :=
    { toFun x := G.toFun x * G'.toFun x
      det_pos x := by
        rw [Matrix.det_mul]
        exact mul_pos (G.det_pos x) (G'.det_pos x)
      contMDiffOn := (G.cover * G'.cover).contMDiffOn }

@[simp]
theorem Stretch.mul_toFun (G G' : T.Stretch) (x : X) :
    (G * G').toFun x = G.toFun x * G'.toFun x := rfl

/-- **Products of smooth families** of metrics. -/
theorem IsSmoothFamily.mul {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G G' : P → T.Stretch} (hG : IsSmoothFamily G) (hG' : IsSmoothFamily G') :
    IsSmoothFamily fun s => G s * G' s :=
  (InstantonKnot.MetricFrame.IsSmoothFamily.mul hG hG' :)

end FurtherProofs.Orbifold.MetricFrame
