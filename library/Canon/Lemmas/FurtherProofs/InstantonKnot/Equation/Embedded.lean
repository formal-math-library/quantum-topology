/-
Products of sections of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Embedding
import Mathlib.MeasureTheory.Function.Holder

/-!
# Products of sections of class `L²_1`

If the sections of class `L²_1` of a bundle lie in `L⁴`, every bilinear map of the fibre gives a
bounded bilinear map with values in `L²`.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.jetProduct hC B`: the products with `B`.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.coeFn_jetProduct`: their values.
* `FurtherProofs.InstantonKnot.MetricBundle.norm_jetProduct_le`: their bound.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

private instance : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : MetricBundle T V} {C : ℝ≥0} (hC : F.IsEmbedded C)

/-- The products of sections of class `L²_1` with a bilinear map `B` of the fibre. -/
def jetProduct (B : V →L[ℝ] V →L[ℝ] W) : F.jets →L[ℝ] F.jets →L[ℝ] Lp W 2 T.volume :=
  (B.holderL T.volume 4 4 2).bilinearComp hC.value hC.value

theorem coeFn_jetProduct (B : V →L[ℝ] V →L[ℝ] W) (J K : F.jets) :
    jetProduct hC B J K =ᵐ[T.volume] fun x => B (F.jetValue J x) (F.jetValue K x) := by
  filter_upwards [B.coeFn_holder (r := 2) (hC.value J) (hC.value K), hC.coeFn_value J,
    hC.coeFn_value K] with x h1 h2 h3
  rw [← h2, ← h3]
  exact h1

theorem norm_jetProduct_le (B : V →L[ℝ] V →L[ℝ] W) : ‖jetProduct hC B‖ ≤ ‖B‖ * C ^ 2 := by
  have h (J : F.jets) : ‖hC.value J‖ ≤ C * ‖J‖ :=
    hC.value.le_of_opNorm_le hC.norm_value_le J
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun J K => ?_
  calc ‖jetProduct hC B J K‖ ≤ ‖B‖ * ‖hC.value J‖ * ‖hC.value K‖ :=
        B.norm_holder_apply_apply_le _ _
    _ ≤ ‖B‖ * (C * ‖J‖) * (C * ‖K‖) := by gcongr <;> exact h _
    _ = ‖B‖ * C ^ 2 * ‖J‖ * ‖K‖ := by ring

end FurtherProofs.InstantonKnot.MetricBundle
