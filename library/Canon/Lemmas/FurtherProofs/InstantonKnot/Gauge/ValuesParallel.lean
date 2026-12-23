/-
The self-dual part of the values of the deformation operator.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Values
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Symbol
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.CoulombPart

/-!
# The self-dual part

The values of the deformation operator of a four-manifold are pairs of a section and a self-dual
form.  The projection to the self-dual form is parallel.

## Main results

* `FurtherProofs.InstantonKnot.IsParallel.comp_symbol`: a symbol followed by a parallel map.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isParallel_selfDualPart`: the projection.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The composition of a parallel symbol with a parallel map. -/
theorem IsParallel.comp_symbol {n : ℕ} {T : MetricFrame I M n} {V W W' : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {F : MetricBundle T V} {F' : MetricBundle T W}
    {F'' : MetricBundle T W'} {L : W →L[ℝ] W'} {γ : Fin n → V →L[ℝ] W} (hL : IsParallel F' F'' L)
    (hγ : IsParallelSymbol F F' γ) : IsParallelSymbol F F'' fun i => L ∘L γ i where
  turn {k x} hk i p := by
    have h := hL.turn hk (γ i p)
    simp only [ContinuousLinearMap.coe_coe] at h
    simp only [ContinuousLinearMap.comp_apply, h, hγ.turn hk, map_sum, map_smul]
  form {k x} hk i j p := by
    have h := hL.form hk i (γ j p)
    simp only [ContinuousLinearMap.coe_coe] at h
    simp only [ContinuousLinearMap.comp_apply, h, hγ.form hk, map_sub, map_sum, map_smul]

/-- **The projection to the self-dual part is parallel.** -/
theorem QuaternionBundle.isParallel_selfDualPart [CompleteSpace E] {T : MetricFrame I M 4}
    (F : QuaternionBundle T) :
    IsParallel F.values F.values (PropertyP.selfDualPart : PropertyP.FormSpace →ₗ[ℝ] _) := by
  set L : PropertyP.FormSpace →L[ℝ] ℍ[ℝ] := PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) 0
  have hL : IsParallel F.values F.toMetricBundle L := F.isParallel_values_proj
  have h (p : PropertyP.FormSpace) :
      PropertyP.selfDualPart p = p - ContinuousLinearMap.adjoint L (L p) :=
    ext_inner_right ℝ fun w => by
      rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
        PropertyP.inner_eq_add_selfDualPart p w]
      exact (add_sub_cancel_left _ _).symm
  exact {
    turn := fun {k x} hk p => by
      have h1 := hL.adjoint.turn hk (L p)
      have h2 := hL.turn hk p
      simp only [ContinuousLinearMap.coe_coe] at h1 h2 ⊢
      rw [h, h, map_sub, h1, h2]
    form := fun {k x} hk i p => by
      have h1 := hL.adjoint.form hk i (L p)
      have h2 := hL.form hk i p
      simp only [ContinuousLinearMap.coe_coe] at h1 h2 ⊢
      rw [h, h, map_sub, h1, h2] }

end FurtherProofs.InstantonKnot
