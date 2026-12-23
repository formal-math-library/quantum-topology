/-
Layers of loops with non-negative functions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.GradientBound
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Function

/-!
# Non-negative functions of the holonomy

The mean of `1 - re h` for the holonomies `h` round the loops of a layer is non-negative, and it
bounds the square of its gradient.

## Main results

* `FurtherProofs.PropertyP.LoopLayer.hasGradientBound`: the bound.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {e : Fin 3 → (x : N) → TangentSpace I x} {G : Type*} [Group G] [MulAction G N]
  {he : IsLocalFrameOn I E ∞ e univ} {q : G → ℍ[ℝ]}
  [CompactSpace N] [BoundarylessManifold I N] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace N] [BorelSpace N]

/-- The imaginary part of a unit quaternion near one. -/
theorem sq_norm_im_le {u : ℍ[ℝ]} (hu : ‖u‖ = 1) : ‖u.im‖ ^ 2 ≤ 2 * (1 - u.re) := by
  nlinarith [sq_re_add_sq_norm_im u, sq_nonneg (1 - u.re), congrArg (· ^ 2) hu]

/-- **The gradient of the mean of `1 - re h`** is bounded by its values. -/
theorem LoopLayer.hasGradientBound (L : LoopLayer he q) (ht : IsTwist e q) {c W : ℝ}
    (hs : 0 < L.speed) (hc : ∀ x, c * L.weight x ≤ 0) (hW : ∀ x, -W ≤ c * L.weight x) :
    (c • L.sliceTerm ht).HasGradientBound (2 * W * L.speed) := by
  have hf : ∀ {A}, IsConnection I q A → L.speed * (c • L.sliceTerm ht).function A =
      ∫ x, c * L.weight x * ((L.holonomy A x).re - 1) ∂frameVolume e := fun {A} hA => by
    rw [SliceTerm.smul_function, mul_left_comm, speed_mul_function_sliceTerm ht hA,
      ← integral_const_mul]
    simp only [mul_assoc]
  have h0 : ∀ {A}, IsConnection I q A → ∀ x, 0 ≤ c * L.weight x * ((L.holonomy A x).re - 1) ∧
      ∑ i, ‖(c • L.sliceTerm ht).toFun A i x‖ ^ 2 ≤
        2 * W * (c * L.weight x * ((L.holonomy A x).re - 1)) := fun {A} hA x => by
    have h1 : ∑ i, ‖(c • L.sliceTerm ht).toFun A i x‖ ^ 2 =
        (c * L.weight x) ^ 2 * ‖(L.holonomy A x).im‖ ^ 2 := by
      have h : ∀ i, (c • L.sliceTerm ht).toFun A i x =
          c • if i = L.direction then L.weight x • (L.holonomy A x).im else 0 := fun i => rfl
      rw [Finset.sum_eq_single L.direction (fun i _ hi => by simp [h, hi]) (by simp), h, if_pos rfl,
        smul_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [h1]
    by_cases hx : x ∈ L.region
    · have hu : ‖L.holonomy A x‖ = 1 := (isImaginaryPath_along hA hx).norm_transport 1
      have h2 : (L.holonomy A x).re ≤ 1 :=
        (le_abs_self _).trans ((abs_re_le_norm _).trans_eq hu)
      have h3 := hc x
      have h4 := hW x
      refine ⟨mul_nonneg_of_nonpos_of_nonpos h3 (by linarith), ?_⟩
      calc (c * L.weight x) ^ 2 * ‖(L.holonomy A x).im‖ ^ 2
          ≤ W * -(c * L.weight x) * (2 * (1 - (L.holonomy A x).re)) :=
            mul_le_mul (by nlinarith) (sq_norm_im_le hu) (sq_nonneg _) (by nlinarith)
        _ = _ := by ring
    · simp [L.weight_eq_zero hx]
  refine ⟨fun {A} hA => ?_, fun {A} hA => ?_⟩
  · refine nonneg_of_mul_nonneg_right (a := L.speed) ?_ hs
    rw [hf hA]
    exact integral_nonneg fun x => (h0 hA x).1
  · rw [mul_assoc, hf hA, ← integral_const_mul]
    exact integral_mono_of_nonneg (.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
      (((L.integrable_weight_mul_re_holonomy hA).const_mul (2 * W * c)).congr
        (.of_forall fun x => by ring)) (.of_forall fun x => (h0 hA x).2)

end FurtherProofs.PropertyP
