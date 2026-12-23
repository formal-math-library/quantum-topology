/-
The flat connections with given signs are critical points.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.ClosedForms
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Variation

/-!
# The critical points on the neck of genus two

The holonomies of a connection with parallel frames on the two sheets round the loops of the
perturbation are signs, so the connection is a critical point, for all strengths of the
perturbation.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.isCritical`
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {G : Type*} [Group G] [MulAction G N] {d d' : Fin 3 → G} {up low : ℝ × ℂ → N}
  {q : G → ℍ[ℝ]} {κ : Fin 2 → ℝ → ℝ → ℝ} {s : Fin 3 → ℤˣ} {g g' : ℝ × ℂ → ℍ[ℝ]}

/-- The constant frames of the trivial connection. -/
theorem IsTwist.isNeckFrame_zero {ι : Type*} [Fintype ι] {e : ι → (x : N) → TangentSpace I x}
    (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ) (d d' : Fin 3 → G)
    (up low : ℝ × ℂ → N) : IsNeckFrame he q d d' up low 0 1 1 1 := by
  have hf : ∀ p : ℝ × ℂ → N,
      IsFrameAlong (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (formPullback he p 0) sheet 1 := fun p =>
    ⟨contDiffOn_const, fun x _ => norm_one, fun x w _ => by
      rw [show (1 : ℝ × ℂ → ℍ[ℝ]) = fun _ => 1 from rfl, fderiv_fun_const]
      simp [formPullback_apply]⟩
  exact ⟨⟨hf up, fun x _ => by simp [ht.ne_zero], fun x _ => by simp [ht.ne_zero],
    fun x _ => by simp [ht.ne_zero]⟩, ⟨hf low, fun x _ => by simp [ht.ne_zero],
    fun x _ => by simp [ht.ne_zero], fun x _ => by simp [ht.ne_zero]⟩, fun _ _ _ => rfl⟩

variable {e : Fin 3 → (x : N) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {A a : Fin 3 → N → ℍ[ℝ]} [T2Space N] [Finite G] (hN : IsFramedNeck I e q d d' up low)
  {hκ : IsLoopProfile κ}

namespace IsFramedNeck

/-- The weights of a multiple of the profile. -/
theorem weight_const_mul (c : Fin 2 → ℝ) (k : Fin 2) (x : N) :
    (hN.layer he (hκ.const_mul c) k).weight x = c k * (hN.layer he hκ k).weight x := by
  show coordinateWeight G up (loopPart k) (profileWeight (fun k t r => c k * κ k t r) k) x =
    c k * coordinateWeight G up (loopPart k) (profileWeight κ k) x
  unfold coordinateWeight
  split_ifs <;> simp [profileWeight]

theorem weight_nonneg (h0 : ∀ k t r, 0 ≤ κ k t r) (k : Fin 2) (y : N) :
    0 ≤ (hN.layer he hκ k).weight y := by
  by_cases hy : y ∈ (hN.layer he hκ k).region
  · obtain ⟨g, x, hx, rfl⟩ := hy
    rw [(hN.layer he hκ k).weight_smul, hN.weight_up (widePlane_subset (loopPart_subset hx))]
    exact h0 _ _ _
  · rw [LoopLayer.weight_eq_zero _ hy]

theorem termDeriv_const_mul (c : Fin 2 → ℝ) (k : Fin 2) (i : Fin 3) (x : N) :
    (hN.layer he (hκ.const_mul c) k).termDeriv A a i x =
      c k • (hN.layer he hκ k).termDeriv A a i x := by
  unfold LoopLayer.termDeriv
  rw [hN.weight_const_mul, mul_smul, smul_ite, smul_zero]
  rfl

variable [BoundarylessManifold I N] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N]

/-- The derivative of the gradient for a multiple of the profile. -/
theorem term_deriv_const_mul (c : Fin 2 → ℝ) (i : Fin 3) (x : N) :
    (hN.term he (hκ.const_mul c)).deriv A a i x =
      ∑ k, c k • (hN.layer he hκ k).termDeriv A a i x := by
  rw [Fin.sum_univ_two, ← hN.termDeriv_const_mul, ← hN.termDeriv_const_mul]
  rfl

/-- **Connections with parallel frames are critical points.** -/
theorem isCritical (hA : IsConnection I q A) (h : IsNeckFrame he q d d' up low A s g g') :
    (hN.term he hκ).IsCritical A := by
  refine ⟨hA, fun i x => ?_⟩
  have h1 : ∀ k, (hN.layer he hκ k).term A i x = 0 := fun k => by
    by_cases hx : x ∈ (hN.layer he hκ k).region
    · rw [LoopLayer.term, hN.holonomy_eq_loopSign_of_mem hA h hx, Quaternion.im_coe, smul_zero,
        ite_self]
    · rw [LoopLayer.term, LoopLayer.weight_eq_zero _ hx, zero_smul, ite_self]
  rw [hN.toIsGenusTwoNeck.curvature_eq_zero hN.isTwist hA h.up.isFrameAlong h.low.isFrameAlong,
    zero_add]
  exact (congrArg₂ (· + ·) (h1 0) (h1 1)).trans (add_zero 0)

end IsFramedNeck

end FurtherProofs.PropertyP
