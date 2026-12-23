/-
The second derivatives for small loops on the neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.PeakOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Index.OppositeLevel
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignFlow
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignLevel

/-!
# Small loops

On the neck of genus two let the weights of the loops be small and not positive.  Then the sum of
the second derivatives of their functions at the trivial connection is a small operator which is not
negative.

## Main results

* `FurtherProofs.PropertyP.norm_sum_le_of_norm_sq_le`: sums of two such operators.
* `FurtherProofs.PropertyP.IsFramedNeck.norm_loopOperator_sq_le`: the second derivative for one
  family of loops.
-/

open scoped ContDiff Manifold Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame chernSimons)

/-- The sum of two small operators which are not negative. -/
theorem norm_sum_le_of_norm_sq_le {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    {K : Fin 2 → 𝓗 →L[ℝ] 𝓗} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ k v, ‖K k v‖ ^ 2 ≤ ε * ⟪K k v, v⟫) :
    (∀ v, 0 ≤ ⟪(∑ k, K k) v, v⟫) ∧ ‖∑ k, K k‖ ≤ 2 * ε := by
  have h1 : ∀ k v, 0 ≤ ⟪K k v, v⟫ := fun k v =>
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h k v)) hε
  refine ⟨fun v => ?_, (norm_sum_le _ _).trans ?_⟩
  · rw [FunLike.coe_sum, Finset.sum_apply, sum_inner]
    exact Finset.sum_nonneg fun k _ => h1 k v
  · refine (Finset.sum_le_card_nsmul _ _ ε fun k _ =>
      ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_).trans_eq (by simp)
    have h2 := (h k v).trans (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hε.le)
    rcases (norm_nonneg (K k v)).eq_or_lt with h3 | h3
    · rw [← h3]
      positivity
    · nlinarith

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  [MulAction (Fin 2 → ℤˣ) N] {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {κ : Fin 2 → ℝ → ℝ → ℝ} [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]

namespace IsFramedNeck

variable (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low) {hκ : IsLoopProfile κ}

/-- The second derivative for one family of loops is small if the weights are. -/
theorem norm_loopOperator_sq_le {ε : ℝ} (h0 : ∀ k t r, κ k t r ∈ Icc (-ε) 0) (k : Fin 2)
    (v : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))) :
    ‖hN.loopOperator hκ k v‖ ^ 2 ≤ 2 * ε * ⟪hN.loopOperator hκ k v, v⟫ := by
  set hκ' := hκ.const_mul (-1)
  have h1 : ∀ k t r, (-1 : Fin 2 → ℝ) k * κ k t r ∈ Icc 0 ε := fun k t r => by
    have h := h0 k t r
    simpa [neg_le] using h.symm
  have hw : ∀ y, (hN.layer f.isFrame hκ' k).weight y ∈ Icc 0 ε := fun y => by
    by_cases hy : y ∈ (hN.layer f.isFrame hκ' k).region
    · obtain ⟨g, x, hx, rfl⟩ := hy
      rw [(hN.layer f.isFrame hκ' k).weight_smul,
        hN.weight_up (widePlane_subset (loopPart_subset hx))]
      exact h1 _ _ _
    · rw [LoopLayer.weight_eq_zero _ hy]
      exact ⟨le_rfl, (h1 0 0 0).1.trans (h1 0 0 0).2⟩
  have hF : IsFlatFamily (fun _ : Unit => hN.layer f.isFrame hκ' k) 1 0 ε :=
    ⟨one_pow 2, isConnection_zero _, fun i j y => curvature_zero f.isFrame i j y, fun _ => rfl,
      fun _ y hy => (hN.holonomy_eq_loopSign_of_mem (isConnection_zero _)
        (hN.isTwist.isNeckFrame_zero f.isFrame d d' up low) hy).trans (by simp [loopSign]),
      fun _ y => by
        rw [one_mul]
        exact hw y⟩
  have h2 := (hF.isPeak hN.isTwist (S := (hN.layer f.isFrame hκ' k).sliceTerm hN.isTwist)
    fun A => (Fintype.sum_unique fun _ : Unit =>
      (hN.layer f.isFrame hκ' k).term A).symm).norm_operator_sq_le hN.isTwist hF.isConnection v
  have h3 : ((hN.layer f.isFrame hκ' k).sliceTerm hN.isTwist).operator hF.isConnection =
      -hN.loopOperator hκ k :=
    (hN.loopOperator_const_mul (hκ := hκ) (-1) k).trans (neg_one_smul ℝ (hN.loopOperator hκ k))
  rw [h3] at h2
  simpa using h2

end IsFramedNeck

end FurtherProofs.PropertyP
