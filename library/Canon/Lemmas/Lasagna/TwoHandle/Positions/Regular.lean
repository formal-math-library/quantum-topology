/-
Cocores transverse to a filling with small balls.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Isotopic
import Canon.Lemmas.Lasagna.TwoHandle.Positions.SmallBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Transverse positions for small balls

If the projections of the balls are too small to cover the unit disc, a closed disc of positions
misses them, and almost every position in it is transverse to the surface.

## Main results

* `Lasagna.HandleChart.exists_shift_isTransverse`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter MeasureTheory

noncomputable section

namespace Lasagna.HandleChart

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T}
  {ι : Type} [Finite ι] {Ls : ι → SphereLink}

/-- **Cocores transverse to a filling with small balls**: their positions are regular values off
the projections of the balls. -/
theorem exists_shift_isTransverse (hm : IsHandleMaps o T g η)
    (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) {δ : ℝ}
    (hδ : (Nat.card ι : ℝ) * δ ^ 2 < 1) (hF : H.HasSmallBalls δ fun j => (F.ball j).image) :
    ∃ (A : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (hA : ∀ i w, 1 ≤ ‖w‖ → A i w = w),
      (H.shift A hA).IsTransverse (fun j => (F.ball j).image) F.surface.frames := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hg : IsOpen (g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_ball fun p hp =>
      hm.isLocalDiffeomorphAt_ball (mem_ball_zero_iff.1 hp)
  have hpos : ∀ i : Fin m, ∃ a : ℂ, ‖a‖ < 1 ∧
      (∀ j z, ‖z‖ < 1 → H i (a, z) ∉ (F.ball j).image) ∧ H.TransverseAt i a F.surface.frames := by
    intro i
    -- the projections of the balls
    let P : ι → Set ℂ := fun j =>
      Prod.fst '' (closedBall (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 ∩ H.handlePart i (F.ball j).image)
    have hPc : ∀ j, IsClosed (P j) := fun j =>
      ((isCompact_prod_handlePart hg i (F.ball j).isCompact_image (fun x hx => by
        obtain ⟨p, hp, rfl⟩ := hx
        obtain ⟨U, -, hU, -, -, -, hint⟩ := (F.ball j).exists_open'
        exact hint p (hU hp)) isClosed_closedBall subset_rfl).image continuous_fst).isClosed
    have hP : ∀ j, volume (P j) ≤ ENNReal.ofReal δ ^ 2 * NNReal.pi := fun j => by
      rcases (P j).eq_empty_or_nonempty with h | ⟨_, q₀, hq₀, rfl⟩
      · simp [h]
      refine (measure_mono fun w hw => ?_).trans (Complex.volume_ball q₀.1 δ).le
      obtain ⟨q, hq, rfl⟩ := hw
      exact mem_ball.2 (hF j i q hq.1 q₀ hq₀.1 hq.2.2 hq₀.2.2)
    have hlt : volume (⋃ j, P j) < volume (ball (0 : ℂ) 1) := by
      calc volume (⋃ j, P j) ≤ ∑ j, volume (P j) := measure_iUnion_fintype_le _ _
        _ ≤ (Nat.card ι : ENNReal) * (ENNReal.ofReal δ ^ 2 * NNReal.pi) := by
            refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => hP j).trans_eq ?_
            simp [Nat.card_eq_fintype_card]
        _ < volume (ball (0 : ℂ) 1) := by
            rw [Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul, ← mul_assoc]
            have h1 : (Nat.card ι : ENNReal) * ENNReal.ofReal δ ^ 2 < 1 := by
              rcases le_total δ 0 with hd | hd
              · simp [ENNReal.ofReal_of_nonpos hd]
              rw [← ENNReal.ofReal_pow hd, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              exact ENNReal.ofReal_lt_one.2 hδ
            calc (Nat.card ι : ENNReal) * ENNReal.ofReal δ ^ 2 * NNReal.pi
                < 1 * (NNReal.pi : ENNReal) :=
                  ENNReal.mul_lt_mul_left (ENNReal.coe_ne_zero.2 NNReal.pi_ne_zero)
                    ENNReal.coe_ne_top h1
              _ = _ := one_mul _
    obtain ⟨w, hw, hwP⟩ := not_subset.1 fun hsub : ball (0 : ℂ) 1 ⊆ _ =>
      (measure_mono (μ := volume) hsub).not_gt hlt
    -- a closed disc of positions off them, and a regular value in it
    obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.1
      ((isOpen_ball.sdiff (isClosed_iUnion_of_finite hPc)).mem_nhds ⟨hw, hwP⟩)
    have hD1 : closedBall w ε ⊆ closedBall 0 1 := fun y hy =>
      ball_subset_closedBall (hsub hy).1
    have hoff : ∀ j, ∀ q ∈ closedBall w ε ×ˢ ball (0 : ℂ) 1, H i q ∉ (F.ball j).image :=
      fun j q hq hb => (hsub hq.1).2 (mem_iUnion.2 ⟨j, q, ⟨⟨hD1 hq.1, hq.2⟩,
        ⟨closedBall_subset_ball one_lt_two (hD1 hq.1), hq.2⟩, hb⟩, rfl⟩)
    by_contra hne
    push Not at hne
    refine (measure_ball_pos volume w hε).ne' (measure_mono_null ?_
      (volume_setOf_not_transversePoint hg F isClosed_closedBall hD1 hoff))
    intro a ha
    have ha' := ball_subset_closedBall ha
    have h := hne a (mem_ball_zero_iff.1 (hsub ha').1)
      fun j z hz => hoff j (a, z) ⟨ha', mem_ball_zero_iff.2 hz⟩
    simp only [transverseAt_iff_transversePoint, not_forall] at h
    obtain ⟨z, hz, hn⟩ := h
    exact ⟨ha', z, hz, hn⟩
  choose a ha hoff ht using hpos
  choose A hA hA0 using fun i => exists_diffeomorph_apply_zero (ha i)
  refine ⟨A, hA, (isTransverse_shift_iff H A hA).2 ⟨fun j i z hz => ?_, fun i => ?_⟩⟩
  · rw [hA0 i]
    exact hoff i j z hz
  · rw [hA0 i]
    exact ht i

end Lasagna.HandleChart

end
