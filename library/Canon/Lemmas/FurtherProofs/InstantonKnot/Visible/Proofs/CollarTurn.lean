/-
Maps to the circle that turn once along a collar.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Duals

/-!
# Maps that turn along a collar

A map to the circle is constant off a collar and turns once along its lines, after the middle.  Then
it has the class of the maps that are dual to the middle.

## Main results

* `FurtherProofs.InstantonKnot.IsDual.sameClassOn_of_turn`
-/

noncomputable section

open Set Filter Function Topology Complex

namespace FurtherProofs.InstantonKnot

/-- **A map that turns once along a collar** has the class of the maps dual to the middle. -/
theorem IsDual.sameClassOn_of_turn {S Y : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace Y] [T2Space Y] {v : S × ℝ → Y} (hv : IsOpenEmbedding v) {θ η : Y → ℂ}
    (h : IsDual θ v) {μ : ℝ → ℝ} (hμ : Continuous μ) {a b : ℝ} (ha : 0 < a)
    (h0 : ∀ t ≤ a, μ t = 0) (h1 : ∀ t ≥ b, μ t = 1)
    (hη : ∀ s t, η (v (s, t)) = exp (2 * Real.pi * μ t * I)) (hη' : ∀ y ∉ range v, η y = 1) :
    SameClassOn univ η θ := by
  have hexp (y : Y) : exp (arg (-θ y) * I) = -θ y := by
    simpa [h.norm_eq_one] using norm_mul_exp_arg_mul_I (-θ y)
  let f : ℝ → ℝ := fun t => if 0 < t then 3 * Real.pi - 2 * Real.pi * μ t else Real.pi
  have hf (t) (ht : 0 < t) : f t = 3 * Real.pi - 2 * Real.pi * μ t := if_pos ht
  have hf' (t) (ht : t ≤ 0) : f t = Real.pi := if_neg ht.not_gt
  let ψ : Y → ℝ := extend v (fun p => f p.2) fun _ => Real.pi
  have hψ (p) : ψ (v p) = f p.2 := hv.injective.extend_apply _ _ _
  have hψ' (y) (hy : y ∉ range v) : ψ y = Real.pi := extend_apply' _ _ _ hy
  have hc (y) (hy : θ y ≠ 1) : ContinuousAt (fun y => arg (-θ y)) y :=
    ContinuousAt.comp (g := arg) (f := fun y => -θ y)
      (continuousAt_arg (PropertyP.neg_mem_slitPlane (h.norm_eq_one y) hy))
      h.continuous.neg.continuousAt
  refine ⟨fun y => arg (-θ y) + ψ y, (continuous_iff_continuousAt.2 fun y => ?_).continuousOn,
    fun y _ => ?_⟩
  · by_cases hy : y ∈ range v
    · obtain ⟨⟨s, t⟩, rfl⟩ := hy
      rw [← hv.continuousAt_iff]
      rcases eq_or_ne t 0 with rfl | ht
      · have h2 : ContinuousAt (fun p => arg (θ (v p)) + 2 * Real.pi) (s, (0 : ℝ)) := by
          refine (ContinuousAt.comp (g := arg) (f := fun p => θ (v p)) (continuousAt_arg ?_)
            (h.continuous.comp hv.continuous).continuousAt).add_const _
          rw [(h.eq_one_iff _).2 ⟨s, rfl⟩]
          exact one_mem_slitPlane
        refine h2.congr ?_
        filter_upwards [h.eventually_im hv s, continuous_snd.continuousAt.eventually_lt_const ha]
          with ⟨s', t⟩ hp hpa
        rw [comp_apply, hψ]
        rcases lt_trichotomy t 0 with h3 | rfl | h3
        · rw [arg_neg_eq_arg_add_pi_of_im_neg (hp.2 h3), hf' _ h3.le]
          ring
        · rw [(h.eq_one_iff _).2 ⟨s', rfl⟩, arg_neg_one, arg_one, hf' _ le_rfl]
          ring
        · rw [arg_neg_eq_arg_sub_pi_of_im_pos (hp.1 h3), hf _ h3, h0 _ hpa.le]
          ring
      · refine ((hc _ fun h2 => ?_).comp hv.continuous.continuousAt).add ?_
        · obtain ⟨s', hs⟩ := (h.eq_one_iff _).1 h2
          exact ht (congrArg Prod.snd (hv.injective hs)).symm
        · refine (ContinuousAt.comp (g := f) (f := Prod.snd) ?_ continuous_snd.continuousAt).congr
            (.of_forall fun p => (hψ p).symm)
          rcases ht.lt_or_gt with ht | ht
          · exact continuousAt_const.congr ((eventually_lt_nhds ht).mono fun t ht =>
              (hf' t ht.le).symm)
          · exact (continuous_const.sub (continuous_const.mul hμ)).continuousAt.congr
              ((eventually_gt_nhds ht).mono fun t ht => (hf t ht).symm)
    · refine (hc y fun h2 => ?_).add (continuousAt_const.congr (f := fun _ => Real.pi) ?_)
      · obtain ⟨s, rfl⟩ := (h.eq_one_iff y).1 h2
        exact hy ⟨_, rfl⟩
      · have h2 : IsClosed (v '' univ ×ˢ Icc 0 b) :=
          ((isCompact_univ.prod isCompact_Icc).image hv.continuous).isClosed
        filter_upwards [h2.isOpen_compl.mem_nhds fun h3 => hy (image_subset_range _ _ h3)] with z hz
        by_cases hz' : z ∈ range v
        · obtain ⟨⟨s, t⟩, rfl⟩ := hz'
          rw [hψ]
          rcases le_or_gt t 0 with ht | ht
          · exact (hf' t ht).symm
          · rw [hf t ht, h1 t (le_of_lt (not_le.1 fun h3 => hz ⟨_, ⟨mem_univ _, ht.le, h3⟩, rfl⟩))]
            ring
        · exact (hψ' z hz').symm
  · have h2 : exp ((arg (-θ y) + ψ y : ℝ) * I) = -θ y * exp (ψ y * I) := by
      rw [ofReal_add, add_mul, exp_add, hexp]
    rw [h2]
    by_cases hy : y ∈ range v
    · obtain ⟨⟨s, t⟩, rfl⟩ := hy
      rw [hη, hψ]
      rcases le_or_gt t 0 with ht | ht
      · rw [h0 t (by linarith), hf' t ht, exp_pi_mul_I]
        simp
      · have h3 : exp (2 * Real.pi * μ t * I) * exp ((3 * Real.pi - 2 * Real.pi * μ t : ℝ) * I) =
            -1 := by
          rw [← exp_add, ← exp_pi_mul_I, exp_eq_exp_iff_exists_int]
          exact ⟨1, by push_cast; ring⟩
        rw [hf t ht]
        linear_combination θ (v (s, t)) * h3
    · rw [hη' y hy, hψ' y hy, exp_pi_mul_I]
      ring

end FurtherProofs.InstantonKnot

end
