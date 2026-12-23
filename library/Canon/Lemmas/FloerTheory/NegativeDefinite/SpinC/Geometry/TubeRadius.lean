/-
Retractions of a filling minus the core onto the exteriors of thin solid tori.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.TorusRetraction

/-!
# Thin solid tori round the core of a filling

Points off the core are pushed radially out of a solid torus of any radius, and do not move outside
it; so the retraction avoids a given finite set off the core once the radius is small.

## Main results

* `FloerAnalysis.Surgery.Filling.exists_radius`: a thin torus misses a finite set off the core.
* `FloerAnalysis.Surgery.Filling.exists_retraction_radius`: the retraction.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace FloerAnalysis.Surgery.Filling

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {K : Knot.Link (𝓡 3) Y 1} {oY : Manifold.Orientation (𝓡 3) Y}
  {T : Knot.Tube K} {p q r s : ℤ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {oM : Manifold.Orientation (𝓡 3) M} (F : Filling oY T p q r s M oM)

/-- The closed solid torus of a radius is closed. -/
theorem isClosed_image_closedBall (ρ : ℝ) :
    IsClosed (F.h '' (univ ×ˢ closedBall (0 : ℂ) ρ)) := by
  rw [show F.h '' (univ ×ˢ closedBall (0 : ℂ) ρ) =
    F.h '' (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) ρ) from ?_]
  · exact ((isCompact_Icc.prod (isCompact_closedBall _ _)).image
      F.contMDiff_h.continuous).isClosed
  refine subset_antisymm ?_ (image_mono (prod_mono (subset_univ _) subset_rfl))
  rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
  obtain ⟨t', ht', e⟩ := (F.h_periodic w).exists_mem_Ico₀ Real.two_pi_pos t
  exact ⟨(t', w), ⟨Ico_subset_Icc_self ht', hw⟩, e.symm⟩

/-- **A thin solid torus round the core misses finitely many points off it.** -/
theorem exists_radius (E : Finset M) (hE : ∀ y ∈ E, y ∉ F.coreCircle) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ y ∈ E, y ∉ F.h '' (univ ×ˢ closedBall (0 : ℂ) ρ) := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, fun y hy => absurd hy (Finset.notMem_empty y)⟩
  | insert a E' _ ih =>
    obtain ⟨ρ, hρ, hρ1, h⟩ := ih fun y hy => hE y (Finset.mem_insert_of_mem hy)
    suffices ∃ σ, 0 < σ ∧ σ ≤ ρ ∧ a ∉ F.h '' (univ ×ˢ closedBall (0 : ℂ) σ) by
      obtain ⟨σ, hσ, hσρ, ha⟩ := this
      refine ⟨σ, hσ, hσρ.trans hρ1, fun y hy => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ha
      · exact fun hm => h y hy
          (image_mono (prod_mono subset_rfl (closedBall_subset_closedBall hσρ)) hm)
    by_cases ha : a ∈ range F.h
    · obtain ⟨⟨t, w⟩, rfl⟩ := ha
      have hw : 0 < ‖w‖ := norm_pos_iff.2 fun e =>
        hE _ (Finset.mem_insert_self _ _) ⟨t, by rw [e]⟩
      refine ⟨min ρ (‖w‖ / 2), lt_min hρ (half_pos hw), min_le_left _ _, ?_⟩
      rintro ⟨⟨t', w'⟩, ⟨-, hw'⟩, e⟩
      rw [mem_closedBall_zero_iff, (F.h_injective e).1] at hw'
      linarith [min_le_right ρ (‖w‖ / 2)]
    · exact ⟨ρ, hρ, le_rfl, fun hm => ha (image_subset_range _ _ hm)⟩

/-- **The retraction onto the exterior of a solid torus.**  It fixes the exterior, and moves the
other points inside the closed solid torus and off the core. -/
theorem exists_retraction_radius {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ R : ℝ × M → M, ContinuousOn R (Icc 0 1 ×ˢ F.coreCircleᶜ) ∧
      MapsTo R (Icc 0 1 ×ˢ F.coreCircleᶜ) F.coreCircleᶜ ∧
      (∀ y ∉ F.coreCircle, R (0, y) = y) ∧
      (∀ y ∉ F.coreCircle, R (1, y) ∈ (F.h '' (univ ×ˢ ball (0 : ℂ) ρ))ᶜ) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∉ F.coreCircle,
        R (τ, y) = y ∨ R (τ, y) ∈ F.h '' (univ ×ˢ closedBall (0 : ℂ) ρ) := by
  classical
  set P : Set (ℝ × ℂ) := {x | x.2 ≠ 0}
  have huniq : ∀ {x x' : ℝ × ℂ}, F.h x = F.h x' → x.2 = x'.2 := fun {x x'} e =>
    (F.h_injective e).1
  have hper : ∀ {x x' : ℝ × ℂ}, F.h x = F.h x' → ∀ a : ℂ, F.h (x.1, a) = F.h (x'.1, a) :=
    fun {x x'} e a => by
      obtain ⟨-, k, hk⟩ := F.h_injective e
      rw [show x.1 = x'.1 + k * (2 * Real.pi) by linarith]
      exact (F.h_periodic a).int_mul k x'.1
  let sc : ℝ → ℂ → ℂ := fun τ w => ((max 1 (1 - τ + τ * ρ / ‖w‖) : ℝ) : ℂ) * w
  have hsc : ∀ τ w, w ≠ 0 → sc τ w ≠ 0 := fun τ w hw =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (one_pos.trans_le (le_max_left _ _)).ne') hw
  -- outside the closed solid torus nothing moves
  have hfix : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, ρ ≤ ‖w‖ → sc τ w = w := fun τ hτ w hw => by
    have h : 1 - τ + τ * ρ / ‖w‖ ≤ 1 := by
      have : τ * ρ / ‖w‖ ≤ τ := by
        rw [div_le_iff₀ (hρ.trans_le hw)]
        exact mul_le_mul_of_nonneg_left hw hτ.1
      linarith
    simp [sc, max_eq_left h]
  have hball : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ ρ →
      ‖sc τ w‖ ≤ ρ ∧ (τ = 1 → ‖sc τ w‖ = ρ) := fun τ hτ w hw hwρ => by
    have hn := norm_pos_iff.2 hw
    have h : 1 ≤ 1 - τ + τ * ρ / ‖w‖ := by
      have : τ ≤ τ * ρ / ‖w‖ := by
        rw [le_div_iff₀ hn]
        exact mul_le_mul_of_nonneg_left hwρ hτ.1
      linarith
    have e : ‖sc τ w‖ = (1 - τ) * ‖w‖ + τ * ρ := by
      rw [norm_mul, Complex.norm_real, max_eq_right h, Real.norm_of_nonneg (by linarith),
        add_mul, div_mul_cancel₀ _ hn.ne']
    refine ⟨?_, fun h1 => by rw [e, h1]; ring⟩
    rw [e]
    nlinarith [hτ.1, hτ.2]
  let R : ℝ × M → M := fun q => if q.2 ∈ F.h '' P then
    F.h ((invFunOn F.h P q.2).1, sc q.1 (invFunOn F.h P q.2).2) else q.2
  have hR : ∀ τ, ∀ x ∈ P, R (τ, F.h x) = F.h (x.1, sc τ x.2) := fun τ x hx => by
    have he := invFunOn_apply_eq (f := F.h) hx
    simp only [R, if_pos (mem_image_of_mem F.h hx)]
    rw [huniq he, hper he]
  have hRout : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∉ F.h '' (univ ×ˢ ball (0 : ℂ) ρ), R (τ, y) = y := by
    intro τ hτ y hy
    by_cases h : y ∈ F.h '' P
    · obtain ⟨x, hx, rfl⟩ := h
      rw [hR τ x hx, hfix τ hτ x.2 (not_lt.1 fun hlt =>
        hy ⟨x, ⟨mem_univ _, mem_ball_zero_iff.2 hlt⟩, rfl⟩)]
    · exact if_neg h
  have hcases : ∀ y ∉ F.coreCircle, y ∉ F.h '' (univ ×ˢ ball (0 : ℂ) ρ) ∨
      ∃ x ∈ P, ‖x.2‖ ≤ ρ ∧ F.h x = y := fun y hy => by
    by_cases h : y ∈ F.h '' (univ ×ˢ ball (0 : ℂ) ρ)
    · obtain ⟨x, ⟨-, hx⟩, rfl⟩ := h
      exact .inr ⟨x, fun e => hy ⟨x.1, congrArg F.h (Prod.ext rfl e.symm)⟩,
        (mem_ball_zero_iff.1 hx).le, rfl⟩
    · exact .inl h
  refine ⟨R, ?_, ?_, fun y hy => ?_, fun y hy => ?_, fun τ hτ y hy => ?_⟩
  · rintro ⟨τ, y⟩ ⟨hτ, hy⟩
    by_cases h : y ∈ F.h '' (univ ×ˢ closedBall (0 : ℂ) ρ)
    · obtain ⟨x, -, rfl⟩ := h
      have hx : x ∈ P := fun e => hy ⟨x.1, congrArg F.h (Prod.ext rfl e.symm)⟩
      refine ContinuousAt.continuousWithinAt ?_
      have hmap : map (Prod.map id F.h) (𝓝 (τ, x)) = 𝓝 (τ, F.h x) := by
        rw [nhds_prod_eq, ← prod_map_map_eq', map_id,
          Manifold.map_nhds_eq_of_bijective_mfderiv ((F.contMDiff_h x).of_le (by simp))
            (F.bijective_mfderiv_h x), ← nhds_prod_eq]
      rw [ContinuousAt, ← hmap, tendsto_map'_iff, hR τ x hx]
      have hc : ContinuousAt (fun q : ℝ × (ℝ × ℂ) => F.h (q.2.1, sc q.1 q.2.2)) (τ, x) := by
        refine F.contMDiff_h.continuous.continuousAt.comp
          ((continuous_fst.comp continuous_snd).continuousAt.prodMk ?_)
        show ContinuousAt
          (fun q : ℝ × (ℝ × ℂ) => ((max 1 (1 - q.1 + q.1 * ρ / ‖q.2.2‖) : ℝ) : ℂ) * q.2.2) (τ, x)
        refine ContinuousAt.mul (Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.max ((continuousAt_const.sub continuousAt_fst).add
            ((continuousAt_fst.mul continuousAt_const).div ?_ ?_))))
          (continuous_snd.comp continuous_snd).continuousAt
        · exact (continuous_norm.comp (continuous_snd.comp continuous_snd)).continuousAt
        · exact norm_ne_zero_iff.2 hx
      refine hc.tendsto.congr' ?_
      filter_upwards [((isOpen_compl_singleton (x := (0 : ℂ))).preimage
        (continuous_snd.comp continuous_snd)).mem_nhds (show (τ, x).2.2 ≠ 0 from hx)] with q hq
      exact (hR q.1 q.2 hq).symm
    · have hev : ∀ᶠ q' : ℝ × M in 𝓝[Icc 0 1 ×ˢ F.coreCircleᶜ] (τ, y), R q' = q'.2 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          (((F.isClosed_image_closedBall ρ).isOpen_compl.preimage continuous_snd).mem_nhds h), self_mem_nhdsWithin] with q hq hq'
        exact hRout q.1 hq'.1 q.2 fun hm => hq (image_mono
          (prod_mono subset_rfl ball_subset_closedBall) hm)
      exact continuousWithinAt_snd.congr_of_eventuallyEq hev (hRout τ hτ y fun hm => h (image_mono
        (prod_mono subset_rfl ball_subset_closedBall) hm))
  · rintro ⟨τ, y⟩ ⟨hτ, hy⟩
    rcases hcases y hy with h | ⟨x, hx, -, rfl⟩
    · rw [hRout τ hτ y h]
      exact hy
    · rw [hR τ x hx]
      rintro ⟨t, ht⟩
      exact hsc τ x.2 hx (huniq ht).symm
  · rcases hcases y hy with h | ⟨x, hx, -, rfl⟩
    · exact hRout 0 (left_mem_Icc.2 zero_le_one) y h
    · simp [hR 0 x hx, sc]
  · rcases hcases y hy with h | ⟨x, hx, hxρ, rfl⟩
    · rw [hRout 1 (right_mem_Icc.2 zero_le_one) y h]
      exact h
    · rw [hR 1 x hx]
      rintro ⟨x', ⟨-, hx'⟩, he⟩
      rw [mem_ball_zero_iff, huniq he,
        (hball 1 (right_mem_Icc.2 zero_le_one) x.2 hx hxρ).2 rfl] at hx'
      exact lt_irrefl _ hx'
  · rcases hcases y hy with h | ⟨x, hx, hxρ, rfl⟩
    · exact .inl (hRout τ hτ y h)
    · rw [hR τ x hx]
      exact .inr ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 (hball τ hτ x.2 hx hxρ).1⟩, rfl⟩

end FloerAnalysis.Surgery.Filling

end
