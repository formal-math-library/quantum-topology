/-
The arcs of the lower circles from the cores of the tunnels to the nearby middle graphs.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.SURG.TriangleThin

/-!
# Lower circles next to the cores

At a crossing with a core at an angle `s`, where `sin s` does not vanish, a lower circle crosses
the band transversally, so for small `ε` a short arc of it reaches the graph of `ε sin`.  The
height there has the sign of `s`, for `s` between `-π` and `π`, and so has the angle.

## Main result

* `FloerTheory.NegativeDefinite.eventually_tunnel_arcs`: the arcs, uniformly in the crossings.
-/

noncomputable section

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery
open scoped Manifold ContDiff Real

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}

/-- The angles in one period at which a core meets the lower circles are finite. -/
theorem finite_core_angles (G : TriangleFrame S t) (i : Fin t) :
    {s ∈ Ioc (-π) π | G.band i (s, 0) ∈ circleSet G.lower}.Finite := by
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding G.lower_isSmoothEmbedding G.lower_disjoint
  refine Finite.of_finite_image (f := fun s => G.band i (s, 0))
    ((finite_curves_inter ha G.isCurveFamily_meridianSystem G.crosses_lower_axes.1).subset ?_) ?_
  · rintro _ ⟨s, ⟨-, hs⟩, rfl⟩
    refine ⟨hs, ?_⟩
    show G.band i (s, 0) ∈ circleSet G.meridianSystem
    rw [G.circleSet_meridianSystem]
    exact Or.inl (mem_iUnion.2 ⟨i, s, rfl⟩)
  · intro s hs s' hs' e
    refine congrArg Prod.fst ((G.isBand i).eq_of_abs_lt (p := (s, 0)) (q := (s', 0)) (by simp)
      (by simp) e ?_)
    rw [abs_lt]
    constructor <;> linarith [hs.1.1, hs.1.2, hs'.1.1, hs'.1.2]

/-- A function with derivative `D ≠ 0` at a zero has the sign of `D` after it and the other sign
before it. -/
theorem eventually_sign_of_hasDerivAt {f : ℝ → ℝ} {D α : ℝ} (hf : HasDerivAt f D α) (h0 : f α = 0)
    (hD : D ≠ 0) : ∀ᶠ θ in 𝓝[≠] α, 0 < f θ * ((θ - α) * D) := by
  filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hf).mul_const D).eventually
    (eventually_gt_nhds (mul_self_pos.2 hD)), self_mem_nhdsWithin] with θ hθ hne
  have hne' : θ - α ≠ 0 := sub_ne_zero.2 hne
  rw [slope_def_field, h0, sub_zero] at hθ
  calc 0 < f θ / (θ - α) * D * (θ - α) ^ 2 := by positivity
    _ = f θ * ((θ - α) * D) := by field_simp

/-- **Arcs next to the cores.**  For small `ε`, from every crossing of a lower circle with a core
an arc of it in the band, shorter than a turn, leads to the graph of `ε sin`, on the side of the
crossing's angle. -/
theorem eventually_tunnel_arcs (G : TriangleFrame S t) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (k : Fin (t + 1)) (i : Fin t) (s : ℝ), s ∈ Ioc (-π) π →
      G.band i (s, 0) ∈ range (G.lower k) →
        ∃ (α β : ℝ) (q : ℝ → ℝ × ℝ) (v : ℝ × ℝ), |β - α| < 2 * π ∧
          ContinuousOn q (uIcc α β) ∧ q α = (s, 0) ∧
          (∀ θ ∈ uIcc α β, |(q θ).2| < 1 ∧ G.band i (q θ) = G.lower k (Circle.exp θ) ∧
            (θ ≠ α → (q θ).2 ≠ 0)) ∧
          (q β).2 = ε * Real.sin (q β).1 ∧ (q β).1 ∈ Ioo (-π) π ∧ 0 < s * (q β).1 ∧
          HasDerivAt q v α ∧
          (fun θ => G.lower k (Circle.exp θ)) =ᶠ[𝓝 α] G.band i ∘ q ∧
          0 < s * v.2 * (β - α) := by
  refine eventually_all.2 fun k => eventually_all.2 fun i => ?_
  suffices h : ∀ s ∈ {s ∈ Ioc (-π) π | G.band i (s, 0) ∈ circleSet G.lower},
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), G.band i (s, 0) ∈ range (G.lower k) →
        ∃ (α β : ℝ) (q : ℝ → ℝ × ℝ) (v : ℝ × ℝ), |β - α| < 2 * π ∧
          ContinuousOn q (uIcc α β) ∧ q α = (s, 0) ∧
          (∀ θ ∈ uIcc α β, |(q θ).2| < 1 ∧ G.band i (q θ) = G.lower k (Circle.exp θ) ∧
            (θ ≠ α → (q θ).2 ≠ 0)) ∧
          (q β).2 = ε * Real.sin (q β).1 ∧ (q β).1 ∈ Ioo (-π) π ∧ 0 < s * (q β).1 ∧
          HasDerivAt q v α ∧
          (fun θ => G.lower k (Circle.exp θ)) =ᶠ[𝓝 α] G.band i ∘ q ∧
          0 < s * v.2 * (β - α) by
    filter_upwards [(finite_core_angles G i).eventually_all.2 h] with ε hε s hs hm
    exact hε s ⟨hs, mem_iUnion.2 ⟨k, hm⟩⟩ hm
  rintro s ⟨hs, hmem⟩
  by_cases hk : G.band i (s, 0) ∈ range (G.lower k)
  swap
  · exact Eventually.of_forall fun ε h => absurd h hk
  have hsin : Real.sin s ≠ 0 := fun h => G.lower_avoids_phases i s (Or.inl h) hmem
  have hs0 : s ≠ 0 := fun h => hsin (by rw [h, Real.sin_zero])
  have hsπ : s < π := lt_of_le_of_ne hs.2 fun h => hsin (by rw [h, Real.sin_pi])
  have hsI : |s| < π := abs_lt.2 ⟨hs.1, hsπ⟩
  obtain ⟨u, hu⟩ := hk
  obtain ⟨α, rfl⟩ := Circle.exp_surjective u
  have hloc := (G.isBand i).isLocalDiffeomorphAt (s, 0) (by simp)
  set c : ℝ → S := fun θ => G.lower k (Circle.exp θ) with hc
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ c :=
    (G.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp
  set q : ℝ → ℝ × ℝ := fun θ => hloc.localInverse (c θ) with hq
  set W : Set ℝ := c ⁻¹' hloc.localInverse.source with hW
  have hWo : IsOpen W := hloc.localInverse_open_source.preimage hsm.continuous
  have hαW : α ∈ W := show c α ∈ _ from hu ▸ hloc.localInverse_mem_source
  have hq0 : q α = (s, 0) := by
    simp only [hq, hc, hu]
    exact hloc.localInverse_eqOn_left hloc.localInverse_mem_target
  have hqs : ∀ θ ∈ W, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ q θ := fun θ hθ =>
    (hloc.contmdiffOn_localInverse.contMDiffAt (hloc.localInverse_open_source.mem_nhds hθ)).comp θ
      (hsm θ)
  set v := deriv q α with hv
  have hqd : HasDerivAt q v α :=
    ((contMDiffAt_iff_contDiffAt.1 (hqs α hαW)).differentiableAt (by simp)).hasDerivAt
  have hcq : c =ᶠ[𝓝 α] G.band i ∘ q := by
    filter_upwards [hWo.mem_nhds hαW] with θ hθ
    exact (hloc.localInverse_right_inv hθ).symm
  have hv2 : v.2 ≠ 0 := fun h0 => by
    refine G.lower_transverse_core k α i s hu ?_
    rw [curveVelocity_comp (hq0 ▸ ((G.isBand i).contMDiff _).mdifferentiableAt (by simp)) hqd hcq,
      hq0]
    refine (Isotopy.signedArea_map _ _ _).trans ?_
    simp [h0]
  have hq2 : HasDerivAt (fun θ => (q θ).2) v.2 α :=
    (hasFDerivAt_snd (p := q α)).comp_hasDerivAt α hqd
  -- a short interval
  set μ := min |s| (π - |s|)
  have hμ : 0 < μ := lt_min (abs_pos.2 hs0) (by linarith)
  have hnear : ∀ᶠ θ in 𝓝 α, θ ∈ W ∧ |(q θ).2| < 1 ∧ |(q θ).1 - s| < μ := by
    refine (hWo.eventually_mem hαW).and ?_
    filter_upwards [hqd.continuousAt.eventually
      (Metric.ball_mem_nhds (q α) (lt_min one_pos hμ))] with θ hθ
    simp only [hq0, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff,
      lt_min_iff] at hθ
    exact ⟨hθ.1.2, hθ.2.1⟩
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.eventually_nhds_iff.1 (hnear.and (eventually_nhdsWithin_iff.1
    (eventually_sign_of_hasDerivAt hq2 (by rw [hq0]) hv2)))
  obtain ⟨r, hr, hrπ, hrr⟩ : ∃ r, 0 < r ∧ r ≤ π ∧ r ≤ r₀ :=
    ⟨min π r₀, lt_min Real.pi_pos hr₀, min_le_left _ _, min_le_right _ _⟩
  have hball := fun {θ} (hθ : dist θ α < r) => hball₀ (hθ.trans_le hrr)
  -- the far end on the side of `s`
  obtain ⟨σ, hσ, hσ0⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < s * v.2 * σ := by
    rcases lt_or_gt_of_ne (mul_ne_zero hs0 hv2) with h | h
    exacts [⟨-1, Or.inr rfl, by linarith⟩, ⟨1, Or.inl rfl, by linarith⟩]
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hpt : ∀ τ ∈ Icc (0 : ℝ) (r / 2), dist (α + τ * σ) α < r := fun τ hτ => by
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, hσ1, mul_one, abs_of_nonneg hτ.1]
    linarith [hτ.2]
  set θ₁ := α + r / 2 * σ
  have hend : 0 < (q θ₁).2 * s := by
    have h1 := (hball (hpt (r / 2) ⟨by linarith, le_rfl⟩)).2 (by
      intro h
      rcases hσ with rfl | rfl <;> simp only [mem_singleton_iff] at h <;> linarith)
    rw [add_sub_cancel_left] at h1
    have h2 : 0 < (q θ₁).2 * (r / 2 * σ * v.2) * (s * v.2 * σ) := mul_pos h1 hσ0
    rw [show (q θ₁).2 * (r / 2 * σ * v.2) * (s * v.2 * σ) =
      (q θ₁).2 * s * (r / 2 * (σ * v.2) ^ 2) by ring] at h2
    exact (mul_pos_iff_of_pos_right (mul_pos (half_pos hr) (sq_pos_of_ne_zero
      (mul_ne_zero (fun h => by simp [h] at hσ1) hv2)))).1 h2
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
    (show (0 : ℝ) < |(q θ₁).2| by exact abs_pos.2 fun h => by simp [h] at hend))]
    with ε (hε : 0 < ε) (hε₁ : ε < |(q θ₁).2|) _
  set H : ℝ → ℝ := fun τ => ((q (α + τ * σ)).2 - ε * Real.sin (q (α + τ * σ)).1) * s with hH
  have hqc : ∀ τ ∈ Icc (0 : ℝ) (r / 2), ContinuousAt q (α + τ * σ) := fun τ hτ =>
    (hqs _ (hball (hpt τ hτ)).1.1).continuousAt
  have hsame : ∀ τ ∈ Icc (0 : ℝ) (r / 2),
      (q (α + τ * σ)).1 ∈ Ioo (-π) π ∧ 0 < s * (q (α + τ * σ)).1 := fun τ hτ => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hball (hpt τ hτ)).1.2.2
    have hμ₁ : μ ≤ |s| := min_le_left _ _
    have hμ₂ : μ ≤ π - |s| := min_le_right _ _
    rcases lt_or_gt_of_ne hs0 with hsn | hsp
    · rw [abs_of_neg hsn] at hμ₁ hμ₂
      exact ⟨⟨by linarith, by linarith [Real.pi_pos]⟩,
        mul_pos_of_neg_of_neg hsn (by linarith)⟩
    · rw [abs_of_pos hsp] at hμ₁ hμ₂
      exact ⟨⟨by linarith [Real.pi_pos], by linarith⟩, mul_pos hsp (by linarith)⟩
  have hH0 : H 0 < 0 := by
    have hss : 0 < Real.sin s * s := by
      rcases lt_or_gt_of_ne hs0 with hsn | hsp
      · exact mul_pos_of_neg_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt hsn hs.1) hsn
      · exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hsp hsπ) hsp
    simp only [hH, zero_mul, add_zero, hq0]
    linarith [mul_pos hε hss]
  have hH1 : 0 < H (r / 2) := by
    have h1 : 0 < |(q θ₁).2| * |s| - ε * |s| := by
      linarith [mul_pos (sub_pos.2 hε₁) (abs_pos.2 hs0)]
    rw [← abs_mul, abs_of_pos hend] at h1
    have h2 : ε * Real.sin (q θ₁).1 * s ≤ ε * |s| := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (le_of_abs_le ?_) hε.le
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg s) (Real.abs_sin_le_one _)
    show 0 < ((q θ₁).2 - ε * Real.sin (q θ₁).1) * s
    linarith
  obtain ⟨τ, hτ, hHτ⟩ := intermediate_value_Ioo (half_pos hr).le
    (ContinuousOn.mul (ContinuousOn.sub
      (fun τ hτ => ((continuous_snd.continuousAt.comp (hqc τ hτ)).comp
        (f := fun τ => α + τ * σ) (by fun_prop)).continuousWithinAt)
      (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn fun τ hτ =>
        ((continuous_fst.continuousAt.comp (hqc τ hτ)).comp
          (f := fun τ => α + τ * σ) (by fun_prop)).continuousWithinAt))) continuousOn_const)
    (show (0 : ℝ) ∈ Ioo (H 0) (H (r / 2)) from ⟨hH0, hH1⟩)
  have hτI : τ ∈ Icc 0 (r / 2) := ⟨hτ.1.le, hτ.2.le⟩
  have hsub : ∀ θ ∈ uIcc α (α + τ * σ), dist θ α < r := fun θ hθ => by
    rw [Real.dist_eq]
    refine (abs_sub_left_of_mem_uIcc hθ).trans_lt ?_
    simpa [Real.dist_eq] using hpt τ hτI
  refine ⟨α, α + τ * σ, q, v, ?_, fun θ hθ => ?_, hq0, fun θ hθ => ?_, ?_, (hsame τ hτI).1,
    (hsame τ hτI).2, hqd, hcq, ?_⟩
  · have := hpt τ hτI
    rw [Real.dist_eq] at this
    linarith [Real.pi_pos]
  · exact (hqs θ (hball (hsub θ hθ)).1.1).continuousAt.continuousWithinAt
  · obtain ⟨⟨hθW, hθ2, -⟩, hsgn⟩ := hball (hsub θ hθ)
    exact ⟨hθ2, hloc.localInverse_right_inv hθW,
      fun hne => left_ne_zero_of_mul (hsgn hne).ne'⟩
  · exact sub_eq_zero.1 ((mul_eq_zero.1 hHτ).resolve_right hs0)
  · rw [add_sub_cancel_left, show s * v.2 * (τ * σ) = τ * (s * v.2 * σ) by ring]
    exact mul_pos hτ.1 hσ0

end FloerTheory.NegativeDefinite

end
