/-
Flat paths in open sets of a manifold.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.Primitive
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.TransportLimit

/-!
# Flat paths in a part of a manifold

The composite of two flat paths runs through their points only.  So flat paths in a connected open
set join all its points, and short paths near a point have transports close to one.

## Main results

* `FurtherProofs.Orbifold.exists_trans_subset`: the composite of two flat paths.
* `FurtherProofs.Orbifold.exists_isFlatPath_subset`: paths in a connected open set.
* `FurtherProofs.Orbifold.exists_short_isFlatPath`: short paths.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed

namespace FurtherProofs.Orbifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {x y z : M}

/-- **The composite of two flat paths** runs through their points, with the product of the
transports and variations. -/
theorem exists_trans_subset {c₁ c₂ : ℝ → M} (h₁ : IsFlatPath x y c₁) (h₂ : IsFlatPath y z c₂) :
    ∃ c, IsFlatPath x z c ∧ range c ⊆ range c₁ ∪ range c₂ ∧
      ∀ A b : Form M, IsConnection A → IsConnection b →
        curveTransport e A c 1 = curveTransport e A c₂ 1 * curveTransport e A c₁ 1 ∧
          curveVariation e A b c 1 = curveVariation e A b c₁ 1 + star (curveTransport e A c₁ 1) *
            curveVariation e A b c₂ 1 * curveTransport e A c₁ 1 := by
  set g : ℝ → M := fun τ => if τ < 1 then c₁ τ else c₂ (τ - 1) with hgdef
  have hl (τ : ℝ) (hτ : τ < 4 / 3) : g τ = c₁ τ := by
    rw [hgdef]
    refine ite_eq_left_iff.2 fun h => ?_
    rw [h₁.2.2 τ (by linarith), h₂.2.1 _ (by linarith)]
  have hr (τ : ℝ) (hτ : -(1 / 3) < τ) : g (τ + 1) = c₂ τ := by
    rw [hgdef]
    simp only [add_sub_cancel_right]
    refine ite_eq_right_iff.2 fun h => ?_
    rw [h₂.2.1 τ (by linarith), h₁.2.2 _ (by linarith)]
  have hg : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ g := fun τ => by
    rcases lt_or_ge τ 1 with h | h
    · exact (h₁.1 τ).congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds (by linarith)) hl)
    · refine (h₂.1.comp (contDiff_id.sub contDiff_const).contMDiff τ).congr_of_eventuallyEq
        (f := fun τ => c₂ (τ - 1)) ?_
      filter_upwards [Ioi_mem_nhds (show (2 / 3 : ℝ) < τ by linarith)] with r hr'
      rw [← hr (r - 1) (by linarith [mem_Ioi.1 hr']), sub_add_cancel]
  have hψ : ContDiff ℝ ∞ fun τ => 2 * flatTime τ := contDiff_const.mul contDiff_flatTime
  refine ⟨g ∘ fun τ => 2 * flatTime τ, ⟨hg.comp hψ.contMDiff, fun τ hτ => ?_, fun τ hτ => ?_⟩, ?_,
    fun A b hA hb => ?_⟩
  · simp [flatTime_early hτ, hl 0 (by norm_num), h₁.2.1 0 (by norm_num)]
  · simpa [flatTime_late hτ, one_add_one_eq_two, h₂.2.2 1 (by norm_num)] using hr 1 (by norm_num)
  · rintro _ ⟨τ, rfl⟩
    rw [Function.comp_apply, hgdef]
    dsimp only
    split_ifs
    exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
  obtain ⟨a1, a2⟩ := curveTransport_congr e h₁.1 hA hb hg (convex_Iio (4 / 3)) (by simp)
    (fun τ hτ => eventually_of_mem (Iio_mem_nhds hτ) hl) (τ := 1) (by norm_num)
  have hψ' : ContDiff ℝ ∞ fun τ : ℝ => τ + 1 := contDiff_id.add contDiff_const
  obtain ⟨b1, b2⟩ := curveTransport_congr e h₂.1 hA hb (hg.comp hψ'.contMDiff)
    (convex_Ioi (-(1 / 3))) (by norm_num)
    (fun τ hτ => eventually_of_mem (Ioi_mem_nhds hτ) hr) (τ := 1) (by norm_num)
  rw [curveTransport_comp e hg hA hψ'] at b1
  rw [curveVariation_comp e hg hA hb hψ'] at b2
  rw [curveTransport_comp e hg hA hψ, curveVariation_comp e hg hA hb hψ, ← a1, ← a2, ← b1, ← b2,
    flatTime_early (τ := 0) (by norm_num), flatTime_late (τ := 1) (by norm_num)]
  have h3 := curveTransport_zero e hg hA
  have h4 := (star_mul_curveTransport e hg hA 1).1
  have h5 (q : ℍ[ℝ]) : star (curveTransport e A g 1) * (curveTransport e A g 1 * q) = q := by
    rw [← mul_assoc, h4, one_mul]
  norm_num [h3, curveVariation_zero, h5, mul_assoc, h4]

/-- **Short flat paths** from a point, with transports close to one. -/
theorem exists_short_isFlatPath {R : Set M} (hR : R ∈ 𝓝 x) : ∃ c : M → ℝ → M,
    (∀ᶠ y in 𝓝 x, IsFlatPath x y (c y) ∧ range (c y) ⊆ R) ∧ ∀ A, IsConnection A →
      Tendsto (fun y => curveTransport e A (c y) 1) (𝓝 x) (𝓝 1) := by
  obtain ⟨Φ, hΦ, O, hO, hP⟩ := exists_radialPaths x
  set φ := extChartAt (𝓡 3) x
  refine ⟨fun y τ => Φ (τ, φ y), ?_, fun A hA => ?_⟩
  · have h1 : φ.symm ⁻¹' R ∈ 𝓝 (φ x) := (continuousAt_extChartAt_symm x).preimage_mem_nhds
      (by rwa [φ.left_inv (mem_extChartAt_source x)])
    obtain ⟨r, hr, hrR⟩ := Metric.mem_nhds_iff.1 h1
    filter_upwards [hO, continuousAt_extChartAt (I := 𝓡 3) x (Metric.ball_mem_nhds _ hr)]
      with y hy hyr
    refine ⟨(hP y hy).1, ?_⟩
    rintro _ ⟨τ, rfl⟩
    refine mem_of_eq_of_mem ((hP y hy).2 τ) (hrR ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans_lt (mem_ball_iff_norm.1 hyr)
    exact abs_le.2 ⟨le_trans (by norm_num) (Real.smoothTransition.nonneg _),
      Real.smoothTransition.le_one _⟩
  · have h2 (p : EuclideanSpace ℝ (Fin 3)) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun τ => Φ (τ, p) :=
      hΦ.comp (contDiff_id.prodMk contDiff_const).contMDiff
    have h3 := (contDiff_alongCurve_family e hΦ hA).continuous
    have h4 : Continuous fun p => ∫ τ in (0 : ℝ)..1, ‖alongCurve e A (fun r => Φ (r, p)) τ -
        alongCurve e A (fun r => Φ (r, φ x)) τ‖ :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        ((h3.comp continuous_swap).sub (h3.comp (continuous_snd.prodMk continuous_const))).norm 0 1
    have h5 : curveTransport e A (fun τ => Φ (τ, φ x)) 1 = 1 := by
      have h6 := curveTransport_comp e (c := fun _ => x) contMDiff_const hA
        (ψ := fun _ => 0) contDiff_const 1
      rw [curveTransport_zero e contMDiff_const hA, one_mul, star_one] at h6
      refine Eq.trans (congrArg (curveTransport e A · 1) (funext fun τ => ?_)) h6
      rw [(hP x (mem_of_mem_nhds hO)).2, sub_self, smul_zero, add_zero]
      exact φ.left_inv (mem_extChartAt_source x)
    have h6 := (h4.tendsto (φ x)).comp (continuousAt_extChartAt (I := 𝓡 3) x)
    simp only [sub_self, norm_zero, intervalIntegral.integral_zero] at h6
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun y => ?_) h6)
    rw [← h5]
    exact norm_curveTransport_sub_le e (h2 _) (h2 _) hA hA zero_le_one

include e in
/-- **Flat paths in a connected open set** join its points. -/
theorem exists_isFlatPath_subset {R : Set M} (hR : IsOpen R) (hR' : IsPreconnected R) (hx : x ∈ R)
    (hy : y ∈ R) : ∃ c, IsFlatPath x y c ∧ range c ⊆ R :=
  hR'.induction₂ (fun x y => ∃ c, IsFlatPath x y c ∧ range c ⊆ R)
    (fun x hx => nhdsWithin_le_nhds <| by
      obtain ⟨c, hc, -⟩ := exists_short_isFlatPath e (hR.mem_nhds hx)
      exact hc.mono fun y hy => ⟨c y, hy⟩)
    (fun x y z _ _ _ ⟨c, hc, h⟩ ⟨c', hc', h'⟩ => by
      obtain ⟨w, hw, h1, -⟩ := exists_trans_subset e hc hc'
      exact ⟨w, hw, h1.trans (union_subset h h')⟩)
    (fun x y _ _ ⟨c, hc, h⟩ => ⟨_, hc.symm, (range_comp_subset_range _ c).trans h⟩) hx hy

end FurtherProofs.Orbifold
