/-
The arcs of a diagram on the surface closed by the marked disc.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Proofs.Annulus

/-!
# The arcs on the closed surface

On the surface closed by the marked disc an arc becomes its part in the manifold followed by a
diameter of the disc, and near the puncture it runs along its axis.

## Main results

* `FloerTheory.BorderedUniqueness.IsExportSetting.image_arc`: the closed arc.
* `FloerTheory.BorderedUniqueness.IsExportSetting.eventually_loop_eq`: the side from which it comes.
-/

open scoped Manifold Topology Real
open Set Metric Function Filter BorderedFloer BorderedFloer.Gluing BorderedFloer.AnalyticDiagramTest
  BorderedFloer.PointedMatchedCircle

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) M] {H : AnalyticBorderedDiagram torusCircle}
  {o : Manifold.Orientation (𝓡∂ 3) M} {φ : ℝ × ℝ → M} {ψ : torusCircle.Surface → M}
  {e : H.Surface → M} {Hα Hβ : Set M} {turn : ℝ → ℝ} {Κ : torusCircle.Surface × ℝ → M}
  {h : M → M} (hE : IsExportSetting H o φ ψ e Hα Hβ turn Κ h) {f : H.Surface → M}
  (hfo : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), f x = e x)
  (hfd : ∀ r ∈ Icc (0 : ℝ) (1 / 4), ∀ t ∈ Icc (0 : ℝ) 1,
    f (chartPolar H r (turn t)) = ψ (Surface.polar torusCircle (2 * r) t))
  (hfn : ∀ r ∈ Ioc (1 / 4 : ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) 1,
    f (chartPolar H r (turn t)) = e (chartPolar H (2 * (r - 1 / 4)) (turn t)))

include hE hfd

/-- A ray of an end is half a diameter. -/
theorem IsExportSetting.apply_ray (q : Fin (4 * 1)) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 4)) :
    f (chartPolar H r (H.angle q)) = ψ (spokePoint q (2 * r)) := by
  rw [← turn_middle hE.piece.isTurn q, hfd r hr _ (middle_mem q)]
  rfl

/-- The puncture becomes the crossing of the axes. -/
theorem IsExportSetting.apply_puncture (s : Fin 2) : f H.puncture = φ (axisPoint s 0) := by
  have h0 : chartPolar H 0 (H.angle (frontEnd s)) = H.puncture := by
    rw [chartPolar, Complex.ofReal_zero, zero_mul, ← H.endChart_spec.2.1,
      H.endChart.left_inv H.endChart_spec.1]
  rw [← h0, hE.apply_ray hfd _ ⟨le_rfl, by norm_num⟩,
    hE.torus.axis_eq_front s ⟨le_rfl, by norm_num⟩]

/-- **A parametrised arc runs in along the back half of its axis.** -/
theorem IsExportSetting.eventually_loop_eq {γ : Fin 2 → Circle → H.Surface} (hγ : IsLoopPair H γ)
    (s : Fin 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ 1 / 4 ∧ ∃ t' ∈ Ioo 0 ε,
      φ (axisPoint s (1 - t)) = f (γ s (Circle.exp (2 * π * -t'))) := by
  obtain ⟨hemb, -, h1, hev⟩ := hγ s
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  set t₀ := min (δ / 2) (ε / 2) with ht₀
  have ht₀' : t₀ ∈ Ioo (0 : ℝ) δ :=
    ⟨lt_min (by linarith [show (0 : ℝ) < δ from hδ]) (by linarith),
      (min_le_left _ _).trans_lt (by linarith [show (0 : ℝ) < δ from hδ])⟩
  have hc0 : Continuous fun t : ℝ => γ s (Circle.exp (2 * π * -t)) :=
    hemb.continuous.comp (Circle.exp.continuous.comp (by fun_prop))
  set ρ : ℝ → ℝ := fun t => ‖H.endChart (γ s (Circle.exp (2 * π * -t)))‖ with hρdef
  have hkey : ∀ t ∈ Ioo (0 : ℝ) δ, ρ t ∈ Ioo (0 : ℝ) 1 ∧
      γ s (Circle.exp (2 * π * -t)) = chartPolar H (ρ t) (H.angle (backEnd s)) := fun t ht => by
    obtain ⟨r, hr, he⟩ := hsub ht
    have hρ : ρ t = r := by
      rw [hρdef]
      show ‖H.endChart (γ s _)‖ = r
      rw [he, chartPolar, H.endChart.right_inv (mem_endChart_target H
        ((norm_polar hr.1.le).trans_lt hr.2)), norm_polar hr.1.le]
    rw [hρ]
    exact ⟨hr, he⟩
  have hsrc : ∀ t ∈ Icc (0 : ℝ) t₀,
      γ s (Circle.exp (2 * π * -t)) ∈ H.endChart.source := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h0
    · simpa [h1] using H.endChart_spec.1
    · obtain ⟨hr, he⟩ := hkey t ⟨h0, ht.2.trans_lt ht₀'.2⟩
      rw [he]
      exact H.endChart.map_target (mem_endChart_target H ((norm_polar hr.1.le).trans_lt hr.2))
  have hρc : ContinuousOn ρ (Icc 0 t₀) :=
    (H.endChart.continuousOn.comp hc0.continuousOn hsrc).norm
  have hρ0 : ρ 0 = 0 := by simp [hρdef, h1, H.endChart_spec.2.1]
  have hpos := (hkey t₀ ht₀').1.1
  filter_upwards [Ioo_mem_nhdsGT (lt_min hpos (by norm_num : (0 : ℝ) < 1 / 4))] with t ht
  have ht4 : t ≤ 1 / 4 := ht.2.le.trans (min_le_right _ _)
  refine ⟨ht4, ?_⟩
  obtain ⟨t', ht', hte⟩ := intermediate_value_Ioo ht₀'.1.le hρc
    (show t ∈ Ioo (ρ 0) (ρ t₀) by rw [hρ0]; exact ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)
  refine ⟨t', ⟨ht'.1, ht'.2.trans_le ((min_le_right _ _).trans (by linarith))⟩, ?_⟩
  rw [(hkey t' ⟨ht'.1, ht'.2.trans ht₀'.2⟩).2, hte, hE.apply_ray hfd _ ⟨ht.1.le, ht4⟩,
    hE.torus.axis_eq_back s ⟨by linarith, by linarith [ht.1]⟩, sub_sub_cancel]

include hfo hfn

/-- **An arc closed up by its diameter.** -/
theorem IsExportSetting.image_arc (s : Fin 2) :
    f '' range (H.arc s) = e '' (range (H.arc s) \ {H.puncture}) ∪
      (fun t => φ (axisPoint s t)) '' diameterTimes := by
  have hray : ∀ {q : Fin (4 * 1)} {r : ℝ}, r ∈ Ico (0 : ℝ) 1 → torusCircle.matching q = s →
      chartPolar H r (H.angle q) ∈ range (H.arc s) := by
    intro q r hr hq
    refine (H.arc_rays s _ (mem_ball_zero_iff.2 ((norm_polar hr.1).trans_lt hr.2))).2
      (.inr ⟨q, hq, ?_⟩)
    rw [norm_polar hr.1]
  have hne : ∀ {q : Fin (4 * 1)} {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 →
      chartPolar H r (H.angle q) ≠ H.puncture := fun {q r} hr he => lt_irrefl r
    ((chartPolar_mem_ball_iff H ⟨hr.1.le, hr.2⟩ hr.2.le).1 (he ▸ puncture_mem H hr.1))
  -- the points of the arc in the disc of radius one half
  have hcases : ∀ x ∈ range (H.arc s), x ∈ H.endChart.symm '' ball 0 (1 / 2) →
      x = H.puncture ∨ ∃ q, torusCircle.matching q = s ∧ ∃ r ∈ Ioo (0 : ℝ) (1 / 2),
        x = chartPolar H r (H.angle q) := by
    rintro _ hx ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff] at hz
    have hz1 : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hz.trans (by norm_num))
    rcases (H.arc_rays s z hz1).1 hx with rfl | ⟨q, hq, e⟩
    · exact .inl (by rw [← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1])
    · rcases (norm_nonneg z).eq_or_lt with h0 | h0
      · refine .inl ?_
        rw [norm_eq_zero.1 h0.symm, ← H.endChart_spec.2.1,
          H.endChart.left_inv H.endChart_spec.1]
      · exact .inr ⟨q, hq, ‖z‖, ⟨h0, hz⟩, congrArg H.endChart.symm e⟩
  refine Subset.antisymm (image_subset_iff.2 fun x hx => ?_) (union_subset ?_ ?_)
  · rw [mem_preimage]
    by_cases hb : x ∈ H.endChart.symm '' ball 0 (1 / 2)
    swap
    · exact .inl ⟨x, ⟨hx, fun hp => hb ((mem_singleton_iff.1 hp).symm ▸
        puncture_mem H (by norm_num))⟩, (hfo x hb).symm⟩
    rcases hcases x hx hb with rfl | ⟨q, hq, r, hr, rfl⟩
    · exact .inr ⟨0, .inl ⟨le_rfl, by norm_num⟩, (hE.apply_puncture hfd s).symm⟩
    rcases le_or_gt r (1 / 4) with h4 | h4
    · rw [hE.apply_ray hfd q ⟨hr.1.le, h4⟩]
      obtain ⟨s', hs', hq'⟩ := end_cases q
      obtain rfl : s = s' := hq.symm.trans hs'
      rcases hq' with rfl | rfl
      · refine .inr ⟨1 - r, .inr ⟨by linarith, by linarith [hr.1]⟩, ?_⟩
        show φ _ = _
        rw [hE.torus.axis_eq_back s ⟨by linarith, by linarith [hr.1]⟩, sub_sub_cancel]
      · exact .inr ⟨r, .inl ⟨hr.1.le, h4⟩, hE.torus.axis_eq_front s ⟨hr.1.le, by linarith⟩⟩
    · rw [← turn_middle hE.piece.isTurn q, hfn r ⟨h4, hr.2.le⟩ _ (middle_mem q),
        turn_middle hE.piece.isTurn q]
      exact .inl ⟨_, ⟨hray ⟨by linarith, by linarith [hr.2]⟩ hq,
        hne ⟨by linarith, by linarith [hr.2]⟩⟩, rfl⟩
  · rintro _ ⟨x, ⟨hx, hxp⟩, rfl⟩
    by_cases hb : x ∈ H.endChart.symm '' ball 0 (1 / 2)
    swap
    · exact ⟨x, hx, hfo x hb⟩
    rcases hcases x hx hb with rfl | ⟨q, hq, r, hr, rfl⟩
    · exact absurd rfl hxp
    refine ⟨chartPolar H (r / 2 + 1 / 4) (H.angle q),
      hray ⟨by linarith [hr.1], by linarith [hr.2]⟩ hq, ?_⟩
    rw [← turn_middle hE.piece.isTurn q,
      hfn _ ⟨by linarith [hr.1], by linarith [hr.2]⟩ _ (middle_mem q),
      show 2 * (r / 2 + 1 / 4 - 1 / 4) = r by ring]
  · rintro _ ⟨t, ht | ht, rfl⟩
    · refine ⟨_, hray (q := frontEnd s) ⟨ht.1, by linarith [ht.2]⟩ (matching_frontEnd s), ?_⟩
      show f _ = φ _
      rw [hE.apply_ray hfd _ ht, hE.torus.axis_eq_front s ⟨ht.1, by linarith [ht.2]⟩]
    · refine ⟨_, hray (q := backEnd s) (r := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        (matching_backEnd s), ?_⟩
      show f _ = φ _
      rw [hE.apply_ray hfd _ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        hE.torus.axis_eq_back s ⟨by linarith [ht.1], ht.2⟩]

end FloerTheory.BorderedUniqueness

end
