/-
Lemmas only: every region of curves and cores has points off bands that are thin enough.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Regions
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses

/-!
# Regions and thin bands

Each of the finitely many regions of a curve family and the cores of bands has a point with a
neighbourhood off all strips about the cores of one positive height.

## Main results

* `FloerTheory.BorderedUniqueness.eventually_forall_strip_ne`: one point.
* `FloerTheory.BorderedUniqueness.eventually_forall_region_far`: the heights.
-/

open Set Function Filter Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Manifold3
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {K : Set S} {G : Fin d → ℝ × ℝ → S} {a : Fin d → Circle → S}

omit [CompactSpace S] in
/-- A point off the cores is off all thin strips about them. -/
theorem eventually_forall_strip_ne (hG : IsBandFamily K G) {q : S}
    (hq : q ∉ circleSet (bandCurve G 0)) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i (r : ℝ × ℝ), |r.2| < ρ → G i r ≠ q := by
  have h0 : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  by_cases hband : ∃ i r, |(r : ℝ × ℝ).2| < 1 ∧ G i r = q
  · obtain ⟨i, r, hr, rfl⟩ := hband
    have hr0 : r.2 ≠ 0 := fun h => by
      refine hq (mem_iUnion.2 ⟨i, Circle.exp r.1, ?_⟩)
      rw [hG.bandCurve_exp h0]
      exact congrArg (G i) (Prod.ext rfl (by simp [Isotopy.wave, h]))
    filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 hr0)] with ρ hρ j r' hr' he
    have hr'1 : |r'.2| < 1 := hr'.trans (hρ.2.trans hr)
    obtain rfl := hG.eq_of_apply_eq j i r' r hr'1 hr he
    obtain ⟨e, -⟩ := (hG.isBand _).injective r' r hr'1 hr he
    rw [e] at hr'
    exact lt_irrefl _ (hr'.trans hρ.2)
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with ρ hρ i r hr he
    exact hband ⟨i, r, hr.trans hρ.2, he⟩

/-- Every region of a family and the cores has a point with a neighbourhood off thin strips about
the cores. -/
theorem eventually_forall_region_far (hG : IsBandFamily K G) (ha : IsCurveFamily a)
    (hab : Crosses a (bandCurve G 0)) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ p ∈ offCurves (range ∘ a) (range ∘ bandCurve G 0),
      ∃ q ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ bandCurve G 0)) p,
        q ∈ interior {q' | ∀ i (r : ℝ × ℝ), |r.2| < ρ → G i r ≠ q'} := by
  obtain ⟨B, hB, -, hdisj, hmeet⟩ := Diag.exists_finite_meetsEveryRegion ha
    (hG.isCurveFamily_bandCurve (v := 0) (by simp)) hab (W := (∅ : Set S)) finite_empty
    (empty_disjoint _)
  obtain ⟨ρ₀, hρ₀, hρ₀'⟩ := ((hB.eventually_all.2 fun q hq => eventually_forall_strip_ne hG
    fun h => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact disjoint_left.1 hdisj hq (mem_iUnion.2 ⟨k, Or.inr hk⟩)).and
    (Ioc_mem_nhdsGT one_pos)).exists
  filter_upwards [Ioo_mem_nhdsGT hρ₀'.1] with ρ hρ p hp
  have e : offCurves (range ∘ a) (range ∘ bandCurve G 0) =
      (⋃ k, (range ∘ a) k ∪ (range ∘ bandCurve G 0) k)ᶜ := by
    rw [iUnion_union_distrib]
    rfl
  rw [e] at hp ⊢
  obtain ⟨q, hq, hqp⟩ := hmeet p hp
  refine ⟨q, hqp, mem_interior.2
    ⟨(⋃ i, G i '' (Icc 0 (2 * π) ×ˢ Icc (-ρ) ρ))ᶜ, fun q' hq' i r hr hrq => ?_,
      (isClosed_iUnion_of_finite fun i => ((isCompact_Icc.prod isCompact_Icc).image
        (hG.isBand i).contMDiff.continuous).isClosed).isOpen_compl, fun hmem => ?_⟩⟩
  · refine hq' (mem_iUnion.2
      ⟨i, (toIcoMod Real.two_pi_pos 0 r.1, r.2), ⟨?_, abs_le.1 hr.le⟩, ?_⟩)
    · have h := toIcoMod_mem_Ico Real.two_pi_pos 0 r.1
      exact ⟨h.1, by linarith [h.2]⟩
    · have hper : Periodic (fun t => G i (t, r.2)) (2 * π) := fun t => (hG.isBand i).periodic t _
      rw [← hrq, toIcoMod, zsmul_eq_mul, hper.sub_int_mul_eq]
  · obtain ⟨i, r, ⟨-, hr⟩, hrq⟩ := mem_iUnion.1 hmem
    exact hρ₀ q hq i r ((abs_le.2 hr).trans_lt hρ.2) hrq

end FloerTheory.BorderedUniqueness

end
