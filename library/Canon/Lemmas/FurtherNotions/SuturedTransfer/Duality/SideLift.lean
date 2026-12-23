/-
Real lifts of maps to the circle on the two sides of a balanced diagram.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.LowerLift
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.FlowLift
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.SideLift
import Canon.Lemmas.Sutured.Slides.LowerKilled

/-!
# Lifts over the sides of a diagram

A map to the circle that is `1` on the boundary of a sutured manifold has a real lift, zero on the
boundary, at all points whose trajectory comes from the bottom level.  Off the lower circles of a
diagram the points of its surface are among them.

## Main results

* `FurtherNotions.SuturedTransfer.exists_lift_below`: the lift.
* `FurtherNotions.SuturedTransfer.exists_time_lt`: points that come from the bottom level.
* `FurtherNotions.SuturedTransfer.tendsto_cocompact_level`: the lift on the middle level tends to
  zero at its ends, off the circles.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology Sutured

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}

/-- **The lift from the bottom level.** -/
theorem exists_lift_below (h : IsHeightFlow v g Θ) (θ : C(M, Circle))
    (hθ : ∀ q ∈ (𝓡∂ 3).boundary M, θ q = 1) :
    ∃ c : ℝ, -1 < c ∧ ∃ F : M → ℝ, ContinuousOn F {q | ∃ t, g (Θ t q) < c} ∧
      (∀ q t, g (Θ t q) < c → Circle.exp (F q) = θ q) ∧
      ∀ q ∈ (𝓡∂ 3).boundary M, ∀ t, g (Θ t q) < c → F q = 0 := by
  have hg := h.contMDiff_height.continuous
  have hre : Continuous fun q => (θ q : ℂ).re :=
    Complex.continuous_re.comp (continuous_subtype_val.comp θ.continuous)
  obtain ⟨c, hc, hcθ⟩ : ∃ c : ℝ, -1 < c ∧ ∀ q, g q < c → 0 < (θ q : ℂ).re := by
    have hK : IsCompact {q : M | (θ q : ℂ).re ≤ 0} :=
      (isClosed_le hre continuous_const).isCompact
    have hK1 : ∀ q ∈ {q : M | (θ q : ℂ).re ≤ 0}, -1 < g q := fun q hq => by
      by_contra hlt
      have hb : q ∈ (𝓡∂ 3).boundary M := by
        rw [← ModelWithCorners.compl_interior]
        exact fun hi => hlt (abs_lt.1 (h.abs_lt_one q hi)).1
      have hq' : (θ q : ℂ).re ≤ 0 := hq
      rw [hθ q hb] at hq'
      norm_num at hq'
    rcases ({q : M | (θ q : ℂ).re ≤ 0}).eq_empty_or_nonempty with he | hne
    · exact ⟨0, by norm_num, fun q _ => not_le.1 fun hq => he.subset hq⟩
    · obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn hne hg.continuousOn
      exact ⟨g m, hK1 m hm, fun q hq => not_le.1 fun hq' => (hmin hq').not_gt hq⟩
  have hl : ContinuousOn (fun q => Complex.arg (θ q)) {q | g q < c} := fun q hq =>
    (ContinuousAt.comp (f := fun q => (θ q : ℂ)) (Complex.continuousAt_arg (Or.inl (hcθ q hq)))
      (continuous_subtype_val.comp θ.continuous).continuousAt).continuousWithinAt
  obtain ⟨F, hF, hFθ, hFl⟩ := exists_lift_flow h.continuous_flow h.map_zero h.map_add
    (isOpen_lt hg continuous_const)
    (fun q hq t ht => lt_of_le_of_lt (by simpa [h.map_zero] using h.monotone_height q ht) hq)
    θ.continuous hl fun q _ => Circle.exp_arg _
  refine ⟨c, hc, F, hF, fun q t ht => hFθ q t ht, fun q hq t ht => ?_⟩
  have hb : ∀ s, θ (Θ s q) = 1 := fun s => hθ _ (h.mem_boundary_flow hq s)
  have hs : ∀ s, g (Θ (t - s) (Θ s q)) < c := fun s => by rwa [← h.map_add, sub_add_cancel]
  have hc1 : Continuous fun s => F (Θ s q) :=
    hF.comp_continuous (h.continuous_orbit q) fun s => ⟨t - s, hs s⟩
  have e := Circle.isCoveringMap_exp.const_of_comp hc1 (fun s s' => by
    rw [hFθ _ _ (hs s), hFθ _ _ (hs s'), hb, hb]) 0 t
  simp only [h.map_zero] at e
  rw [e, hFl _ ht, hb t]
  simp

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {ι : S → M} {C : Fin d → Circle → S}
  {a : Fin d → M}

/-- A point of the lower side that is not at rest and does not come from a zero comes from the
bottom level. -/
theorem exists_time_lt (H : Slides.IsSideFlow ι C a v g Θ) {q : M} (hq : v q ≠ 0) (hg : g q ≤ 0)
    (hno : ∀ i, ¬ Tendsto (fun t => Θ t q) atBot (𝓝 (a i))) {c : ℝ} (hc : -1 < c) :
    ∃ t, g (Θ t q) < c := by
  rcases lt_or_ge (g q) c with hlt | hle
  · exact ⟨0, by rwa [H.flow.map_zero]⟩
  have hfin : {p | v p = 0 ∧ g p ∈ Icc ((c - 1) / 2) (g q)}.Finite :=
    (finite_range a).subset fun p hp =>
      H.mem_range p hp.1 (by linarith [hp.2.1]) (hp.2.2.trans hg)
  rcases H.flow.exists_time_or_tendsto_atBot hq (by linarith) hfin with ⟨t, ht⟩ | ⟨p, hp, hpI, hlim⟩
  · exact ⟨t, by linarith⟩
  · obtain ⟨i, rfl⟩ := H.mem_range p hp (by linarith [hpI.1]) (hpI.2.trans hg)
    exact absurd hlim (hno i)

/-- The boundary points of the lower side come from the bottom level. -/
theorem exists_time_lt_of_boundary (H : Slides.IsSideFlow ι C a v g Θ) {q : M}
    (hq : q ∈ (𝓡∂ 3).boundary M) (hg : g q ≤ 0) {c : ℝ} (hc : -1 < c) : ∃ t, g (Θ t q) < c := by
  rcases lt_or_ge (g q) c with hlt | hle
  · exact ⟨0, by rwa [H.flow.map_zero]⟩
  refine exists_time_lt H (fun h0 => ?_) hg (fun i hi => ?_) hc
  · obtain ⟨i, rfl⟩ := H.mem_range q h0 (by linarith) hg
    rw [← ModelWithCorners.compl_interior] at hq
    exact hq (H.mem_interior i)
  · obtain ⟨t, ht⟩ := (hi.eventually
      ((Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds (H.mem_interior i))).exists
    have := H.flow.mem_boundary_flow hq t
    rw [← ModelWithCorners.compl_interior] at this
    exact this ht

/-- The points of the middle level off the circles come from the bottom level. -/
theorem exists_time_lt_of_notMem (H : Slides.IsSideFlow ι C a v g Θ) {z : S}
    (hz : z ∉ Manifold3.circleSet C) {c : ℝ} (hc : -1 < c) : ∃ t, g (Θ t (ι z)) < c := by
  obtain ⟨h1, h2⟩ := H.range_eq.subset (mem_range_self z)
  refine exists_time_lt H (fun h0 => ?_) h2.le (fun i hi => hz ?_) hc
  · obtain ⟨i, hi⟩ := H.mem_range _ h0 (by linarith) h2.le
    have := H.height_neg i
    rw [hi, h2] at this
    exact lt_irrefl _ this
  · obtain ⟨w, hw, he⟩ := (H.image_range i).superset ⟨h1, h2, hi⟩
    exact mem_iUnion.2 ⟨i, H.isEmbedding.injective he ▸ hw⟩

omit [T2Space M] in
/-- **The lift on the middle level.**  A function on the manifold that is continuous at the points
of the middle level off the circles and at its boundary points, where it is zero, tends to zero at
the ends of the level. -/
theorem tendsto_cocompact_level [LocallyCompactSpace S] (H : Slides.IsSideFlow ι C a v g Θ)
    {F : M → ℝ} {U : Set M} (hF : ContinuousOn F U)
    (hU : ∀ z ∉ Manifold3.circleSet C, ι z ∈ U)
    (hUb : ∀ q ∈ (𝓡∂ 3).boundary M, g q = 0 → q ∈ U ∧ F q = 0) :
    Tendsto (F ∘ ι) (cocompact S) (𝓝 0) := by
  obtain ⟨L, hL, hCL⟩ := exists_compact_superset
    (isCompact_iUnion fun i => isCompact_range (H.isEmbedding_circle i).continuous)
  obtain ⟨N, hN, hNL⟩ := H.isEmbedding.isInducing.isOpen_iff.1 (isOpen_interior (s := L))
  have hZ : IsClosed ({q | g q = 0} ∩ Nᶜ) :=
    (isClosed_eq H.flow.contMDiff_height.continuous continuous_const).inter hN.isClosed_compl
  have hZU : {q | g q = 0} ∩ Nᶜ ⊆ U := fun q hq => by
    by_cases hb : q ∈ (𝓡∂ 3).boundary M
    · exact (hUb q hb hq.1).1
    · obtain ⟨z, rfl⟩ := H.range_eq.superset
        ⟨by rwa [← ModelWithCorners.compl_boundary], hq.1⟩
      exact hU z fun hz => hq.2 (hNL.superset (hCL hz))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hbad : IsCompact (({q | g q = 0} ∩ Nᶜ) ∩ F ⁻¹' {r | ε ≤ |r|}) :=
    ((hF.mono hZU).preimage_isClosed_of_isClosed hZ
      (isClosed_le continuous_const continuous_abs)).isCompact
  have hpre : IsCompact (ι ⁻¹' (({q | g q = 0} ∩ Nᶜ) ∩ F ⁻¹' {r | ε ≤ |r|})) := by
    rw [H.isEmbedding.isInducing.isCompact_iff, image_preimage_eq_of_subset]
    · exact hbad
    · rintro q ⟨hq, hqF⟩
      refine H.range_eq.superset ⟨?_, hq.1⟩
      rw [← ModelWithCorners.compl_boundary]
      intro hb
      have : ε ≤ |F q| := hqF
      rw [(hUb q hb hq.1).2, abs_zero] at this
      linarith
  filter_upwards [(hL.union hpre).compl_mem_cocompact] with z hz
  rw [Real.dist_eq, sub_zero]
  by_contra hlt
  exact hz (Or.inr ⟨⟨(H.range_eq.subset (mem_range_self z)).2,
    fun hzN => hz (Or.inl (interior_subset (hNL.subset hzN)))⟩, not_lt.1 hlt⟩)

end FurtherNotions.SuturedTransfer
