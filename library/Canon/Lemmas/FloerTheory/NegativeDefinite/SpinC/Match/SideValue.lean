/-
The values at four pushes beside the two ends of an arc between crossings.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Match.CrossingValue

/-!
# Pushed values at the ends of an arc

Along an arc of one family the difference of the values at the two pushes is the jump across the
arc.  For an arc from a crossing with a second family to one with a third the pushed values at the
far crossing and the signed jump at the near one are the values at four pushes: of a point before
the arc and of one after it to opposite sides, and of one just inside the far end less one just
inside the near end to a common side.

## Main results

* `FloerTheory.NegativeDefinite.eventually_push_sub`: the difference of the two sides.
* `FloerTheory.NegativeDefinite.eventually_pushedValue_four`: the four pushes.
-/

noncomputable section

open Set Metric Filter Topology Complex HeegaardFloer HeegaardFloer.CurveFamily
  FloerAnalysis FloerAnalysis.TransverseField
open scoped Manifold ContDiff Real ComplexConjugate

namespace FloerTheory.NegativeDefinite

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {e e' e'' : Fin d → Circle → S} {P : S → ℤ} {je je' je'' : Fin d → ℤ}
  {Φ : ℝ → S → S} {V : S → ℂ}

/-- **The difference of the two sides.**  Off the other circles the value at the push of a point
of a circle to the side of positive times exceeds that on the other side by the signed jump. -/
theorem eventually_push_sub (hΦ : IsPush Φ V) (he : IsCurveFamily e) {se : Fin d → ℝ}
    (hPe : PointsTo e se V) {i : Fin d} {θ : ℝ}
    (hf : ∀ᶠ y in 𝓝 (e i (Circle.exp θ)), y ∉ range (e i) → ∀ᶠ z in 𝓝 y, P z = P y)
    {others : Set S} (hje : HasCircleJump P others (e i) (je i))
    (hout : e i (Circle.exp θ) ∉ others) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), P (Φ s (e i (Circle.exp θ))) - P (Φ (-s) (e i (Circle.exp θ))) =
      if 0 < se i then je i else -je i := by
  obtain ⟨n, -, hn⟩ := exists_eventually_hasJump (he.injective i) (he.contMDiff i)
    (he.velocity_ne_zero i) (x₀ := e i (Circle.exp θ)) (mem_chart_source ℂ _) hf
  obtain ⟨hJ, hpath⟩ := hn.self_of_nhds
  obtain rfl : n = je i := hJ.unique <| by
    filter_upwards [hje _ hout] with η hη
    simp only [sidePoint, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
    exact hη
  obtain ⟨hpos, hneg⟩ := hpath (fun s => Φ s (e i (Circle.exp θ))) (hΦ.apply_zero _)
    (hΦ.continuous.comp
      (by fun_prop : Continuous fun s : ℝ => (s, e i (Circle.exp θ)))).continuousAt
    _ (hasDerivAt_chartAt_push hΦ _)
  rw [coordVelocity, tangentCoordChange_self (mem_extChartAt_source _)] at hpos hneg
  have h := hPe i (Circle.exp θ)
  split_ifs with hse
  · exact hpos (pos_of_mul_pos_right h hse.le)
  · exact hneg (neg_of_mul_pos_right h (not_lt.1 hse))

omit [RiemannSurface S] in
/-- A function constant on the connected sets off a closed set is constant near the points off
it. -/
theorem eventually_eq_off_circles {C : Set S} (hC : IsClosed C)
    (hP : ∀ K : Set S, IsPreconnected K → K ⊆ Cᶜ → ∀ p ∈ K, ∀ q ∈ K, P p = P q) {y : S}
    (hy : y ∉ C) : ∀ᶠ z in 𝓝 y, P z = P y := by
  obtain ⟨K, hK, hKC, hKc⟩ : ∃ K ∈ 𝓝 y, K ⊆ Cᶜ ∧ IsPreconnected K := by
    set φ := chartAt ℂ y with hφ
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ((φ.isOpen_inter_preimage_symm
      hC.isOpen_compl).mem_nhds (x := φ y) ⟨φ.map_source (mem_chart_source ℂ y),
        by simpa [hφ, φ.left_inv (mem_chart_source ℂ y)] using hy⟩)
    refine ⟨φ.symm '' ball (φ y) r, ?_, ?_, ?_⟩
    · have h := φ.symm.image_mem_nhds (φ.map_source (mem_chart_source ℂ y))
        (ball_mem_nhds (φ y) hr)
      rwa [φ.left_inv (mem_chart_source ℂ y)] at h
    · rintro _ ⟨a, ha, rfl⟩
      exact (hball ha).2
    · exact (convex_ball _ _).isPreconnected.image _
        (φ.continuousOn_symm.mono fun a ha => (hball ha).1)
  filter_upwards [hK] with z hz using hP K hKc hKC z hz y (mem_of_mem_nhds hK)

/-- **The two points beside a crossing.**  The pushed values at a crossing exceed those at a
point beside it on the arc by as much as they fall short of those on the other side. -/
theorem eventually_pushedValue_crossing_add {T : Set S} (hΦ : IsPush Φ V) (he : IsCurveFamily e)
    (he' : IsCurveFamily e') (hcross : Crosses e e') {se se' : Fin d → ℝ}
    (hPe : PointsTo e se V) (hPe' : PointsTo e' se' V) (hT : IsClosed T)
    (hP : ∀ K : Set S, IsPreconnected K →
      K ⊆ ((⋃ k, range (e k)) ∪ T ∪ ⋃ k, range (e' k))ᶜ → ∀ p ∈ K, ∀ q ∈ K, P p = P q)
    (hje : ∀ k, HasCircleJump P (otherCircles e (Manifold3.circleSet e' ∪ T) k) (e k) (je k))
    (hje' : ∀ k, HasCircleJump P (otherCircles e' (Manifold3.circleSet e ∪ T) k) (e' k) (je' k))
    {i j : Fin d} {θ φ u w : ℝ} (hcr : e i (Circle.exp θ) = e' j (Circle.exp φ))
    (huw : (u - θ) * (w - θ) < 0) (hp : e i (Circle.exp θ) ∉ T)
    (harc : ∀ t ∈ uIcc u w, t ≠ θ → e i (Circle.exp t) ∉ Manifold3.circleSet e' ∪ T) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      pushedValue Φ s P (e i (Circle.exp θ)) - pushedValue Φ s P (e i (Circle.exp w)) =
        pushedValue Φ s P (e i (Circle.exp u)) - pushedValue Φ s P (e i (Circle.exp θ)) := by
  set κ := (conj (velocity (e i) (Circle.exp θ)) * velocity (e' j) (Circle.exp φ)).im with hκ
  have hκ0 : κ ≠ 0 := hcross i j _ _ hcr
  have hθ : θ ∈ uIcc u w := by
    rcases mul_neg_iff.1 huw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [mem_uIcc]
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  have h₁ := eventually_pushedValue_crossing_sub hΦ he he' hcross hPe hPe' hT hP hje hje' hcr
    (fun h => by simp [h] at huw : w ≠ θ) hp fun t ht =>
      harc t (uIcc_subset_uIcc hθ right_mem_uIcc ht)
  have h₂ := eventually_pushedValue_crossing_sub hΦ he he' hcross hPe hPe' hT hP hje hje' hcr
    (fun h => by simp [h] at huw : u ≠ θ) hp fun t ht =>
      harc t (uIcc_subset_uIcc hθ left_mem_uIcc ht)
  filter_upwards [h₁, h₂] with s s₁ s₂
  have e₁ : (0 < (w - θ) * κ) ↔ ¬ 0 < (u - θ) * κ := by
    have hneg : (u - θ) * κ * ((w - θ) * κ) < 0 := by
      have h : 0 < κ * κ := mul_self_pos.2 hκ0
      nlinarith [mul_neg_of_neg_of_pos huw h]
    rcases mul_neg_iff.1 hneg with ⟨a, b⟩ | ⟨a, b⟩
    · exact iff_of_false b.not_gt (not_not.2 a)
    · exact iff_of_true b a.not_gt
  by_cases h : 0 < (u - θ) * κ
  · rw [if_pos h] at s₂
    rw [if_neg fun h' => e₁.1 h' h] at s₁
    linarith
  · rw [if_neg h] at s₂
    rw [if_pos (e₁.2 h)] at s₁
    linarith

/-- **The four pushes.**  For an arc from a crossing with the second family to one with the third
the pushed values at the second crossing and the signed jump at the first are the values at the
pushes of the outer points to opposite sides and of the inner ones to a common side. -/
theorem eventually_pushedValue_four (hΦ : IsPush Φ V) (he : IsCurveFamily e)
    (he' : IsCurveFamily e') (he'' : IsCurveFamily e'') (h' : Crosses e e') (h'' : Crosses e e'')
    {se se' se'' : Fin d → ℝ} (hPe : PointsTo e se V) (hPe' : PointsTo e' se' V)
    (hPe'' : PointsTo e'' se'' V)
    (hP : ∀ K : Set S, IsPreconnected K →
      K ⊆ (Manifold3.circleSet e ∪ Manifold3.circleSet e' ∪ Manifold3.circleSet e'')ᶜ →
        ∀ p ∈ K, ∀ q ∈ K, P p = P q)
    (hje : ∀ k, HasCircleJump P
      (otherCircles e (Manifold3.circleSet e' ∪ Manifold3.circleSet e'') k) (e k) (je k))
    (hje' : ∀ k, HasCircleJump P
      (otherCircles e' (Manifold3.circleSet e ∪ Manifold3.circleSet e'') k) (e' k) (je' k))
    (hje'' : ∀ k, HasCircleJump P
      (otherCircles e'' (Manifold3.circleSet e ∪ Manifold3.circleSet e') k) (e'' k) (je'' k))
    {i j l : Fin d} {θ θ' φ φ' u₀ u₁ w₀ w₁ : ℝ}
    (hx : e i (Circle.exp θ) = e' j (Circle.exp φ))
    (hv : e i (Circle.exp θ') = e'' l (Circle.exp φ'))
    (hu : (u₀ - θ) * (u₁ - θ) < 0) (hw : (w₀ - θ') * (w₁ - θ') < 0)
    (hxT : e i (Circle.exp θ) ∉ Manifold3.circleSet e'')
    (hvT : e i (Circle.exp θ') ∉ Manifold3.circleSet e')
    (hxarc : ∀ t ∈ uIcc u₀ u₁, t ≠ θ →
      e i (Circle.exp t) ∉ Manifold3.circleSet e' ∪ Manifold3.circleSet e'')
    (hvarc : ∀ t ∈ uIcc w₀ w₁, t ≠ θ' →
      e i (Circle.exp t) ∉ Manifold3.circleSet e' ∪ Manifold3.circleSet e'') :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      pushedValue Φ s P (e i (Circle.exp θ')) +
          (pushedValue Φ s P (e i (Circle.exp θ)) - pushedValue Φ s P (e i (Circle.exp u₁))) =
        P (Φ s (e i (Circle.exp u₀))) + P (Φ (-s) (e i (Circle.exp w₁))) +
          P (Φ s (e i (Circle.exp w₀))) - P (Φ s (e i (Circle.exp u₁))) := by
  have hc' : IsClosed (Manifold3.circleSet e') :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (he'.continuous k)).isClosed
  have hc'' : IsClosed (Manifold3.circleSet e'') :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (he''.continuous k)).isClosed
  have hc : IsClosed (Manifold3.circleSet e) :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (he.continuous k)).isClosed
  have hK : ∀ K : Set S, IsPreconnected K → K ⊆ ((⋃ k, range (e k)) ∪
      Manifold3.circleSet e'' ∪ ⋃ k, range (e' k))ᶜ → ∀ p ∈ K, ∀ q ∈ K, P p = P q :=
    fun K h1 h2 => hP K h1 (h2.trans (compl_subset_compl.2 fun y hy => by
      rcases hy with (h | h) | h
      exacts [Or.inl (Or.inl h), Or.inr h, Or.inl (Or.inr h)]))
  have s₁ := eventually_pushedValue_crossing_add hΦ he he' h' hPe hPe' hc'' hK hje hje' hx hu hxT
    hxarc
  have s₂ := eventually_pushedValue_crossing_add hΦ he he'' h'' hPe hPe'' hc' hP
    (fun k => by rw [union_comm]; exact hje k) hje'' hv hw hvT
    fun t ht h => by rw [union_comm]; exact hvarc t ht h
  have hside : ∀ t, e i (Circle.exp t) ∉ Manifold3.circleSet e' ∪ Manifold3.circleSet e'' →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), P (Φ s (e i (Circle.exp t))) - P (Φ (-s) (e i (Circle.exp t))) =
        if 0 < se i then je i else -je i := by
    intro t ht
    have hout : e i (Circle.exp t) ∉
        otherCircles e (Manifold3.circleSet e' ∪ Manifold3.circleSet e'') i := by
      rintro (hm | hm)
      · exact ht hm
      · simp only [mem_iUnion₂] at hm
        obtain ⟨k, hk, hkm⟩ := hm
        exact Set.disjoint_left.1 (he.disjoint hk) hkm (mem_range_self _)
    refine eventually_push_sub hΦ he hPe ?_ (hje i) hout
    have hoth : ∀ᶠ y in 𝓝 (e i (Circle.exp t)),
        y ∉ otherCircles e (Manifold3.circleSet e' ∪ Manifold3.circleSet e'') i :=
      (((hc'.union hc'').union ((Set.toFinite _).isClosed_biUnion fun k _ =>
        (isCompact_range (he.continuous k)).isClosed)).isOpen_compl).mem_nhds hout
    filter_upwards [hoth] with y hy hyi
    refine eventually_eq_off_circles ((hc.union hc').union hc'') hP fun h => ?_
    rcases h with (hm | hm) | hm
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hm
      by_cases hki : k = i
      · exact hyi (hki ▸ hk)
      · exact hy (Or.inr (mem_iUnion₂.2 ⟨k, hki, hk⟩))
    · exact hy (Or.inl (Or.inl hm))
    · exact hy (Or.inl (Or.inr hm))
  have hne : ∀ {u w θ : ℝ}, (u - θ) * (w - θ) < 0 → u ≠ θ ∧ w ≠ θ := fun h =>
    ⟨fun e => by simp [e] at h, fun e => by simp [e] at h⟩
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 :=
    nhdsWithin_mono _ fun s (hs : (0 : ℝ) < s) => ne_of_gt hs
  filter_upwards [hle s₁, hle s₂, hside u₀ (hxarc _ left_mem_uIcc (hne hu).1),
    hside u₁ (hxarc _ right_mem_uIcc (hne hu).2), hside w₀ (hvarc _ left_mem_uIcc (hne hw).1),
    hside w₁ (hvarc _ right_mem_uIcc (hne hw).2)] with s a₁ a₂ b₁ b₂ b₃ b₄
  simp only [pushedValue] at *
  linarith

end FloerTheory.NegativeDefinite

end
