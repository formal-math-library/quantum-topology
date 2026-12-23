/-
A diagram that consists of a single loop is the image of a generic closed curve.
-/
import Canon.Lemmas.MarkedSurface.CircleOnLine
import Canon.Lemmas.MarkedSurface.Crossings
import Canon.Lemmas.FurtherNotions.LoopClass.GenericLoop
import Canon.MarkedSurface.TorusLoopClass

/-!
# Diagrams that consist of a single loop

* `FurtherNotions.TorusBracket.isGenericLoop_of_isLoopDiagram`: the loop of a diagram that consists of
  a single loop, with the angle as parameter, is a generic closed curve.
-/

open Set Topology MarkedSurface FurtherNotions.LoopClass
open scoped Real

namespace FurtherNotions.TorusBracket

variable {S : Type*} [TopologicalSpace S]

/-- A path that runs injectively along an axis of a chart covers the axis near its centre. -/
theorem exists_pos_forall_mem_image {d : ℝ → S} {s δ : ℝ} (hd : Continuous d) (hδ : 0 < δ)
    (hi : InjOn d (Icc (s - δ) (s + δ))) {e : OpenPartialHomeomorph S ℂ} (he : d s ∈ e.source)
    (he0 : e (d s) = 0) {x y : ℂ → ℝ} (hx : Continuous x) (hx0 : x 0 = 0)
    (hxy : ∀ z w, x z = x w → y z = y w → z = w) (hy : ∀ᶠ u in 𝓝 s, y (e (d u)) = 0) :
    ∃ ε > 0, ∀ p ∈ e.source, y (e p) = 0 → |x (e p)| < ε → p ∈ d '' Icc (s - δ) (s + δ) := by
  obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff.1
    ((hd.continuousAt.eventually_mem (e.open_source.mem_nhds he)).and hy)
  set δ' := min δ (r / 2)
  have hδ' : 0 < δ' := lt_min hδ (half_pos hr)
  have hδ₁ : δ' ≤ δ := min_le_left _ _
  have hδ₂ : δ' ≤ r / 2 := min_le_right _ _
  have hu : ∀ t ∈ Icc (-δ') δ', d (s + t) ∈ e.source ∧ y (e (d (s + t))) = 0 := fun t ht =>
    hrs (by rw [Real.dist_eq, add_sub_cancel_left, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  obtain ⟨ε, hε, hεi⟩ := exists_pos_forall_abs_lt_mem_image (h := fun t => x (e (d (s + t)))) hδ'
    (hx.comp_continuousOn (e.continuousOn.comp (by fun_prop) fun t ht => (hu t ht).1))
    (fun t ht t' ht' htt' => by
      have h1 := e.injOn (hu t ht).1 (hu t' ht').1
        (hxy _ _ htt' ((hu t ht).2.trans (hu t' ht').2.symm))
      have h2 := hi ⟨by linarith [ht.1], by linarith [ht.2]⟩
        ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ h1
      linarith) (by simp [he0, hx0])
  refine ⟨ε, hε, fun p hp hyp hxp => ?_⟩
  obtain ⟨t, ht, htp⟩ := hεi _ hxp
  exact ⟨s + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    e.injOn (hu t ht).1 hp (hxy _ _ htp ((hu t ht).2.trans hyp.symm))⟩

/-- **A diagram that consists of a single loop** is the image of a generic closed curve. -/
theorem isGenericLoop_of_isLoopDiagram [T2Space S] {C : Set S} {c : C(Circle, S)}
    (h : IsLoopDiagram C c) : IsGenericLoop (fun u : ℝ => c (Circle.exp u)) (2 * π) := by
  obtain ⟨hC, hr, hinj, hst⟩ := h
  have hpi := Real.pi_pos
  set d : ℝ → S := fun u => c (Circle.exp u) with hddef
  have hd : Continuous d := by fun_prop
  have hcong : ∀ {s t : ℝ}, Circle.exp s = Circle.exp t ↔ Congruent (2 * π) s t := Circle.exp_eq_exp
  have hfin : {p | IsCrossing ∅ C p}.Finite := hC.finite_crossings
  have hcr : ∀ {s t}, d s = d t → ¬ Congruent (2 * π) s t → IsCrossing ∅ C (d s) := fun h hn =>
    (hinj _ _ h).resolve_left fun h1 => hn (hcong.1 h1)
  -- a crossing is isolated among the crossings
  have hiso : ∀ t, ∀ᶠ u in 𝓝 t, IsCrossing ∅ C (d u) → d u = d t := fun t => by
    have h1 : ({p | IsCrossing ∅ C p} \ {d t})ᶜ ∈ 𝓝 (d t) :=
      (hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [hd.continuousAt.eventually_mem h1] with u hu hx
    by_contra hne
    exact hu ⟨hx, hne⟩
  -- the loop does not stop at a crossing, and so it is injective near a crossing
  have hstop : ∀ s, IsCrossing ∅ C (d s) → ∀ᶠ u in 𝓝 s, d u = d s → Congruent (2 * π) u s :=
    fun s hs => by
      obtain ⟨e, -, -, -, he⟩ := hst _ hs
      exact (Circle.exp.continuous.continuousAt.eventually he).mono fun u hu h => hcong.1 (hu.2 h)
  have hloc : ∀ s, IsCrossing ∅ C (d s) → ∃ δ > 0, InjOn d (Icc (s - δ) (s + δ)) := fun s hs => by
    obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 ((hiso s).and (hstop s hs))
    refine ⟨min (δ / 2) (π / 2), lt_min (half_pos hδ) (half_pos hpi), fun u hu v hv huv => ?_⟩
    have h2 := min_le_left (δ / 2) (π / 2)
    have h3 := min_le_right (δ / 2) (π / 2)
    have h4 : ∀ w ∈ Icc (s - min (δ / 2) (π / 2)) (s + min (δ / 2) (π / 2)), dist w s < δ :=
      fun w hw => by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hw.1, hw.2]
    have h5 : Congruent (2 * π) u v := by
      by_contra hn
      have h6 := (h1 (h4 u hu)).1 (hcr huv hn)
      exact hn (((h1 (h4 u hu)).2 h6).trans ((h1 (h4 v hv)).2 (huv ▸ h6)).symm)
    exact h5.eq_of_abs_sub_lt (by positivity) (abs_lt.2
      ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩)
  -- another passage leaves the axis along which the loop runs
  have hoff : ∀ {s t : ℝ} {e : OpenPartialHomeomorph S ℂ} {x y : ℂ → ℝ}, d s = d t →
      ¬ Congruent (2 * π) s t → d s ∈ e.source → e (d s) = 0 → Continuous x → x 0 = 0 →
      (∀ z w, x z = x w → y z = y w → z = w) → (∀ᶠ u in 𝓝 s, y (e (d u)) = 0) →
      ∀ᶠ u in 𝓝 t, y (e (d u)) = 0 → d u = d t := by
    intro s t e x y hst hn he he0 hx hx0 hxy hy
    obtain ⟨δ₁, hδ₁, hi⟩ := hloc s (hcr hst hn)
    obtain ⟨A, B, hA, hB, hsA, htB, hAB⟩ := t2_separation fun h1 => hn (hcong.1 h1)
    obtain ⟨δ₂, hδ₂, hsub⟩ := Metric.eventually_nhds_iff.1
      (Circle.exp.continuous.continuousAt.eventually_mem (hA.mem_nhds hsA))
    have hδ : 0 < min δ₁ (δ₂ / 2) := lt_min hδ₁ (half_pos hδ₂)
    have h1 := min_le_left δ₁ (δ₂ / 2)
    have h2 := min_le_right δ₁ (δ₂ / 2)
    obtain ⟨ε, hε, hcover⟩ := exists_pos_forall_mem_image hd hδ
      (hi.mono (Icc_subset_Icc (by linarith) (by linarith))) he he0 hx hx0 hxy hy
    have hsmall : ∀ᶠ u in 𝓝 t, |x (e (d u))| < ε := by
      have h3 : ContinuousAt (fun u => |x (e (d u))|) t := (hx.continuousAt.comp
        ((e.continuousAt (hst ▸ he)).comp hd.continuousAt)).abs
      refine h3.eventually_lt continuousAt_const ?_
      rwa [← hst, he0, hx0, abs_zero]
    filter_upwards [hd.continuousAt.eventually_mem (e.open_source.mem_nhds (hst ▸ he)), hsmall,
      hiso t, Circle.exp.continuous.continuousAt.eventually_mem (hB.mem_nhds htB)]
      with u h3 h4 h5 h6 h7
    obtain ⟨v, hv, hvu⟩ := hcover _ h3 h7 h4
    have h8 : ¬ Congruent (2 * π) u v := fun h9 => disjoint_left.1 hAB (hsub (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hv.1, hv.2])) (hcong.2 h9 ▸ h6)
    exact h5 (hcr hvu.symm h8)
  refine ⟨by positivity, hd, fun u => by simp only [hddef, Circle.exp_add_two_pi],
    fun s t hc hn => ?_, hfin.subset ?_⟩
  · obtain ⟨e, he, he0, hKe, hev⟩ := hst _ (hcr hc hn)
    rw [image_inter_source_eq_iff] at hKe
    have him : ∀ᶠ u in 𝓝 s, (e (d u)).im = 0 :=
      (Circle.exp.continuous.continuousAt.eventually hev).mono fun u hu => hu.1
    have hre : ∀ t, d s = d t → ¬ Congruent (2 * π) s t → ∀ᶠ u in 𝓝 t, (e (d u)).re = 0 := by
      intro t hc hn
      have he' : d t ∈ e.source := hc ▸ he
      filter_upwards [hoff hc hn he he0 Complex.continuous_re Complex.zero_re
        (fun _ _ => Complex.ext) him,
        hd.continuousAt.eventually_mem (e.open_source.mem_nhds he')] with u hu hue
      rcases (hKe _ hue).1 (hr ▸ mem_range_self _) with h1 | h1
      · exact h1
      · rw [hu h1, ← hc, he0, Complex.zero_re]
    refine ⟨fun u hu => ?_, e, he, he0, him, hre t hc hn⟩
    by_contra! hcon
    -- a third passage would have to stay at the crossing
    have h1 := hoff (x := Complex.im) (y := Complex.re) (hc.symm.trans hu.symm)
      (fun h => hcon.2 h.symm) (hc ▸ he) (hc ▸ he0) Complex.continuous_im Complex.zero_im
      (fun _ _ h1 h2 => Complex.ext h2 h1) (hre t hc hn)
    obtain ⟨w, ⟨hw, hwu⟩, hne⟩ := ((((h1.and (hre u hu.symm fun h => hcon.1 h.symm)).and
      (hstop u (hu ▸ hcr hc hn))).and (Metric.ball_mem_nhds u (by positivity :
        0 < 2 * π))).filter_mono nhdsWithin_le_nhds : ∀ᶠ w in 𝓝[≠] u, _).and
        self_mem_nhdsWithin |>.exists
    exact hne ((hw.2 (hw.1.1 hw.1.2)).eq_of_abs_sub_lt (by positivity) hwu)
  · rintro _ ⟨s, t, rfl, ht, hn⟩
    exact hcr ht.symm hn

end FurtherNotions.TorusBracket
