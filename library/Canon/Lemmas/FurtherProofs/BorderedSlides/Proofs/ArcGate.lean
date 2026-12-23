/-
The gate of a slide of an arc on the capped surface.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.FirstGate
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.ArcSlides
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.CappedPants

/-!
# Gates of slides of arcs

Between an arc and the α-circle over which it slides there is an open connected set off all
α-curves.  On the capped surface it borders on the lower circles of both.

## Main results

* `FurtherProofs.BorderedSlides.IsArcAnnulus.exists_gate`: the gate.
-/

open scoped Topology
open Set Function BorderedFloer BorderedFloer.Gluing
open FloerTheory.BorderedMoves (AlphaCurves slideAnnulus slideProfile)
open Manifold3 (circleSet)
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}

/-- A set off the closed chart and the α-curves is off the lower circles. -/
theorem disjoint_image_right_lower (hV : Disjoint V (closure H.endChart.source))
    (hα : Disjoint V H.alphaSet) :
    Disjoint (right C H '' V) (circleSet (lowerCircle C H)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨y, hy, rfl⟩ h
  exact Set.disjoint_left.1 hα hy ((right_mem_lower_iff C H
    (notMem_halfDisc (Set.disjoint_left.1 hV hy))).1 h)

/-- The image of a set off the closed chart, seen in the surface of the diagram. -/
theorem isImage_right (hV : Disjoint V (closure H.endChart.source)) :
    (right C H).IsImage V (right C H '' V) := fun _ hy =>
  (right C H).injOn.mem_image_iff
    (fun _ hx => mem_piece' C H (notMem_halfDisc (Set.disjoint_left.1 hV hx))) hy

/-- Near a point where a set ends only at α-curves its image ends only at lower circles. -/
theorem eventually_frontier_image_right (hV : Disjoint V (closure H.endChart.source))
    {y : H.Surface} (hy : y ∉ closure H.endChart.source)
    (h : ∀ᶠ x in 𝓝 y, x ∈ frontier V → x ∈ H.alphaSet) :
    ∀ᶠ q in 𝓝 (right C H y), q ∈ frontier (right C H '' V) → q ∈ circleSet (lowerCircle C H) := by
  have hs := mem_piece' C H (notMem_halfDisc hy)
  rw [← (right C H).map_nhds_eq hs, Filter.eventually_map]
  filter_upwards [h, (right C H).open_source.mem_nhds hs, isClosed_closure.isOpen_compl.mem_nhds hy]
    with x hx hxs hxc hxf
  exact (right_mem_lower_iff C H (notMem_halfDisc hxc)).2
    (hx (((isImage_right hV).frontier hxs).1 hxf))

/-- The points over the middle of the unit disc, outside it and below the height `t`, on the side
of the sign `s`. -/
def halfGate (s t : ℝ) : Set ℂ := {z | |z.re| < 1 ∧ 1 < ‖z‖ ∧ s * z.im ∈ Ioo 0 t}

/-- A half gate is open. -/
theorem isOpen_halfGate (s t : ℝ) : IsOpen (halfGate s t) :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_Ioo.preimage (continuous_const.mul Complex.continuous_im)))

/-- A half gate is connected. -/
theorem isPreconnected_halfGate {s t : ℝ} (hs : s ^ 2 = 1) (ht : 1 < t) :
    IsPreconnected (halfGate s t) := by
  have hr : ∀ {x : ℝ}, |x| < 1 →
      0 < √(1 - x ^ 2) ∧ √(1 - x ^ 2) < t ∧ √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := fun {x} hx => by
    have h1 : 0 < 1 - x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    exact ⟨Real.sqrt_pos.2 h1, (Real.sqrt_le_one.2 (by nlinarith [sq_nonneg x])).trans_lt ht,
      Real.sq_sqrt h1.le⟩
  have h : halfGate s t =
      (fun q : ℝ × ℝ => (⟨q.1, s * ((1 - q.2) * √(1 - q.1 ^ 2) + q.2 * t)⟩ : ℂ)) ''
        (Ioo (-1) 1 ×ˢ Ioo 0 1) := by
    ext z
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨hr0, hrt, hr2⟩ := hr h1
      set r := √(1 - z.re ^ 2)
      have h5 : r < s * z.im := by
        have h6 : 1 < z.re * z.re + z.im * z.im := by
          rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
          nlinarith
        nlinarith [mul_pow s z.im 2]
      refine ⟨(z.re, (s * z.im - r) / (t - r)), ⟨abs_lt.1 h1, div_pos (by linarith) (by linarith),
        (div_lt_one (by linarith)).2 (by linarith)⟩, Complex.ext rfl ?_⟩
      have h7 : t - r ≠ 0 := by linarith
      show s * ((1 - (s * z.im - r) / (t - r)) * r + (s * z.im - r) / (t - r) * t) = z.im
      field_simp
      linear_combination (t - r) * z.im * hs
    · rintro ⟨⟨x, τ⟩, ⟨hx, hτ⟩, rfl⟩
      obtain ⟨hr0, hrt, hr2⟩ := hr (abs_lt.2 hx)
      set r := √(1 - x ^ 2)
      set m := (1 - τ) * r + τ * t with hm
      have h1 : r < m := by nlinarith [hτ.1]
      have h2 : m < t := by nlinarith [hτ.2]
      have h3 : s * (s * m) = m := by linear_combination m * hs
      refine ⟨abs_lt.2 hx, ?_, ?_⟩
      · have h4 : 1 < Complex.normSq ⟨x, s * m⟩ := by
          rw [Complex.normSq_mk]
          nlinarith [mul_pow s m 2]
        rw [Complex.normSq_eq_norm_sq] at h4
        exact (one_lt_sq_iff₀ (norm_nonneg _)).1 h4
      · show s * (s * m) ∈ Ioo 0 t
        rw [h3]
        exact ⟨hr0.trans h1, h2⟩
  rw [h]
  refine ((convex_Ioo (-1 : ℝ) 1).prod (convex_Ioo (0 : ℝ) 1)).isPreconnected.image _ ?_
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

/-- The two ends of a half gate. -/
theorem mem_closure_halfGate {s t u : ℝ} (hs : s ^ 2 = 1) (ht : 1 < t) (hu : u ∈ Icc 1 t) :
    (⟨0, s * u⟩ : ℂ) ∈ closure (halfGate s t) := by
  have hc : Continuous fun u : ℝ => (⟨0, s * u⟩ : ℂ) := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  rw [← closure_Ioo ht.ne] at hu
  refine closure_mono ?_ (image_closure_subset_closure_image hc (mem_image_of_mem _ hu))
  rintro _ ⟨v, hv, rfl⟩
  have h3 : s * (s * v) = v := by linear_combination v * hs
  refine ⟨by simp, ?_, ?_⟩
  · have h4 : 1 < Complex.normSq ⟨0, s * v⟩ := by
      rw [Complex.normSq_mk]
      nlinarith [mul_pow s v 2, hv.1]
    rw [Complex.normSq_eq_norm_sq] at h4
    exact (one_lt_sq_iff₀ (norm_nonneg _)).1 h4
  · show s * (s * v) ∈ Ioo 0 t
    rw [h3]
    exact ⟨by linarith [hv.1], hv.2⟩

variable {A : AlphaCurves H 1} {b : Bool} {i : Fin (2 * k)} {j : Fin H.alphaCount} {U : Set ℂ}
  {g : ℂ → H.Surface}

/-- Between the arc before the slide and the circle there is a connected open set off the α-curves
which ends, next to both, at these curves only. -/
theorem IsArcAnnulus.exists_halfGate (h : IsArcAnnulus A b i j U g) :
    ∃ V : Set H.Surface, IsOpen V ∧ IsPreconnected V ∧ V ⊆ g '' slideGate ∧
      Disjoint V (closure H.endChart.source) ∧ Disjoint V H.alphaSet ∧
      ∀ R ∈ ({range (H.arc i), range (H.alpha j)} : Set (Set H.Surface)), ∃ y ∈ R,
        y ∉ closure H.endChart.source ∧ y ∈ closure V ∧
          ∀ᶠ x in 𝓝 y, x ∈ frontier V → x ∈ H.alphaSet := by
  obtain ⟨c, hcs, hcg, hc, -⟩ := h.exists_chart
  obtain ⟨s, t, hs, ht, ht3, hsub, hheight⟩ : ∃ s t : ℝ, s ^ 2 = 1 ∧ 1 < t ∧ t ≤ 3 ∧
      halfGate s t ⊆ slideGate ∧ ∀ z : ℂ, |z.re| < 1 →
        (z.im = (if b then slideProfile z.re else 2) ↔ s * z.im = t) := by
    cases b
    · refine ⟨1, 2, by norm_num, by norm_num, by norm_num, fun z hz => ?_, fun z _ => by simp⟩
      obtain ⟨h1, h2, h3, h4⟩ := hz
      exact ⟨h2, by linarith, by linarith, by linarith⟩
    · refine ⟨-1, 3, by norm_num, by norm_num, by norm_num, fun z hz => ?_, fun z hz => ?_⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hz
        exact ⟨h2, by linarith, by linarith, by linarith⟩
      · rw [if_pos rfl, slideProfile_of_abs_le (by linarith)]
        constructor <;> intro h' <;> linarith
  have hsa : slideGate ⊆ slideAnnulus := fun z hz => ⟨hz.1.le, le_of_lt <|
    norm_lt_four_of_strip (x := z.re) (y := z.im) (by linarith [hz.2.1])
      (by rw [slideProfile_of_abs_le hz.2.1.le]; linarith [hz.2.2.1]) (by linarith [hz.2.2.2])⟩
  have hVU : halfGate s t ⊆ U := (hsub.trans hsa).trans h.subset
  set V : Set H.Surface := g '' halfGate s t with hV
  have hann : V ⊆ g '' slideAnnulus := image_mono (hsub.trans hsa)
  have hclosed : Disjoint V (closure H.endChart.source) := h.disjoint_chart.mono_left hann
  have hI : c.IsImage (halfGate s t) V := fun z hz => by
    rw [hV, ← hcg]
    exact c.injOn.mem_image_iff (hcs ▸ hVU) hz
  have hcirc : ∀ z ∈ slideAnnulus, g z ∈ range (H.alpha j) ↔ ‖z‖ = 1 := fun z hz => by
    rw [← h.image_sphere, h.injOn.mem_image_iff (fun y hy => h.subset ?_) (h.subset hz),
      mem_sphere_zero_iff_norm]
    have hy := mem_sphere_zero_iff_norm.1 hy
    exact ⟨hy.ge, by linarith⟩
  have harc : ∀ z ∈ slideAnnulus, |z.re| < 1 → (g z ∈ range (H.arc i) ↔ s * z.im = t) :=
    fun z hz hz1 => (h.mem_iff h.arc_inter hz).trans (hheight z hz1)
  have hn : ∀ u ∈ Icc 1 t, ‖(⟨0, s * u⟩ : ℂ)‖ = u := fun u hu => by
    have h1 : ‖(⟨0, s * u⟩ : ℂ)‖ ^ 2 = u ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      linear_combination u ^ 2 * hs
    exact (pow_left_inj₀ (norm_nonneg _) (by linarith [hu.1]) two_ne_zero).1 h1
  have key : ∀ u ∈ Icc 1 t, (⟨0, s * u⟩ : ℂ) ∈ slideAnnulus ∧ g ⟨0, s * u⟩ ∈ closure V ∧
      ∀ᶠ x in 𝓝 (g ⟨0, s * u⟩), x ∈ frontier V → x ∈ H.alphaSet := by
    intro u hu
    have hsu : s * (s * u) = u := by linear_combination u * hs
    have hz : (⟨0, s * u⟩ : ℂ) ∈ slideAnnulus := by
      show ‖(⟨0, s * u⟩ : ℂ)‖ ∈ Icc 1 4
      rw [hn u hu]
      exact ⟨hu.1, by linarith [hu.2]⟩
    have hzc : (⟨0, s * u⟩ : ℂ) ∈ c.source := hcs ▸ h.subset hz
    refine ⟨hz, ?_, ?_⟩
    · have := (hI.closure hzc).2 (mem_closure_halfGate hs ht hu)
      rwa [hcg] at this
    · have h1 : ∀ᶠ z in 𝓝 (⟨0, s * u⟩ : ℂ), |z.re| < 1 ∧ 0 < s * z.im ∧ ‖z‖ < 4 :=
        ((isOpen_lt Complex.continuous_re.abs continuous_const).inter
          ((isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)).inter
            (isOpen_lt continuous_norm continuous_const))).mem_nhds
          ⟨by simp, by show 0 < s * (s * u); linarith [hu.1],
            (hn u hu).trans_lt (by linarith [hu.2])⟩
      have h2 : closure (halfGate s t) ⊆ {z | 1 ≤ ‖z‖ ∧ s * z.im ≤ t} :=
        closure_minimal (fun z hz => ⟨hz.2.1.le, hz.2.2.2.le⟩)
          ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le (continuous_const.mul Complex.continuous_im) continuous_const))
      rw [← hcg, ← c.map_nhds_eq hzc, Filter.eventually_map]
      filter_upwards [h1, c.open_source.mem_nhds hzc] with z hz1 hzs hzf
      have hzf := (hI.frontier hzs).1 hzf
      rw [(isOpen_halfGate s t).frontier_eq] at hzf
      obtain ⟨h3, h4⟩ := h2 hzf.1
      have hza : z ∈ slideAnnulus := ⟨h3, hz1.2.2.le⟩
      rw [hcg]
      rcases h3.eq_or_lt with h5 | h5
      · exact .inl (.inr (mem_iUnion.2 ⟨j, (hcirc z hza).2 h5.symm⟩))
      rcases h4.eq_or_lt with h6 | h6
      · exact .inr (mem_iUnion.2 ⟨i, (harc z hza hz1.1).2 h6⟩)
      · exact absurd ⟨hz1.1, h5, hz1.2.1, h6⟩ hzf.2
  refine ⟨V, ?_, ?_, image_mono hsub, hclosed, ?_, ?_⟩
  · have := c.isOpen_image_source_inter (isOpen_halfGate s t)
    rwa [inter_eq_right.2 (hcs ▸ hVU), hcg] at this
  · refine (isPreconnected_halfGate hs ht).image _ ?_
    rw [← hcg]
    exact c.continuousOn.mono (hcs ▸ hVU)
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ((hp | hl) | hl)
    · exact Set.disjoint_left.1 hclosed ⟨z, hz, rfl⟩
        (subset_closure (mem_singleton_iff.1 hp ▸ H.endChart_spec.1))
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hl
      rcases eq_or_ne l j with rfl | hlj
      · exact hz.2.1.ne' ((hcirc z (hsa (hsub hz))).1 hl)
      · exact Set.disjoint_left.1 (h.disjoint_alpha l hlj) (hann ⟨z, hz, rfl⟩) hl
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hl
      rcases eq_or_ne l i with rfl | hli
      · exact hz.2.2.2.ne ((harc z (hsa (hsub hz)) hz.1).1 hl)
      · exact Set.disjoint_left.1 (h.disjoint_arc l hli) (hann ⟨z, hz, rfl⟩) hl
  · have hoff : ∀ u ∈ Icc 1 t, g ⟨0, s * u⟩ ∉ closure H.endChart.source := fun u hu =>
      Set.disjoint_left.1 h.disjoint_chart (mem_image_of_mem g (key u hu).1)
    rintro _ (rfl | rfl)
    · have hu : t ∈ Icc 1 t := ⟨ht.le, le_rfl⟩
      exact ⟨_, (harc _ (key t hu).1 (by simp)).2 (by linear_combination t * hs), hoff t hu,
        (key t hu).2⟩
    · have hu : (1 : ℝ) ∈ Icc 1 t := ⟨le_rfl, ht.le⟩
      exact ⟨_, (hcirc _ (key 1 hu).1).2 (hn 1 hu), hoff 1 hu, (key 1 hu).2⟩

/-- **The gate of an arc and a circle** on the capped surface. -/
theorem IsArcAnnulus.exists_gate (C : AnalyticBorderedDiagram Z.reverse)
    (h : IsArcAnnulus A b i j U g) :
    ∃ Q : Set (Capped C H), IsOpen Q ∧ IsPreconnected Q ∧ Q ⊆ outer C H ∧
      Disjoint Q (circleSet (lowerCircle C H)) ∧ (∀ ρ ∈ Ioo (1 / 2 : ℝ) 1, segPoint C H ρ ∉ Q) ∧
      Borders Q (.inr i) ∧ Borders Q (.inl (.inr j)) ∧ Q ⊆ right C H '' (g '' slideGate) := by
  obtain ⟨V, hVo, hVc, hVg, hV, hVα, hR⟩ := h.exists_halfGate
  have hcl : ∀ y ∈ V, y ∉ closure H.endChart.source := fun y hy => Set.disjoint_left.1 hV hy
  have hsrc : V ⊆ (right C H).source := fun y hy => mem_piece' C H (notMem_halfDisc (hcl y hy))
  have hborder : ∀ {R x}, R ∈ ({range (H.arc i), range (H.alpha j)} : Set (Set H.Surface)) →
      (∀ y ∈ R, y ∉ closure H.endChart.source → right C H y ∈ range (lowerCircle C H x)) →
      Borders (right C H '' V) x := fun {R x} hRm hRx => by
    obtain ⟨y, hyR, hyc, hyV, hy⟩ := hR R hRm
    exact ⟨right C H y, hRx y hyR hyc, right_mem_outer C hyc,
      ((isImage_right hV).closure (mem_piece' C H (notMem_halfDisc hyc))).2 hyV,
      eventually_frontier_image_right hV hyc hy⟩
  refine ⟨right C H '' V, (right C H).isOpen_image_of_subset_source hVo hsrc,
    hVc.image _ ((right C H).continuousOn.mono hsrc), ?_, disjoint_image_right_lower hV hVα, ?_,
    hborder (.inl rfl) fun y hy hyc => ?_, hborder (.inr rfl) fun y hy _ => ?_, image_mono hVg⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact right_mem_outer C (hcl y hy)
  · rintro ρ hρ ⟨y, hy, he⟩
    exact right_ne_segPoint C (hcl y hy) hρ he
  · exact (range_gluedArcCircle C H i).superset
      ((right_mem_gluedArc_iff (notMem_halfDisc hyc) i).2 hy)
  · obtain ⟨u, rfl⟩ := hy
    exact ⟨u, rfl⟩

end FurtherProofs.BorderedSlides
