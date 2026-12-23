/-
The sectors at the punctures of identified bordered diagrams.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EulerHeight
import Canon.Lemmas.FloerTheory.BorderedPairing.Sectors
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Match.Sectors
import Canon.Lemmas.FurtherProofs.BorderedInvariance.MatchedCurves

/-!
# Sectors under matches

Near the puncture the ends of the arcs cut the surface into sectors.  An identification that is
smooth off the punctures keeps the ends, so it carries a sector to one with the same two ends in its
closure.  There being at least four ends, this is the sector between them, and a function on the
regions has the same values there.

## Main results

* `FurtherProofs.BorderedInvariance.isOpen_endSector`: sectors are open.
* `FurtherProofs.BorderedInvariance.EndMatch.exists_mem_endSector`: sectors are kept.
* `FurtherProofs.BorderedInvariance.EndMatch.apply_sectorPoint`: the values in the sectors.
-/

open scoped Topology Real
open Set Filter Metric BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.BorderedInvariance

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}

/-- The polar coordinates of the chart are continuous. -/
theorem continuousAt_chartPolar {v : ℝ × ℝ} (hv : v.1 ∈ Ico (0 : ℝ) 1) :
    ContinuousAt (fun v : ℝ × ℝ => chartPolar H v.1 v.2) v :=
  (H.endChart.continuousAt_symm (mem_endChart_target H ((norm_polar hv.1).trans_lt hv.2))).comp
    (f := fun v : ℝ × ℝ => (v.1 : ℂ) * Complex.exp ((v.2 : ℂ) * Complex.I)) (by fun_prop)

/-- Sectors are open. -/
theorem isOpen_endSector (a b : ℝ) : IsOpen (endSector H a b) := by
  have h : endSector H a b = H.endChart.symm '' (Complex.exp '' (Iio 0 ×ℂ Ioo a b)) := by
    rw [image_image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
      refine ⟨Real.log r + θ * Complex.I,
        ⟨by simpa using Real.log_neg hr.1 hr.2, by simpa using hθ⟩, ?_⟩
      simp only [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr.1]
      rfl
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨(Real.exp w.re, w.im), ⟨⟨Real.exp_pos _, Real.exp_lt_one_iff.2 hw.1⟩, hw.2⟩, ?_⟩
      simp only [chartPolar, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  rw [h]
  refine H.endChart.isOpen_image_symm_of_subset_target
    (Complex.isOpenMap_exp _ (isOpen_Iio.reProdIm isOpen_Ioo)) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact mem_endChart_target H ((Complex.norm_exp w).trans_lt (Real.exp_lt_one_iff.2 hw.1))

/-- The whole chart without the puncture is a sector. -/
theorem mem_endSector_of_mem_source {x : H.Surface} (hx : x ∈ H.endChart.source)
    (hne : x ≠ H.puncture) : x ∈ endSector H (-(2 * π)) (2 * π) := by
  set z := H.endChart x with hz
  have hz1 : ‖z‖ < 1 := by
    simpa [H.endChart_spec.2.2.1] using H.endChart.map_source hx
  refine ⟨(‖z‖, Complex.arg z), ⟨⟨norm_pos_iff.2 (chart_ne_zero H hx hne), hz1⟩, ?_, ?_⟩, ?_⟩
  · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
  · linarith [Complex.arg_le_pi z, Real.pi_pos]
  · simp only [chartPolar, Complex.norm_mul_exp_arg_mul_I]
    exact H.endChart.left_inv hx

variable {p p' q : Fin (4 * k)} {a b : ℝ}

/-- Only the two ends of a sector are in its closure. -/
theorem eq_or_eq_of_mem_closure (h : IsGap H p p' a b) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hq : chartPolar H r (H.angle q) ∈ closure (endSector H a b)) : q = p ∨ q = p' := by
  have hs : (1 + r) / 2 ∈ Ioo r 1 := ⟨by linarith [hr.2], by linarith [hr.2]⟩
  set F : ℝ × ℝ → H.Surface := fun v => chartPolar H v.1 v.2
  have hK : IsClosed (F '' Icc 0 ((1 + r) / 2) ×ˢ Icc a b) :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn fun v hv =>
      (continuousAt_chartPolar ⟨hv.1.1, hv.1.2.trans_lt hs.2⟩).continuousWithinAt).isClosed
  have hV : IsOpen (H.endChart.symm '' ball 0 ((1 + r) / 2)) :=
    H.endChart.isOpen_image_symm_of_subset_target isOpen_ball
      (H.endChart_spec.2.2.1 ▸ ball_subset_ball hs.2.le)
  obtain ⟨⟨r', φ⟩, ⟨hr', hφ⟩, he⟩ := closure_minimal (by
    rintro _ ⟨hx, ⟨r', φ⟩, ⟨hr', hφ⟩, rfl⟩
    exact ⟨(r', φ), ⟨⟨hr'.1.le, ((chartPolar_mem_ball_iff H ⟨hr'.1.le, hr'.2⟩ hs.2.le).1 hx).le⟩,
      Ioo_subset_Icc_self hφ⟩, rfl⟩) hK
    (hV.inter_closure ⟨(chartPolar_mem_ball_iff H ⟨hr.1.le, hr.2⟩ hs.2.le).2 hs.1, hq⟩)
  change r' ∈ Icc 0 ((1 + r) / 2) at hr'
  change φ ∈ Icc a b at hφ
  obtain rfl : r' = r := by
    have h1 := H.endChart.symm.injOn (mem_endChart_target H ((norm_polar hr'.1).trans_lt
      (hr'.2.trans_lt hs.2))) (mem_endChart_target H ((norm_polar hr.1.le).trans_lt hr.2)) he
    rw [← norm_polar (θ := φ) hr'.1, h1, norm_polar hr.1.le]
  have hexp := circleExp_eq_iff.2 ((chartPolar_eq_iff H hr hr).1 he).2
  obtain ⟨h1, h2⟩ := h.exp_ends
  have hinj : ∀ q', Circle.exp φ = Circle.exp (H.angle q') → q = q' := fun q' h' =>
    Strips.Adjunction.injective_exp_angle H (circleExp_eq_iff.1 (hexp.symm.trans h'))
  rcases hφ.1.eq_or_lt with rfl | ha
  · exact .inl (hinj p h1)
  rcases hφ.2.eq_or_lt with rfl | hb
  · exact .inr (hinj p' h2)
  exact absurd ⟨q, hexp⟩ (h.not_isEndLift ⟨ha, hb⟩)

/-- A connected part of the chart off the curves lies in one sector. -/
theorem subset_endSector [NeZero k] (h : IsGap H p p' a b) {T : Set H.Surface}
    (hT : IsPreconnected T) (hs : T ⊆ H.endChart.source) (hc : Disjoint T (H.alphaSet ∪ H.betaSet))
    (hne : (T ∩ endSector H a b).Nonempty) : T ⊆ endSector H a b := by
  refine hT.subset_of_closure_inter_subset (isOpen_endSector a b) hne fun y ⟨hy, hyT⟩ => ?_
  have hz := H.endChart.map_source (hs hyT)
  rw [H.endChart_spec.2.2.1] at hz
  obtain ⟨q, q', c, d, hgap, θ, hθ, hr, he⟩ := exists_endSector hz
    (by rw [H.endChart.left_inv (hs hyT)]; exact disjoint_left.1 hc hyT)
  rw [H.endChart.left_inv (hs hyT)] at he
  have hyS : y ∈ endSector H c d := ⟨(_, θ), ⟨hr, hθ⟩, he.symm⟩
  obtain ⟨_, ⟨⟨r, φ⟩, ⟨hr', hφ⟩, rfl⟩, ⟨r₁, φ₁⟩, ⟨hr₁, hφ₁⟩, he₁⟩ :=
    mem_closure_iff.1 hy _ (isOpen_endSector c d) hyS
  obtain ⟨-, -, rfl, rfl⟩ := h.unique hgap hφ₁ hφ
    (circleExp_eq_iff.2 ((chartPolar_eq_iff H hr₁ hr').1 he₁).2)
  exact hyS

/-- Gaps are determined by their ends. -/
theorem eq_of_isGap {c d : ℝ} (h : IsGap H p p' a b) (h' : IsGap H p p' c d) : a = c ∧ b = d := by
  rcases h with ⟨h1, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ <;>
    rcases h' with ⟨h3, rfl, rfl⟩ | ⟨h3, h4, rfl, rfl⟩
  exacts [⟨rfl, rfl⟩, by omega, by omega, ⟨rfl, rfl⟩]

variable {a' b' : ℝ}

/-- **Sectors are kept**: some point of a sector is carried into the sector with the same ends. -/
theorem EndMatch.exists_mem_endSector [NeZero k] (e : EndMatch H H') (h : IsGap H p p' a b)
    (h' : IsGap H' p p' a' b') : ∃ x ∈ endSector H a b, e.map x ∈ endSector H' a' b' := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  obtain ⟨hp, hp0, ht, -, -⟩ := H.endChart_spec
  have hev : ∀ᶠ x in 𝓝 H.puncture, e.map x ∈ H'.endChart.source ∧
      ∀ q, e.map x ∈ endRay H' q ↔ x ∈ endRay H q :=
    Eventually.and (e.map.continuous.continuousAt.preimage_mem_nhds (by
      rw [e.map_puncture]
      exact H'.endChart.open_source.mem_nhds H'.endChart_spec.1)) (eventually_all.2 e.map_end)
  have h0 : H.endChart.symm 0 = H.puncture := by rw [← hp0, H.endChart.left_inv hp]
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1
    ((H.endChart.continuousAt_symm (by simp [ht])).preimage_mem_nhds (h0.symm ▸ hev))
  set s := min ε 1
  have hs : 0 < s := lt_min hε one_pos
  have hnear : ∀ r ∈ Ioo 0 s, ∀ θ, e.map (chartPolar H r θ) ∈ H'.endChart.source ∧
      ∀ q, e.map (chartPolar H r θ) ∈ endRay H' q ↔ chartPolar H r θ ∈ endRay H q := fun r hr θ =>
    hsub (mem_ball_zero_iff.2 ((norm_polar hr.1.le).trans_lt (hr.2.trans_le (min_le_left _ _))))
  set G : ℝ × ℝ → H'.Surface := fun v => e.map (chartPolar H v.1 v.2)
  have hG : ∀ v : ℝ × ℝ, v.1 ∈ Ioo 0 s → ContinuousAt G v := fun v hv =>
    e.map.continuous.continuousAt.comp
      (continuousAt_chartPolar ⟨hv.1.le, hv.2.trans_le (min_le_right _ _)⟩)
  set T := G '' Ioo 0 s ×ˢ Ioo a b
  have hsec : ∀ v ∈ Ioo 0 s ×ˢ Ioo a b, chartPolar H v.1 v.2 ∈ endSector H a b := fun v hv =>
    ⟨v, ⟨⟨hv.1.1, hv.1.2.trans_le (min_le_right _ _)⟩, hv.2⟩, rfl⟩
  have hTs : T ⊆ H'.endChart.source := by
    rintro _ ⟨v, hv, rfl⟩
    exact (hnear _ hv.1 _).1
  have hTc : Disjoint T (H'.alphaSet ∪ H'.betaSet) := disjoint_left.2 (by
    rintro _ ⟨v, hv, rfl⟩ hc
    exact h.endSector_subset (hsec v hv) (e.map_mem_curves_iff.1 hc))
  have hmid : (s / 2, (a + b) / 2) ∈ Ioo 0 s ×ˢ Ioo a b :=
    ⟨⟨by linarith, by linarith⟩, by linarith [h.lt], by linarith [h.lt]⟩
  have hx := hTs (mem_image_of_mem G hmid)
  have hz := H'.endChart.map_source hx
  rw [H'.endChart_spec.2.2.1] at hz
  obtain ⟨q, q', c, d, hgap, θ, hθ, hr, he⟩ := exists_endSector hz
    (by rw [H'.endChart.left_inv hx]; exact disjoint_left.1 hTc (mem_image_of_mem G hmid))
  rw [H'.endChart.left_inv hx] at he
  have hxS : G (s / 2, (a + b) / 2) ∈ endSector H' c d := ⟨(_, θ), ⟨hr, hθ⟩, he.symm⟩
  have hTS := subset_endSector hgap ((isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    fun v hv => (hG v hv.1).continuousWithinAt) hTs hTc ⟨_, mem_image_of_mem G hmid, hxS⟩
  -- the two ends of the sector are carried into the closure
  have hend : ∀ t ∈ Icc a b, ∀ o, Circle.exp t = Circle.exp (H.angle o) → o = q ∨ o = q' := by
    intro t htab o ho
    have hcl : G (s / 2, t) ∈ closure T :=
      (hG (s / 2, t) hmid.1).continuousWithinAt.mem_closure_image (by
        rw [closure_prod_eq, closure_Ioo h.lt.ne]
        exact ⟨subset_closure hmid.1, htab⟩)
    have hpt : chartPolar H (s / 2) t = chartPolar H (s / 2) (H.angle o) := by
      rw [chartPolar, chartPolar, circleExp_eq_iff.1 ho]
    obtain ⟨r, hr, hre⟩ := ((hnear _ hmid.1 t).2 o).2
      ⟨s / 2, ⟨hmid.1.1, hmid.1.2.trans_le (min_le_right _ _)⟩, hpt.symm⟩
    exact eq_or_eq_of_mem_closure hgap hr (mem_of_eq_of_mem hre (closure_mono hTS hcl))
  obtain ⟨h1, h2⟩ := h.exp_ends
  have e1 := hend a (left_mem_Icc.2 h.lt.le) p h1
  have e2 := hend b (right_mem_Icc.2 h.lt.le) p' h2
  obtain ⟨rfl, rfl⟩ : p = q ∧ p' = q' := by
    simp only [IsGap] at h hgap
    simp only [Fin.ext_iff] at e1 e2 ⊢
    omega
  obtain ⟨rfl, rfl⟩ := eq_of_isGap hgap h'
  exact ⟨_, hsec _ hmid, hxS⟩

/-- Each chosen point at the puncture lies in a sector whose ends depend on its number only. -/
theorem exists_isGap_sectorPoint [NeZero k] (j : Fin (4 * k + 1)) :
    ∃ p p' : Fin (4 * k), ∀ H : AnalyticBorderedDiagram Z, ∃ a b, IsGap H p p' a b ∧
      H.sectorPoint j ∈ endSector H a b := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  have hj := j.2
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  let first : Fin (4 * k) := ⟨0, by omega⟩
  let last : Fin (4 * k) := ⟨4 * k - 1, by omega⟩
  by_cases hmid : 0 < (j : ℕ) ∧ (j : ℕ) < 4 * k
  · refine ⟨⟨j, hmid.2⟩, ⟨j - 1, by omega⟩, fun H => ⟨_, _, .inl ⟨by simp; omega, rfl, rfl⟩, ?_⟩⟩
    obtain ⟨θ, -, hθ, he⟩ := FloerTheory.BorderedPairing.exists_inSector_sectorPoint H j
    exact ⟨(1 / 2, θ), ⟨hhalf, (hθ.2 _).2 le_rfl, (hθ.2 ⟨j - 1, by omega⟩).1 (by simp only; omega)⟩,
      by simp [chartPolar, he]⟩
  · refine ⟨first, last, fun H => ⟨_, _, .inr ⟨rfl, by simp only [last]; omega, rfl, rfl⟩, ?_⟩⟩
    obtain ⟨θ, hθI, hθ, he⟩ := FloerTheory.BorderedPairing.exists_inSector_sectorPoint H j
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · exact ⟨(1 / 2, θ), ⟨hhalf, (hθ.2 first).2 (by omega),
        by linarith [hθI.2, (H.angle_spec.2 last).1]⟩, by simp [chartPolar, he]⟩
    · refine ⟨(1 / 2, θ + 2 * π), ⟨hhalf, by linarith [hθI.1, (H.angle_spec.2 first).2],
        by linarith [(hθ.2 last).1 (by simp only [last]; omega)]⟩, ?_⟩
      simp [chartPolar, he, add_mul, Complex.exp_add]

/-- The chosen points at the punctures lie in sectors off the curves, of which the first has a point
that is carried into the second. -/
theorem EndMatch.exists_sectors (e : EndMatch H H') (j : Fin (4 * k + 1)) : ∃ a b a' b',
    endSector H a b ⊆ (H.alphaSet ∪ H.betaSet)ᶜ ∧
    endSector H' a' b' ⊆ (H'.alphaSet ∪ H'.betaSet)ᶜ ∧
    H.sectorPoint j ∈ endSector H a b ∧ H'.sectorPoint j ∈ endSector H' a' b' ∧
    ∃ x ∈ endSector H a b, e.map x ∈ endSector H' a' b' := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hoff : ∀ T : AnalyticBorderedDiagram Z,
        endSector T (-(2 * π)) (2 * π) ⊆ (T.alphaSet ∪ T.betaSet)ᶜ := by
      rintro T _ ⟨v, ⟨hr, -⟩, rfl⟩ hm
      obtain ⟨q, -⟩ := (chartPolar_mem_curves_iff hr).1 hm
      exact q.elim0
    have hpt : ∀ T : AnalyticBorderedDiagram Z,
        T.sectorPoint j ∈ endSector T (-(2 * π)) (2 * π) := fun T => by
      obtain ⟨θ, hθ, -, he⟩ := FloerTheory.BorderedPairing.exists_inSector_sectorPoint T j
      exact ⟨(1 / 2, θ), ⟨by norm_num, hθ.1, hθ.2.trans_lt Real.two_pi_pos⟩,
        by simp [chartPolar, he]⟩
    have h0 : chartPolar H 0 0 = H.puncture := by
      rw [chartPolar, Complex.ofReal_zero, zero_mul, ← H.endChart_spec.2.1,
        H.endChart.left_inv H.endChart_spec.1]
    have hcont : ContinuousAt (fun r : ℝ => e.map (chartPolar H r 0)) 0 :=
      e.map.continuous.continuousAt.comp
        ((continuousAt_chartPolar (v := (0, 0)) ⟨le_rfl, one_pos⟩).comp
          (f := fun r : ℝ => (r, (0 : ℝ))) (by fun_prop))
    obtain ⟨r, hr, hr1⟩ := ((hcont.eventually_mem (H'.endChart.open_source.mem_nhds (by
      rw [h0, e.map_puncture]
      exact H'.endChart_spec.1))).filter_mono nhdsWithin_le_nhds |>.and
        (Ioo_mem_nhdsGT one_pos)).exists
    have hx : chartPolar H r 0 ∈ endSector H (-(2 * π)) (2 * π) :=
      ⟨(r, 0), ⟨hr1, by constructor <;> linarith [Real.pi_pos]⟩, rfl⟩
    exact ⟨_, _, _, _, hoff H, hoff H', hpt H, hpt H', _, hx, mem_endSector_of_mem_source hr
      fun h => hoff H hx (.inl (.inl (.inl (e.map_eq_puncture_iff.1 h))))⟩
  · have : NeZero k := ⟨hk.ne'⟩
    obtain ⟨p, p', hpp⟩ := exists_isGap_sectorPoint (Z := Z) j
    obtain ⟨a, b, h, hs⟩ := hpp H
    obtain ⟨a', b', h', hs'⟩ := hpp H'
    exact ⟨a, b, a', b', h.endSector_subset, h'.endSector_subset, hs, hs',
      e.exists_mem_endSector h h'⟩

/-- **The values in the sectors** of a function on the regions are kept. -/
theorem EndMatch.apply_sectorPoint (e : EndMatch H H') {n : H.Surface → ℤ}
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a) (j : Fin (4 * k + 1)) :
    n (e.map.symm (H'.sectorPoint j)) = n (H.sectorPoint j) := by
  obtain ⟨a, b, a', b', hc, hc', hs, hs', x, hx, hx'⟩ := e.exists_sectors j
  have h1 := hn _ (hc hs) x ((isPreconnected_endSector a b).subset_connectedComponentIn hs hc hx)
  have h2 := e.apply_symm_eq hn _ (hc' hs') _
    ((isPreconnected_endSector a' b').subset_connectedComponentIn hs' hc' hx')
  rw [← h1, ← h2, Homeomorph.symm_apply_apply]

end FurtherProofs.BorderedInvariance

end
