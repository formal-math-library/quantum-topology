/-
The strip and the triangle are regions of the plane with strip-like ends.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Corner
import Canon.Published2.PlaneOperator

/-!
# Strip-like ends of the strip and of the triangle

The strip `[0, 1] × ℝ` has two ends, with the coordinates of the strip itself.  The triangle is the
strip without the origin.  Its third end is the puncture, with the coordinates `cornerPoint`.

## Main results

* `Published2.Links.PlaneEnds.hasStripLikeEnds_strip`
* `Published2.Links.PlaneEnds.hasStripLikeEnds_triangle`
-/

open Set HeegaardFloer FarFloer.ContactIndependence FarFloer.Signs Topology Published2.PlaneOperator

open scoped ContDiff

namespace Published2.Links.PlaneEnds

/-- The strip has unique derivatives. -/
theorem uniqueDiffOn_strip : UniqueDiffOn ℝ strip :=
  (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ

/-- The boundary of the strip consists of its two edges. -/
theorem mem_frontier_strip {p : ℝ × ℝ} : p ∈ frontier strip ↔ p.1 = 0 ∨ p.1 = 1 := by
  rw [strip, frontier_prod_univ_eq, frontier_Icc zero_le_one]
  simp

/-- Near an edge the strip is given by a linear inequality. -/
theorem exists_halfPlane {p : ℝ × ℝ} (hp : p.1 = 0 ∨ p.1 = 1) : ∃ f : ℝ × ℝ → ℝ,
    ContDiff ℝ ∞ f ∧ fderiv ℝ f p ≠ 0 ∧ ∀ᶠ q in 𝓝 p, q ∈ strip ↔ 0 ≤ f q := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  rcases hp with hp | hp
  · refine ⟨fun q => q.1, contDiff_fst, fun h => ?_, ?_⟩
    · simpa [h1.fderiv] using DFunLike.congr_fun h (1, 0)
    · filter_upwards [(isOpen_lt continuous_fst (continuous_const (y := (1 : ℝ)))).mem_nhds
        (show p.1 < 1 by rw [hp]; exact one_pos)] with q hq
      exact ⟨fun h => h.1.1, fun h => ⟨⟨h, le_of_lt hq⟩, trivial⟩⟩
  · refine ⟨fun q => 1 - q.1, contDiff_const.sub contDiff_fst, fun h => ?_, ?_⟩
    · simpa [(h1.const_sub 1).fderiv] using DFunLike.congr_fun h (1, 0)
    · filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_fst).mem_nhds
        (show 0 < p.1 by rw [hp]; exact one_pos)] with q hq
      exact ⟨fun h => sub_nonneg.2 h.1.2, fun h => ⟨⟨le_of_lt hq, sub_nonneg.1 h⟩, trivial⟩⟩

/-- The ends of the strip leave every compact set. -/
theorem exists_notMem_id {K : Set (ℝ × ℝ)} (hK : IsCompact K) (σ : ℤˣ) :
    ∃ r, ∀ q ∈ endStrip σ r, id q ∉ K := by
  obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
  refine ⟨r, fun q hq h => ?_⟩
  have h1 := abs_le.1 ((norm_snd_le q).trans (hr q h))
  have h2 := hq.2
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at h2 <;> linarith [h1.1, h1.2]

/-- **The strip** has two strip-like ends, with the coordinates of the strip itself. -/
theorem hasStripLikeEnds_strip : HasStripLikeEnds strip (fun _ : ℤˣ => id) id 0 where
  smooth_boundary p hp := exists_halfPlane (mem_frontier_strip.1 hp.2)
  contDiffOn _ := contDiffOn_id
  holomorphic σ q hq := by simp [fderivWithin_id (uniqueDiffOn_strip q hq.1)]
  injective σ τ q hq q' hq' h := by
    obtain rfl : q = q' := h
    refine ⟨?_, rfl⟩
    have h1 := hq.2
    have h2 := hq'.2
    rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl <;>
      simp at h1 h2 ⊢ <;> linarith
  mapsTo _ _ hq := hq.1
  mem_frontier_iff _ _ _ := mem_frontier_strip
  exists_notMem σ _ _ hK := exists_notMem_id hK σ
  isCompact r hr := by
    have h : strip \ ⋃ σ : ℤˣ, id '' endStrip (id σ) r = Icc 0 1 ×ˢ Icc (-r) r := by
      ext q
      simp only [mem_sdiff, mem_iUnion, image_id, not_exists, mem_prod]
      refine ⟨fun h => ⟨h.1.1, ?_, ?_⟩, fun h => ⟨⟨h.1, trivial⟩, fun σ hσ => ?_⟩⟩
      · by_contra hr'
        exact h.2 (-1) ⟨h.1, by simp; linarith⟩
      · by_contra hr'
        exact h.2 1 ⟨h.1, by simpa using hr'⟩
      · have h1 := hσ.2
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at h1 <;> linarith [h.2.1, h.2.2]
    rw [h]
    exact isCompact_Icc.prod isCompact_Icc

/-- The boundary of the triangle consists of the points of its edges. -/
theorem mem_frontier_triangleStrip {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    p ∈ frontier triangleStrip ↔ p.1 = 0 ∨ p.1 = 1 := by
  have h : interior triangleStrip = interior strip ∩ {0}ᶜ := by
    rw [triangleStrip, sdiff_eq, interior_inter, isOpen_compl_singleton.interior_eq]
  rw [← mem_frontier_strip, frontier, frontier, h]
  exact ⟨fun h => ⟨subset_closure hp.1, fun hi => h.2 ⟨hi, hp.2⟩⟩,
    fun h => ⟨subset_closure hp, fun hi => h.2 hi.1⟩⟩

/-- The coordinates of the third end send exactly the edges to the boundary. -/
theorem fst_cornerPoint_eq_zero_iff {q : ℝ × ℝ} (hs : q ∈ strip) (hq : q.2 < 0) :
    (cornerPoint q).1 = 0 ↔ q.1 = 0 ∨ q.1 = 1 := by
  have h1 : (halfPlanePoint q).im = Real.exp (-(Real.pi * q.2)) * Real.sin (Real.pi * q.1) := by
    rw [halfPlanePoint_re_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have h2 : ((halfPlanePoint q - 1) / (halfPlanePoint q + 1)).im =
      2 * (halfPlanePoint q).im / Complex.normSq (halfPlanePoint q + 1) := by
    rw [Complex.div_im, ← sub_div]
    congr 1
    simp
    ring
  have h3 := Complex.normSq_pos.2 (add_one_ne_zero hq)
  rw [cornerPoint, fst_equivRealProd_log, div_eq_zero_iff, or_iff_left Real.pi_ne_zero,
    Complex.arg_eq_zero_iff, and_iff_right (re_cornerQuotient_pos hq).le, h2, div_eq_zero_iff,
    or_iff_left h3.ne', mul_eq_zero, or_iff_right two_ne_zero, h1, mul_eq_zero,
    or_iff_right (Real.exp_pos _).ne']
  constructor
  · intro h
    by_contra! hne
    refine (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (lt_of_le_of_ne hs.1.1 hne.1.symm))
      ?_).ne' h
    exact mul_lt_of_lt_one_right Real.pi_pos (lt_of_le_of_ne hs.1.2 hne.2)
  · rintro (h | h) <;> simp [h]

/-- **The triangle** has three strip-like ends: the two ends of the strip and the puncture. -/
theorem hasStripLikeEnds_triangle :
    ∃ R, HasStripLikeEnds triangleStrip ![id, cornerPoint, id] ![-1, -1, 1] R := by
  obtain ⟨T, hT⟩ := exists_forall_norm_cornerPoint_lt one_pos
  set R := max 1 T with hR
  have hn : ∀ q : ℝ × ℝ, q.2 < -R → |(cornerPoint q).2| < 1 := fun q hq =>
    (norm_snd_le (cornerPoint q)).trans_lt (hT q (by linarith [le_max_right 1 T]))
  have h1 : 1 ≤ R := le_max_left 1 T
  have e0 : ∀ (r : ℝ) (q : ℝ × ℝ), q ∈ endStrip (-1) r ↔ q ∈ strip ∧ q.2 < -r := fun r q => by
    simp [endStrip, lt_neg]
  have e1 : ∀ (r : ℝ) (q : ℝ × ℝ), q ∈ endStrip 1 r ↔ q ∈ strip ∧ r < q.2 := fun r q => by
    simp [endStrip]
  refine ⟨R, fun p hp => ?_, fun i => ?_, fun i q hq => ?_, fun i j q hq q' hq' h => ?_,
    fun i q hq => ?_, fun i q hq => ?_, fun i K hKU hK => ?_, fun r hr => ?_⟩
  · obtain ⟨f, hf, hd, h⟩ := exists_halfPlane ((mem_frontier_triangleStrip hp.1).1 hp.2)
    refine ⟨f, hf, hd, ?_⟩
    filter_upwards [h, isOpen_compl_singleton.mem_nhds hp.1.2] with q hq hq0
    exact ⟨fun h => hq.1 h.1, fun h => ⟨hq.2 h, hq0⟩⟩
  · fin_cases i
    exacts [contDiffOn_id, contDiffOn_cornerPoint.mono fun q hq =>
      ((e0 R q).1 hq).2.trans_le (by linarith), contDiffOn_id]
  · fin_cases i
    · simp [fderivWithin_id (uniqueDiffOn_strip q hq.1)]
    · have h := (hasFDerivAt_cornerPoint (((e0 R q).1 hq).2.trans_le
        (by linarith))).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_strip q hq.1)
      simp [h]
    · simp [fderivWithin_id (uniqueDiffOn_strip q hq.1)]
  · fin_cases i <;> fin_cases j <;> simp at hq hq' h ⊢ <;> simp only [e0, e1] at hq hq'
    · exact h
    · have := abs_lt.1 (hn q' hq'.2)
      rw [← h] at this
      linarith
    · rw [h] at hq
      linarith
    · have := abs_lt.1 (hn q hq.2)
      rw [h] at this
      linarith
    · rw [← cornerCoordinate_cornerPoint (hq.2.trans_le (by linarith)) hq.1.1, h,
        cornerCoordinate_cornerPoint (hq'.2.trans_le (by linarith)) hq'.1.1]
    · have := abs_lt.1 (hn q hq.2)
      rw [h] at this
      linarith
    · rw [h] at hq
      linarith
    · have := abs_lt.1 (hn q' hq'.2)
      rw [← h] at this
      linarith
    · exact h
  · fin_cases i <;> simp at hq ⊢ <;> simp only [e0, e1] at hq
    · refine ⟨hq.1, fun h => ?_⟩
      simp [mem_singleton_iff.1 h] at hq
      linarith
    · exact (cornerPoint_mem hq.1 (hq.2.trans_le (by linarith))).1
    · refine ⟨hq.1, fun h => ?_⟩
      simp [mem_singleton_iff.1 h] at hq
      linarith
  · have hid : q ∈ strip → |q.2| > R → (q ∈ frontier triangleStrip ↔ q.1 = 0 ∨ q.1 = 1) :=
      fun hs ht => mem_frontier_triangleStrip ⟨hs, fun h => by
        simp [mem_singleton_iff.1 h] at ht
        linarith⟩
    fin_cases i <;> simp at hq ⊢ <;> simp only [e0, e1] at hq
    · exact hid hq.1 (lt_abs.2 (Or.inr (by linarith)))
    · have ht : q.2 < 0 := hq.2.trans_le (by linarith)
      have hc := cornerPoint_mem hq.1 ht
      rw [mem_frontier_triangleStrip hc.1, ← fst_cornerPoint_eq_zero_iff hq.1 ht]
      exact or_iff_left fun h => by linarith [hc.2]
    · exact hid hq.1 (lt_abs.2 (Or.inl hq.2))
  · fin_cases i
    · exact exists_notMem_id hK (-1)
    · obtain ⟨ε, hε, hεK⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl 0 fun h => (hKU h).2 rfl
      obtain ⟨r, hr⟩ := exists_forall_norm_cornerPoint_lt hε
      exact ⟨r, fun q hq => hεK (mem_ball_zero_iff.2 (hr q ((e0 r q).1 hq).2.le))⟩
    · exact exists_notMem_id hK 1
  · obtain ⟨ε, hε, hε2, hcase⟩ := exists_cornerCoordinate_lt r
    obtain ⟨u, hu, hur⟩ := (continuousOn_iff'.1 contDiffOn_cornerCoordinate.continuousOn)
      {q | q.2 < -r} (isOpen_lt continuous_snd continuous_const)
    have h : triangleStrip \ ⋃ i, ![id, cornerPoint, id] i '' endStrip (![-1, -1, 1] i) r =
        ((Icc (0 : ℝ) 1 ×ˢ Icc (-r) r) ∩ {x | ε ≤ ‖x‖}) ∩ (u ∩ {p | p.1 < 1 / 2})ᶜ := by
      ext p
      have hp : p ∈ triangleStrip → p.1 < 1 / 2 → (p ∈ u ↔ (cornerCoordinate p).2 < -r) :=
        fun h h' => by
          have := Set.ext_iff.1 hur p
          simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, h, h', and_true] at this
          exact this.symm
      have hi : p ∈ ⋃ i, ![id, cornerPoint, id] i '' endStrip (![-1, -1, 1] i) r ↔
          (p ∈ strip ∧ p.2 < -r) ∨ (p ∈ strip ∧ r < p.2) ∨
            ∃ q ∈ strip, q.2 < -r ∧ cornerPoint q = p := by
        simp only [mem_iUnion, Fin.exists_fin_succ]
        simp [e0, e1, and_assoc, or_comm (a := p ∈ strip ∧ r < p.2)]
      rw [mem_sdiff, hi]
      constructor
      · rintro ⟨h, h'⟩
        rw [not_or, not_or] at h'
        have hε' : ε ≤ ‖p‖ := by
          by_contra! hlt
          have hs : p.1 < 1 / 2 := (le_abs_self p.1).trans_lt
            ((norm_fst_le p).trans_lt (hlt.trans hε2))
          exact h'.2.2 ⟨_, (cornerCoordinate_mem h hs).1, hcase p h hlt,
            cornerPoint_cornerCoordinate h hs⟩
        refine ⟨⟨⟨h.1.1, not_lt.1 fun hl => h'.1 ⟨h.1, hl⟩, not_lt.1 fun hl => h'.2.1 ⟨h.1, hl⟩⟩,
          hε'⟩, fun hu => h'.2.2 ⟨_, (cornerCoordinate_mem h hu.2).1, (hp h hu.2).1 hu.1,
            cornerPoint_cornerCoordinate h hu.2⟩⟩
      · rintro ⟨⟨⟨h, hr1, hr2⟩, hn⟩, hu⟩
        refine ⟨⟨⟨h, trivial⟩, fun h0 => ?_⟩, ?_⟩
        · rw [mem_singleton_iff.1 h0, mem_ofPred_eq, norm_zero] at hn
          linarith
        · rintro (h' | h' | ⟨q, hq, ht, rfl⟩)
          · linarith [h'.2]
          · linarith [h'.2]
          · have ht0 : q.2 < 0 := ht.trans_le (by linarith)
            have hc := cornerPoint_mem hq ht0
            exact hu ⟨(hp hc.1 hc.2).2 (by rwa [cornerCoordinate_cornerPoint ht0 hq.1]), hc.2⟩
    rw [h]
    exact ((isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const continuous_norm)).inter_right
        (hu.inter (isOpen_lt continuous_fst continuous_const)).isClosed_compl

end Published2.Links.PlaneEnds
