/-
Parts of pages with strips shortened at their two ends by different amounts.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Page

/-!
# Changes of the strips of a page

A part of a page that the strips cross in shorter strips is a page with the shorter strips.  These
are given by a change of the first coordinate that keeps the middle; the second coordinate is
changed in such a way that the diagonal stays the diagonal.

## Main definitions

* `FurtherProofs.ContactClass.IsStripChange σ`: a change of the first coordinate.
* `FurtherProofs.ContactClass.changeStrip σ`: the change of both coordinates.

## Main results

* `FurtherProofs.ContactClass.hasLocalDegree_comp_of_ne`: a change of the parameter that nowhere
  points backwards keeps the local degree.
* `FurtherProofs.ContactClass.IsPage.changeStrip`: the smaller page.
-/

open Set Function Filter Metric FloerAnalysis FloerAnalysis.Contact HeegaardFloer
open scoped Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **Changes of the parameter.**  A change `g` of the parameter of an injective map keeps the local
degree when near the point `a` it nowhere moves points in the direction opposite to the given
one. -/
theorem hasLocalDegree_comp_of_ne {G : ℂ → S} {U : Set ℂ} (hU : IsOpen U) (hc : ContinuousOn G U)
    (hi : InjOn G U) {g : ℂ → ℂ} {a : ℂ} (ha : g a ∈ U) (hg : ∀ᶠ z in 𝓝 a, ContinuousAt g z)
    (hne : ∀ᶠ z in 𝓝 a, z ≠ a → ∀ t ∈ Icc (0 : ℝ) 1, t * (g z - g a) + (1 - t) * (z - a) ≠ 0)
    {n : ℤ} (hn : HasLocalDegree G (g a) n) : HasLocalDegree (G ∘ g) a n := by
  set φ := chartAt ℂ (G (g a))
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.1 (hc.isOpen_inter_preimage hU φ.open_source) (g a)
    ⟨ha, mem_chart_source ℂ _⟩
  obtain ⟨δ, hδ, hδg⟩ := Metric.eventually_nhds_iff.1
    ((hg.and hne).and (hg.self_of_nhds.eventually_mem (ball_mem_nhds (g a) hR)))
  filter_upwards [hn, Ioo_mem_nhdsGT (lt_min hδ hR)] with r hr hrδ
  have hz : ∀ z : ℂ, ‖z‖ = 1 → ‖(r : ℂ) * z‖ = r := fun z hz => by
    rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrδ.1]
  have hd : ∀ z : ℂ, ‖z‖ = 1 → dist (a + r * z) a < δ := fun z hz' => by
    rw [dist_eq_norm, add_sub_cancel_left, hz z hz']
    exact hrδ.2.trans_le (min_le_left _ _)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 →
      g a + (t * (g (a + r * z) - g a) + (1 - t) * (r * z)) ∈ ball (g a) R := fun t ht z hz' => by
    have h1 : ‖g (a + r * z) - g a‖ < R := by
      rw [← dist_eq_norm]
      exact (hδg (hd z hz')).2
    have h2 : ‖(r : ℂ) * z‖ < R := (hz z hz').trans_lt (hrδ.2.trans_le (min_le_right _ _))
    have h3 := convex_ball (0 : ℂ) R (mem_ball_zero_iff.2 h1) (mem_ball_zero_iff.2 h2) ht.1
      (sub_nonneg.2 ht.2) (by ring)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, ← mem_ball_zero_iff]
    simpa using h3
  have key := MultiplicityUnique.hasWinding_of_homotopy (n := n)
    (F := fun t z => φ (G (g a + (t * (g (a + r * z) - g a) + (1 - t) * (r * z)))) - φ (G (g a)))
    ?_ ?_ ?_
  · simpa using key
  · refine ContinuousOn.sub ?_ continuousOn_const
    refine (φ.continuousOn.comp (hc.mono fun z hz => (hsub hz).1) fun z hz => (hsub hz).2).comp
      (t := ball (g a) R) (f := fun p : ℝ × ℂ =>
        g a + (p.1 * (g (a + r * p.2) - g a) + (1 - p.1) * (r * p.2))) ?_ fun p hp =>
        hmem p.1 hp.1 p.2 (mem_sphere_zero_iff_norm.1 hp.2)
    have h1 : ContinuousOn (fun p : ℝ × ℂ => g (a + r * p.2)) (Icc (0 : ℝ) 1 ×ˢ sphere 0 1) :=
      fun p hp => ((hδg (hd p.2 (mem_sphere_zero_iff_norm.1 hp.2))).1.1.comp
        (f := fun p : ℝ × ℂ => a + r * p.2) (by fun_prop)).continuousWithinAt
    exact continuousOn_const.add (((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
      (h1.sub continuousOn_const)).add (by fun_prop))
  · intro t ht z hz' h0
    have h1 := hi (hsub (hmem t ht z hz')).1 ha
      (φ.injOn (hsub (hmem t ht z hz')).2 (mem_chart_source ℂ _) (sub_eq_zero.1 h0))
    have h2 := (hδg (hd z hz')).1.2 (fun h => by
      rw [add_eq_left] at h
      have := hz z hz'
      rw [h, norm_zero] at this
      exact hrδ.1.ne this) t ht
    rw [add_sub_cancel_left] at h2
    exact h2 (add_eq_left.1 h1)
  · simpa using hr

/-- The function `σ` is a change of the first coordinate of a strip: it is continuous, it increases,
and it keeps the middle. -/
structure IsStripChange (σ : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn σ (Icc 0 1)
  strictMonoOn : StrictMonoOn σ (Icc 0 1)
  mapsTo : MapsTo σ (Icc 0 1) (Icc 0 1)
  apply_half : σ (1 / 2) = 1 / 2

/-- The change of both coordinates of a strip by a change of the first one. -/
def changeStrip (σ : ℝ → ℝ) (w : ℂ) : ℂ := ⟨σ w.re, 2 * σ ((1 + w.im) / 2) - 1⟩

section Change

variable {σ : ℝ → ℝ} (h : IsStripChange σ)

/-- The second coordinate read in the interval of the first. -/
theorem half_mem {w : ℂ} (hw : w ∈ closedStrip) : (1 + w.im) / 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩

include h

/-- The new coordinates are in the strip. -/
theorem IsStripChange.mapsTo_changeStrip : MapsTo (changeStrip σ) closedStrip closedStrip := by
  intro w hw
  obtain ⟨h1, h2⟩ := h.mapsTo (half_mem hw)
  exact ⟨h.mapsTo hw.1, by simp only [changeStrip]; linarith, by simp only [changeStrip]; linarith⟩

/-- The change of the coordinates is continuous. -/
theorem IsStripChange.continuousOn_changeStrip : ContinuousOn (changeStrip σ) closedStrip := by
  have h1 : ContinuousOn (fun w : ℂ => σ w.re) closedStrip :=
    h.continuousOn.comp Complex.continuous_re.continuousOn fun w hw => hw.1
  have h2 : ContinuousOn (fun w : ℂ => 2 * σ ((1 + w.im) / 2) - 1) closedStrip :=
    (continuousOn_const.mul (h.continuousOn.comp (by fun_prop) fun w hw => half_mem hw)).sub
      continuousOn_const
  exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (h1.prodMk h2)

/-- The change of the coordinates is injective. -/
theorem IsStripChange.injOn_changeStrip : InjOn (changeStrip σ) closedStrip := by
  intro w hw w' hw' e
  obtain ⟨h1, h2⟩ := Complex.ext_iff.1 e
  simp only [changeStrip] at h1 h2
  have h3 := h.strictMonoOn.injOn (half_mem hw) (half_mem hw') (by linarith)
  exact Complex.ext (h.strictMonoOn.injOn hw.1 hw'.1 h1) (by linarith)

/-- The middle stays where it is. -/
theorem IsStripChange.changeStrip_half : changeStrip σ (1 / 2) = 1 / 2 := by
  have h1 : ((1 : ℂ) / 2).re = 1 / 2 := by norm_num
  have h2 : ((1 : ℂ) / 2).im = 0 := by norm_num
  refine Complex.ext ?_ ?_
  · rw [changeStrip, h1, h.apply_half]
  · rw [changeStrip, h2, add_zero, h.apply_half]
    norm_num

/-- The change of the coordinates keeps the local degree at the middle. -/
theorem IsStripChange.hasLocalDegree {G : ℂ → S} (hc : ContinuousOn G closedStrip)
    (hi : InjOn G closedStrip) {n : ℤ} (hn : HasLocalDegree G (1 / 2) n) :
    HasLocalDegree (fun w => G (changeStrip σ w)) (1 / 2) n := by
  have hhalf : (1 / 2 : ℂ) ∈ openStrip := by norm_num [openStrip]
  have hev := isOpen_openStrip.eventually_mem hhalf
  have e := h.changeStrip_half
  refine hasLocalDegree_comp_of_ne isOpen_openStrip (hc.mono openStrip_subset_closedStrip)
    (hi.mono openStrip_subset_closedStrip) (g := changeStrip σ) (e.symm ▸ hhalf) ?_ ?_ (e.symm ▸ hn)
  · filter_upwards [hev] with z hz
    exact (h.continuousOn_changeStrip.mono openStrip_subset_closedStrip).continuousAt
      (isOpen_openStrip.mem_nhds hz)
  · have key : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ 1 / 2 → ∀ t ∈ Icc (0 : ℝ) 1,
        t * (σ s - 1 / 2) + (1 - t) * (s - 1 / 2) ≠ 0 := by
      intro s hs hne t ht h0
      have hm := h.strictMonoOn
      have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
      rcases lt_or_gt_of_ne hne with hl | hl
      · have h1 := hm hs h2 hl
        rw [h.apply_half] at h1
        rcases ht.1.eq_or_lt with rfl | ht0
        · linarith
        · nlinarith [mul_pos ht0 (sub_pos.2 h1), mul_nonneg (sub_nonneg.2 ht.2) (sub_pos.2 hl).le]
      · have h1 := hm h2 hs hl
        rw [h.apply_half] at h1
        rcases ht.1.eq_or_lt with rfl | ht0
        · linarith
        · nlinarith [mul_pos ht0 (sub_pos.2 h1), mul_nonneg (sub_nonneg.2 ht.2) (sub_pos.2 hl).le]
    filter_upwards [hev] with z hz hne t ht h0
    have hz' := openStrip_subset_closedStrip hz
    rw [e] at h0
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp [changeStrip] at h1 h2
    refine hne (Complex.ext ?_ ?_)
    · by_contra hre
      exact key z.re hz'.1 (by simpa using hre) t ht (by norm_num; linarith)
    · by_contra him
      refine key _ (half_mem hz') (fun h3 => him ?_) t ht ?_
      · simp
        linarith
      · linarith

end Change

variable {d : ℕ} {a b : Fin d → Set S} {z : S} {J J' : Set (Fin d)} {Q Q' : Set S}
  {G : Fin d → ℂ → S}

/-- **Smaller pages.**  An open part of a page that contains the basepoint, that some of the strips
cross in shorter strips and the other curves miss, and that the middle lines do not disconnect is a
page. -/
theorem IsPage.changeStrip (h : IsPage a b z J Q G) (hJ : J' ⊆ J) (hQ : Q' ⊆ Q) (ho : IsOpen Q')
    (hz : z ∈ Q') {σ : Fin d → ℝ → ℝ} (hσ : ∀ i ∈ J', IsStripChange (σ i))
    (hmem : ∀ i ∈ J', ∀ w ∈ closedStrip, G i (changeStrip (σ i) w) ∈ Q' ↔ w.re ∈ Ioo (0 : ℝ) 1)
    (hconn : IsPreconnected (Q' \ ⋃ i ∈ J', (fun w => G i (changeStrip (σ i) w)) '' midLine))
    (hline : ∀ i ∈ J', ∀ w ∈ closedStrip, w.im = 0 ∨ w.im = 2 * w.re - 1 → G i w ∈ Q' →
      w.re ∈ Ioo (σ i 0) (σ i 1))
    (hother : ∀ i ∈ J \ J', Disjoint (a i ∪ b i) Q') :
    IsPage a b z J' Q' fun i w => G i (changeStrip (σ i) w) where
  isOpen := ho
  continuousOn i hi := (h.continuousOn i (hJ hi)).comp (hσ i hi).continuousOn_changeStrip
    (hσ i hi).mapsTo_changeStrip
  injOn i hi := (h.injOn i (hJ hi)).comp (hσ i hi).injOn_changeStrip (hσ i hi).mapsTo_changeStrip
  disjoint i hi j hj hij := (h.disjoint (hJ hi) (hJ hj) hij).mono
    (by rintro _ ⟨w, hw, rfl⟩; exact mem_image_of_mem _ ((hσ i hi).mapsTo_changeStrip hw))
    (by rintro _ ⟨w, hw, rfl⟩; exact mem_image_of_mem _ ((hσ j hj).mapsTo_changeStrip hw))
  mem_iff := hmem
  hasLocalDegree i hi := (hσ i hi).hasLocalDegree (h.continuousOn i (hJ hi)) (h.injOn i (hJ hi))
    (h.hasLocalDegree i (hJ hi))
  isPreconnected := hconn
  lower i hi := by
    ext x
    refine and_congr_left fun hx => ⟨fun hxa => ?_, ?_⟩
    · obtain ⟨⟨w, ⟨hw, him⟩, rfl⟩, -⟩ := (h.lower i (hJ hi)).subset ⟨hxa, hQ hx⟩
      obtain ⟨s, hs, hsw⟩ := intermediate_value_Icc zero_le_one (hσ i hi).continuousOn
        (Ioo_subset_Icc_self (hline i hi w hw (Or.inr him) hx))
      refine ⟨⟨s, 2 * s - 1⟩, ⟨⟨hs, ?_, ?_⟩, rfl⟩, ?_⟩
      · simp only
        linarith [hs.1]
      · simp only
        linarith [hs.2]
      · refine congrArg (G i) (Complex.ext hsw ?_)
        simp only [ContactClass.changeStrip, show (1 + (2 * s - 1)) / 2 = s by ring, hsw, him]
    · rintro ⟨w, ⟨hw, him⟩, rfl⟩
      refine ((h.lower i (hJ hi)).symm.subset
        ⟨⟨_, ⟨(hσ i hi).mapsTo_changeStrip hw, ?_⟩, rfl⟩, hQ hx⟩).1
      simp only [ContactClass.changeStrip, him, show (1 + (2 * w.re - 1)) / 2 = w.re by ring]
  upper i hi := by
    have e := (hσ i hi).apply_half
    ext x
    refine and_congr_left fun hx => ⟨fun hxb => ?_, ?_⟩
    · obtain ⟨⟨w, ⟨hw, him⟩, rfl⟩, -⟩ := (h.upper i (hJ hi)).subset ⟨hxb, hQ hx⟩
      obtain ⟨s, hs, hsw⟩ := intermediate_value_Icc zero_le_one (hσ i hi).continuousOn
        (Ioo_subset_Icc_self (hline i hi w hw (Or.inl him) hx))
      refine ⟨(s : ℂ), ⟨⟨by simpa using hs, by simp⟩, by simp⟩,
        congrArg (G i) (Complex.ext (by simpa [ContactClass.changeStrip] using hsw) ?_)⟩
      simp only [ContactClass.changeStrip, Complex.ofReal_im, add_zero, e, him]
      norm_num
    · rintro ⟨w, ⟨hw, him⟩, rfl⟩
      refine ((h.upper i (hJ hi)).symm.subset
        ⟨⟨_, ⟨(hσ i hi).mapsTo_changeStrip hw, ?_⟩, rfl⟩, hQ hx⟩).1
      simp only [ContactClass.changeStrip, him, add_zero, e]
      norm_num
  other i hi := by
    by_cases hiJ : i ∈ J
    · exact hother i ⟨hiJ, hi⟩
    · exact (h.other i hiJ).mono_right hQ
  basepoint_mem := hz
  basepoint_notMem i hi hmem' := by
    obtain ⟨w, hw, hwz⟩ := hmem'
    exact h.basepoint_notMem i (hJ hi) ⟨_, (hσ i hi).mapsTo_changeStrip hw, hwz⟩

end FurtherProofs.ContactClass
