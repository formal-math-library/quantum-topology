/-
Loops beside the circle of the points of angle one of a frame.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.AngleBand
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.BandBridges
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.FrameAngle

/-!
# Loops below a level circle

Let a frame have an angle, and let lines of disjoint bands lead from the circle of the points of
angle `1` through smaller angles back to it.  Then there are loops, which begin and end at a point
of the meridian's band just below this circle, run beside the circle and follow one of the lines
each.  They pass the meridian on neither side.

## Main results

* `FurtherProofs.ContactClass.IsFrameAngle.exists_isLoopSystem`: the loops.
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand)
open scoped ContDiff Manifold Real

noncomputable section

namespace FurtherProofs.ContactClass.IsFrameAngle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {F : WindingFrame S d}
  {i₀ : Fin d} {A : C(S, Circle)} (hA : IsFrameAngle F i₀ A)
include hA

/-- The points of angle `1` in the band of the meridian. -/
theorem band_eq_one_iff {s t : ℝ} (ht : |t| < 1) :
    A (F.band F.μ (s, t)) = 1 ↔ Circle.exp s = 1 := by
  have h := (F.isRadial F.μ).mem_iff i₀
  rw [hA.eq_one_iff, h _ ht, ← hA.core_self (Circle.exp s), F.core_exp, hA.eq_one_iff,
    h _ (by simp)]

/-- Before the angle `0` the angle is below `1` in the band of the meridian. -/
theorem eventually_im_neg {t : ℝ} (ht : |t| < 1) :
    ∀ᶠ s in 𝓝[<] (0 : ℝ), (A (F.band F.μ (s, t)) : ℂ).im < 0 := by
  have hcont : Continuous fun p => (A (F.band F.μ p) : ℂ) :=
    continuous_subtype_val.comp (A.continuous.comp (F.isBand F.μ).contMDiff.continuous)
  have hrt : ∀ r ∈ Icc (0 : ℝ) 1, |r * t| < 1 := fun r hr => by
    rw [abs_mul, abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (abs_nonneg t) hr.2).trans_lt ht
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ r ∈ Icc (0 : ℝ) 1, 0 < (A (F.band F.μ (s, r * t)) : ℂ).re := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_
    have h2 : Continuous fun z : ℝ × ℝ => (A (F.band F.μ (z.1, z.2 * t)) : ℂ).re :=
      Complex.continuous_re.comp (hcont.comp (by fun_prop))
    refine h2.continuousAt.eventually (lt_mem_nhds ?_)
    simp [(hA.band_eq_one_iff (hrt r hr)).2 Circle.exp_zero]
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    (lt_mem_nhds (neg_lt_zero.2 Real.pi_pos)).filter_mono nhdsWithin_le_nhds] with s h2 h3 h4
  rw [mem_Iio] at h3
  have h5 := Real.sin_neg_of_neg_of_neg_pi_lt h3 h4
  have h6 := neg_of_ne_zero (f := fun r => (A (F.band F.μ (s, r * t)) : ℂ).im)
    (Complex.continuous_im.comp (hcont.comp (by fun_prop))).continuousOn (fun r hr h => ?_) ?_
  · simpa using h6
  · have h7 := (hA.band_eq_one_iff (hrt r hr)).1 (eq_one_of_im_eq_zero (h2 r hr) h)
    rw [← Circle.coe_inj, Circle.coe_exp, Circle.coe_one] at h7
    have h8 := congrArg Complex.im h7
    rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at h8
    exact h5.ne h8
  · simp only [zero_mul]
    rwa [← F.core_exp, hA.core_self, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- **Loops below the circle of angle `1`.**  They are below this circle and off a given closed set,
which may cross the circle in an arc of the meridian's band, or on a line of a band. -/
theorem exists_isLoopSystem [RiemannSurface S] [CompactSpace S] {κ : Type*} [Finite κ]
    {N : κ → ℝ × ℝ → S} (hN : ∀ k, IsBand (N k))
    (hdis : ∀ i k (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → N i p = N k q → i = k) {c y : κ → ℝ}
    (hc : ∀ k, |c k| < 1) (hy : ∀ k, y k ∈ Ioo (-(π / 2)) (π / 2))
    (hedge : ∀ k, ∀ᶠ z in 𝓝 (c k), A (N k (-(π / 2), z)) = 1 ∧ A (N k (π / 2, z)) = 1)
    (hneg : ∀ k, ∀ s ∈ Ioo (-(π / 2)) (π / 2), (A (N k (s, c k)) : ℂ).im < 0)
    (hoff : ∀ k t, |t| < 1 → N k (-(π / 2), c k) ≠ F.band F.μ (0, t) ∧
      N k (π / 2, c k) ≠ F.band F.μ (0, t))
    {T : κ → ℝ × ℝ → S} (hT : ∀ k, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (T k) (1 / 2, 0))
    (hNT : ∀ k, ∃ b : ℝ, 0 < b ∧ ∀ᶠ s in 𝓝 0, N k (y k + s, c k) = T k (1 / 2, b * s))
    {Z : Set S} (hZ : IsClosed Z) {t₀ t₁ t : ℝ} (h₀ : -1 < t₀) (h₀₁ : t₀ ≤ t₁) (h₁ : t₁ < t)
    (ht : t < 1) (hZA : ∀ p ∈ Z, A p = 1 → ∃ u ∈ Icc t₀ t₁, p = F.band F.μ (0, u)) :
    ∀ᶠ s in 𝓝[<] (0 : ℝ), ∃ g χ a, IsLoopSystem (E := ℂ) g (F.band F.μ (s, t)) χ a T ∧
      ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, (g k u ∉ Z ∧ (A (g k u) : ℂ).im < 0) ∨
        ∃ s ∈ Ioo (-(π / 2)) (π / 2), g k u = N k (s, c k) ∧ (s = y k → u = 1 / 2) := by
  have he := F.lower_isSmoothEmbedding i₀
  obtain ⟨L, hL, hL0, δ, hδ, hside⟩ := exists_angleBand he hA.eq_one_iff
    (γ := fun s => F.core F.μ (Circle.exp s))
    (by
      simp only [F.core_exp]
      exact (F.isBand F.μ).contMDiff.continuous.comp (by fun_prop))
    fun s => hA.core_self _
  have hrange : ∀ p, A p = 1 ↔ p ∈ range fun x => L (x, 0) := fun p => by
    rw [hA.eq_one_iff]
    simp only [hL0]
    rw [← Circle.exp_surjective.range_comp (F.lower i₀)]
    rfl
  -- the gap
  have hband : ∀ u : ℝ, |u| < 1 → ∃ v, F.lower i₀ v = F.band F.μ (0, u) := fun u hu =>
    (hA.eq_one_iff _).1 ((hA.band_eq_one_iff hu).2 Circle.exp_zero)
  choose! v hv using hband
  have hI : ∀ u ∈ Icc t₀ t₁, |u| < 1 := fun u hu =>
    abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hinj : ∀ u u', |u| < 1 → |u'| < 1 → v u = v u' → u = u' := fun u u' hu hu' h =>
    ((F.isBand F.μ).injective (0, u) (0, u') hu hu' (by rw [← hv u hu, ← hv u' hu', h])).1
  have hvc : ContinuousOn v (Icc t₀ t₁) := by
    rw [he.isEmbedding.isInducing.continuousOn_iff]
    refine ContinuousOn.congr (f := fun u => F.band F.μ (0, u)) ?_ fun u hu => hv u (hI u hu)
    exact ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn
  -- the ends of the lines
  have hend : ∀ p : κ × Bool, ∃ u,
      F.lower i₀ u = N p.1 (bif p.2 then π / 2 else -(π / 2), c p.1) := by
    rintro ⟨k, b⟩
    have h1 := (hedge k).self_of_nhds
    cases b
    · exact (hA.eq_one_iff _).1 h1.1
    · exact (hA.eq_one_iff _).1 h1.2
  choose P hP using hend
  have htt : |t| < 1 := abs_lt.2 ⟨by linarith, ht⟩
  obtain ⟨x₀, x₁, hx₁, hx, hgap⟩ := exists_interval_off_arc h₀₁ hvc
    (fun u hu u' hu' h => hinj u u' (hI u hu) (hI u' hu') h)
    (P := fun o : Option (κ × Bool) => o.elim (v t) P) (by
      rintro (_ | ⟨k, b⟩)
      · rintro ⟨u, hu, h⟩
        have := hinj u t (hI u hu) htt h
        linarith [hu.2]
      · rintro ⟨u, hu, h⟩
        have h1 := (hP (k, b)).symm.trans ((congrArg _ h.symm).trans (hv u (hI u hu)))
        cases b
        · exact (hoff k u (hI u hu)).1 h1
        · exact (hoff k u (hI u hu)).2 h1)
  obtain ⟨xt, hxt, hxt'⟩ := hx none
  choose x hx hxP using fun p => hx (some p)
  have hLx : ∀ p : κ × Bool, L (x p, 0) = N p.1 (bif p.2 then π / 2 else -(π / 2), c p.1) :=
    fun p => by rw [hL0, hxP, ← hP]; rfl
  -- the strip
  obtain ⟨η, ⟨hη, hηδ⟩, hstrip⟩ : ∃ η ∈ Ioo 0 δ, ∀ r ∈ Ioo 0 η, ∀ x ∈ Icc x₀ x₁, L (x, r) ∉ Z := by
    have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ Icc x₀ x₁, L (x, r) ∉ Z := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => ?_
      have h2 : Continuous fun z : ℝ × ℝ => L (z.2, z.1) :=
        hL.contMDiff.continuous.comp (continuous_snd.prodMk continuous_fst)
      refine h2.continuousAt.eventually (hZ.isOpen_compl.mem_nhds fun h3 => ?_)
      obtain ⟨u, hu, h4⟩ := hZA _ h3 ((hrange _).2 ⟨x, rfl⟩)
      refine hgap x hx ⟨u, hu, he.isEmbedding.injective ?_⟩
      rw [hv u (hI u hu), ← h4]
      exact hL0 x
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min r δ / 2, ⟨half_pos (lt_min hr hδ.1), ?_⟩, fun r' hr' => hball ?_⟩
    · linarith [min_le_right r δ, lt_min hr hδ.1]
    · rw [dist_zero_right, Real.norm_of_nonneg hr'.1.le]
      linarith [hr'.2, min_le_left r δ, lt_min hr hδ.1]
  have hneigh : ∀ q, A q = 1 → ∀ᶠ q' in 𝓝 q, (A q' : ℂ).im < 0 →
      ∃ p : ℝ × ℝ, 0 < p.2 ∧ p.2 < 1 ∧ q' = L p := fun q hq => by
    obtain ⟨x, rfl⟩ := (hrange q).1 hq
    have h1 : L '' {p | |p.2| < δ} ∈ 𝓝 (L (x, 0)) := by
      rw [← (hL.isLocalDiffeomorphAt (x, 0) (by simp)).map_nhds_eq']
      exact image_mem_map ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
        (by simpa using hδ.1))
    filter_upwards [h1] with q' ⟨p, hp, h2⟩ h3
    rw [← h2] at h3
    exact ⟨p, (hside p hp).2 h3, (abs_lt.1 hp).2.trans hδ.2, h2.symm⟩
  obtain ⟨h, hh, m, ξ, hB, hm, hmy⟩ := exists_isBridges hL hN hdis hc hy hx hx₁
    (fun k => ⟨(hLx (k, false)).symm, (hLx (k, true)).symm⟩)
    (fun k => (hedge k).mono fun z hz => ⟨(hrange _).1 hz.1, (hrange _).1 hz.2⟩)
    (fun k s hs hs' => by
      have h1 := hneg k s hs
      rw [(hrange _).2 hs'] at h1
      simp at h1)
    (fun k => by
      have h1 := (hedge k).self_of_nhds
      have h2 : ContinuousAt (fun s => N k (-(π / 2) + s, c k)) 0 :=
        ((hN k).contMDiff.continuous.comp (by fun_prop)).continuousAt
      have h3 : ContinuousAt (fun s => N k (π / 2 - s, c k)) 0 :=
        ((hN k).contMDiff.continuous.comp (by fun_prop)).continuousAt
      filter_upwards [((h2.eventually (hneigh _ (by simpa using h1.1))).and
        (h3.eventually (hneigh _ (by simpa using h1.2)))).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin, (gt_mem_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds]
        with s h4 h5 h6
      rw [mem_Ioi] at h5
      exact ⟨h4.1 (hneg k _ ⟨by linarith, by linarith⟩),
        h4.2 (hneg k _ ⟨by linarith, by linarith⟩)⟩) hη
  obtain ⟨h₂, hh₂, hloops⟩ := hB.exists_isLoopSystem hT fun k => by
    obtain ⟨b, hb, hbT⟩ := hNT k
    exact ⟨b, hb, ((hmy k).and hbT).mono fun s hs => hs.1.trans hs.2⟩
  -- the point
  have hLt : L (xt, 0) = F.band F.μ (0, t) := by
    rw [hL0, hxt']
    exact hv t htt
  have hw : ∀ᶠ s in 𝓝 (0 : ℝ), F.band F.μ (s, t) ∈ L '' (Ioo x₀ x₁ ×ˢ Ioo (-h₂) h₂) := by
    have h1 : ContinuousAt (fun s => F.band F.μ (s, t)) 0 :=
      ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousAt
    refine h1.eventually ?_
    simp only
    rw [← hLt, ← (hL.isLocalDiffeomorphAt (xt, 0) (by simp)).map_nhds_eq']
    exact image_mem_map ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨hxt, neg_lt_zero.2 hh₂.1, hh₂.1⟩)
  filter_upwards [hw.filter_mono nhdsWithin_le_nhds, hA.eventually_im_neg htt] with s ⟨p, hp, h1⟩ h2
  have hpδ : |p.2| < δ := (abs_lt.2 hp.2).trans (hh₂.2.trans_le (hh.trans hηδ.le))
  rw [← h1] at h2 ⊢
  obtain ⟨g, χ, a, hg, hgu⟩ := hloops p.1 hp.1 p.2 ⟨(hside p hpδ).2 h2, hp.2.2⟩
  refine ⟨g, χ, a, hg, fun k u hu => ?_⟩
  rcases hgu k u hu with ⟨q, hq, h3⟩ | ⟨r, hr, h3, h4⟩
  · have h5 : 0 < q.2 := ((hside p hpδ).2 h2).trans_le hq.2.1
    have h6 : q.2 < η := hq.2.2.trans (hh₂.2.trans_le hh)
    rw [h3]
    exact Or.inl ⟨hstrip q.2 ⟨h5, h6⟩ q.1 ⟨hq.1.1.le, hq.1.2.le⟩,
      (hside q (abs_lt.2 ⟨by linarith [hδ.1], h6.trans hηδ⟩)).1 h5⟩
  · obtain ⟨s', hs', h5, h6⟩ := hm k r (abs_lt.1 (hr.trans_lt (by linarith [hh₂.1])))
    exact Or.inr ⟨s', hs', h3.trans h5, fun h7 => h4 (h6 h7)⟩

end FurtherProofs.ContactClass.IsFrameAngle
