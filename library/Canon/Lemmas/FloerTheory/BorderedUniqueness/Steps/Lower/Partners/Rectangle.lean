/-
The rectangle of a band path and the potential of its middle arc.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.BandPotential
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.BandSum
import Canon.Lemmas.Manifold.ImplantOn

/-!
# The rectangle of a band path

The rectangle of a band path meets the middle parts of the bands only at its two ends, in the
bands of the two circles that it joins.  So its middle arc cuts a region of the fixed curves and
the cores into at most two, one on each side, and one indicator of the sides gives for every
function that is constant off further curves its change within such a region from that between two
points beside the arc.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.IsBandPath.band_of_apply_eq`: where it meets the bands.
* `FloerTheory.BorderedUniqueness.Lower.IsBandPath.eventually_disjoint_pathRect`: thin rectangles.
* `FloerTheory.BorderedUniqueness.Lower.IsBandPath.exists_side`: the potential of the middle arc.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : Type*} {K B : Set S}
  {G : n → ℝ × ℝ → S} {s j : n} {ψ : ℝ × ℝ → S} {u₀ w₀ δ : ℝ}

namespace IsBandPath

variable (h : IsBandPath G B s j ψ u₀ w₀ δ)
include h

/-- The rectangle is injective. -/
theorem injOn : InjOn ψ (Icc (-δ) δ ×ˢ Icc 0 1) := by
  obtain ⟨U, -, hU, -, hi, -⟩ := h.chart
  exact hi.mono hU

/-- The rectangle is continuous at its points. -/
theorem continuousAt {p : ℝ × ℝ} (hp : p ∈ Icc (-δ) δ ×ˢ Icc 0 1) : ContinuousAt ψ p := by
  obtain ⟨U, hUo, hU, hs, -, -⟩ := h.chart
  exact hs.continuousOn.continuousAt (hUo.mem_nhds (hU hp))

/-- The rectangle is a local diffeomorphism at its points. -/
theorem isLocalDiffeomorphAt {p : ℝ × ℝ} (hp : p ∈ Icc (-δ) δ ×ˢ Icc 0 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ ψ p := by
  obtain ⟨U, -, hU, -, -, hd⟩ := h.chart
  exact hd p (hU hp)

/-- The middle arc of the rectangle misses the set. -/
theorem notMem_of_mem {x y : ℝ} (hx : |x| ≤ δ) (hy : y ∈ Icc (0 : ℝ) 1) : ψ (x, y) ∉ B :=
  fun hB => disjoint_left.1 h.disjoint ⟨(x, y), ⟨abs_le.1 hx, hy⟩, rfl⟩ hB

/-- **The rectangle meets the middle parts of the bands only at its ends**, in band coordinates
of the two circles that it joins. -/
theorem band_of_apply_eq (hG : Isotopy.IsBandFamily K G) {x y : ℝ} (hx : |x| ≤ δ)
    (hy : y ∈ Icc (0 : ℝ) 1) {k : n} {p : ℝ × ℝ} (hp : |p.2| ≤ δ) (he : ψ (x, y) = G k p) :
    (y ≤ δ ∧ k = s ∧ p.2 = y ∧ ∃ m : ℤ, p.1 - (u₀ + x) = m * (2 * π)) ∨
      (1 - δ ≤ y ∧ k = j ∧ p.2 = 1 - y ∧ ∃ m : ℤ, p.1 - (w₀ - x) = m * (2 * π)) := by
  have hp1 : |p.2| < 1 := hp.trans_lt (h.lt.trans (by norm_num))
  have hδ := h.lt
  rcases le_or_gt y δ with hyδ | hyδ
  · have hy' : |y| ≤ δ := by rwa [abs_of_nonneg hy.1]
    rw [h.apply_start x y hx hy'] at he
    have hq : |((u₀ + x, y) : ℝ × ℝ).2| < 1 := show |y| < 1 by linarith
    obtain rfl := hG.eq_of_apply_eq k s p (u₀ + x, y) hp1 hq he.symm
    exact Or.inl ⟨hyδ, rfl, (hG.isBand k).injective p (u₀ + x, y) hp1 hq he.symm⟩
  · rcases lt_or_ge y (1 - δ) with hy2 | hy2
    · exact absurd he (h.apply_between x y hx hyδ hy2 k p hp)
    · have hy' : |1 - y| ≤ δ := by rw [abs_of_nonneg (sub_nonneg.2 hy.2)]; linarith
      have e := h.apply_end x (1 - y) hx hy'
      rw [sub_sub_cancel] at e
      rw [e] at he
      have hq : |((w₀ - x, 1 - y) : ℝ × ℝ).2| < 1 := show |1 - y| < 1 by linarith
      obtain rfl := hG.eq_of_apply_eq k j p (w₀ - x, 1 - y) hp1 hq he.symm
      exact Or.inr ⟨hy2, rfl, (hG.isBand k).injective p (w₀ - x, 1 - y) hp1 hq he.symm⟩

/-- Inside, the rectangle misses the cores. -/
theorem apply_ne_core (hG : Isotopy.IsBandFamily K G) {x y : ℝ} (hx : |x| ≤ δ)
    (hy : y ∈ Ioo (0 : ℝ) 1) (k : n) (u : ℝ) : ψ (x, y) ≠ G k (u, 0) := fun he => by
  rcases h.band_of_apply_eq hG hx (Ioo_subset_Icc_self hy)
      (show |((u, 0) : ℝ × ℝ).2| ≤ δ by simp [h.pos.le]) he with
    ⟨-, -, h0, -⟩ | ⟨-, -, h0, -⟩ <;> simp at h0 <;> linarith [hy.1, hy.2]

/-- The middle arc is in the rectangle. -/
theorem arc_subset : ({0} ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) ⊆ Icc (-δ) δ ×ˢ Icc 0 1 :=
  prod_mono (singleton_subset_iff.2 ⟨by linarith [h.pos], h.pos.le⟩) Subset.rfl

/-- The middle arc is compact. -/
theorem isCompact_arc : IsCompact (ψ '' ({0} ×ˢ Icc 0 1)) :=
  (isCompact_singleton.prod isCompact_Icc).image_of_continuousOn fun _ hp =>
    (h.continuousAt (h.arc_subset hp)).continuousWithinAt

/-- A closed set off the middle arc misses the thin rectangles. -/
theorem eventually_disjoint_pathRect {C : Set S} (hC : IsClosed C)
    (hC' : Disjoint C (ψ '' ({0} ×ˢ Icc 0 1))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Disjoint (pathRect ψ ε 1) C := by
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ y ∈ Icc (0 : ℝ) 1, ψ (x, y) ∉ C :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun y hy =>
      ((h.continuousAt (h.arc_subset (mk_mem_prod (mem_singleton (0 : ℝ)) hy))).preimage_mem_nhds
        (hC.isOpen_compl.mem_nhds fun hc =>
          disjoint_left.1 hC' hc ⟨_, ⟨mem_singleton _, hy⟩, rfl⟩))
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr)] with ε (hε : ε < r)
  refine disjoint_left.2 ?_
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  refine hr' ?_ y hy
  rw [Real.dist_eq, sub_zero]
  exact (abs_le.2 hx).trans_lt hε

end IsBandPath

variable [RiemannSurface S] {d : ℕ} {a b : Fin d → Circle → S} {G : Fin d → ℝ × ℝ → S}
  {s j : Fin d}

/-- **The potential of a band path.**  Far points off the middle arc are joined in the regions cut
along it past whatever misses `Kw`.  Then one function `σ` gives for every function constant off
the curves and such a set the change within a region by that between two points beside the arc. -/
theorem IsBandPath.exists_side (h : IsBandPath G (circleSet a) s j ψ u₀ w₀ δ)
    (hG : Isotopy.IsBandFamily K G) (hb : ∀ k, range (b k) = range fun u => G k (u, 0))
    (hclosed : IsClosed (circleSet a) ∧ IsClosed (circleSet b)) {Q Kw : Set S}
    (hQ : Q ⊆ (univ \ (circleSet a ∪ circleSet b)) \ ψ '' ({0} ×ˢ Icc 0 1))
    (hp : ψ (δ / 2, δ / 2) ∈ Q) (hm : ψ (-(δ / 2), δ / 2) ∈ Q)
    (hjoin : ∀ D, Disjoint D Kw → ∀ u ∈ Q, ∀ v ∈ Q,
      v ∈ connectedComponentIn
          ((univ \ (circleSet a ∪ circleSet b)) \ ψ '' ({0} ×ˢ Icc 0 1)) u →
        v ∈ connectedComponentIn
          (((univ \ (circleSet a ∪ circleSet b)) \ ψ '' ({0} ×ˢ Icc 0 1)) \ D) u) :
    ∃ σ : S → ℤ, ∀ D, Disjoint D Kw → ∀ f : S → ℤ,
      (∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ D,
        ∀ v ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ D) u, f v = f u) →
      ∀ u ∈ Q, ∀ v ∈ Q, v ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) u →
        f v - f u = (σ v - σ u) * (f (ψ (δ / 2, δ / 2)) - f (ψ (-(δ / 2), δ / 2))) := by
  have : T2Space S := RiemannSurface.toT2Space
  have hδ := h.pos
  have hδ' := h.lt
  set R : Set (ℝ × ℝ) := Icc (-δ) δ ×ˢ Icc 0 1
  have hsub : ∀ {I : Set ℝ}, I ⊆ Icc (-δ) δ → ∀ p ∈ I ×ˢ Ioo (0 : ℝ) 1, p ∈ R :=
    fun hI p hp => ⟨hI hp.1, Ioo_subset_Icc_self hp.2⟩
  have hoff : ∀ p ∈ R, p.2 ∈ Ioo (0 : ℝ) 1 → ψ p ∈ univ \ (circleSet a ∪ circleSet b) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩ hy'
    refine ⟨trivial, fun hm => hm.elim (h.notMem_of_mem (abs_le.2 hx) hy) fun hmb => ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hmb
    rw [hb k] at hk
    obtain ⟨u, hu⟩ := hk
    exact h.apply_ne_core hG (abs_le.2 hx) hy' k u hu.symm
  have hcut : ∀ p ∈ R, p.1 ≠ 0 → ψ p ∉ ψ '' ({0} ×ˢ Icc 0 1) := by
    rintro p hp h0 ⟨q, hq, he⟩
    obtain rfl := h.injOn (h.arc_subset hq) hp he
    exact h0 hq.1
  refine FarFloer.Signs.exists_bandPotential hclosed
    (O := ψ '' (Ioo (-δ) δ ×ˢ Ioo 0 1)) (Op := ψ '' (Ioo 0 δ ×ˢ Ioo 0 1))
    (Om := ψ '' (Ioo (-δ) 0 ×ˢ Ioo 0 1)) h.isCompact_arc.isClosed ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (p := ψ (δ / 2, δ / 2)) (m := ψ (-(δ / 2), δ / 2)) ?_ ?_ hQ hp hm hjoin
  · exact Manifold.isOpen_image_of_isLocalDiffeomorphAt (isOpen_Ioo.prod isOpen_Ioo)
      fun z hz => h.isLocalDiffeomorphAt (hsub Ioo_subset_Icc_self z hz)
  · rintro _ ⟨⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, -, hT⟩
    obtain rfl : x = 0 := hx
    refine ⟨(0, y), ⟨⟨by linarith, hδ⟩, ?_, ?_⟩, rfl⟩ <;> by_contra hc
    · obtain rfl : y = 0 := le_antisymm (not_lt.1 hc) hy.1
      refine hT (Or.inr (mem_iUnion.2 ⟨s, ?_⟩))
      rw [hb s, h.apply_start 0 0 (by simp [hδ.le]) (by simp [hδ.le])]
      exact ⟨_, rfl⟩
    · obtain rfl : y = 1 := le_antisymm hy.2 (not_lt.1 hc)
      refine hT (Or.inr (mem_iUnion.2 ⟨j, ?_⟩))
      have e := h.apply_end 0 0 (by simp [hδ.le]) (by simp [hδ.le])
      rw [sub_zero] at e
      rw [hb j, e]
      exact ⟨_, rfl⟩
  · rintro _ ⟨⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, hA⟩
    rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · exact Or.inr ⟨_, ⟨⟨hx.1, hx0⟩, hy⟩, rfl⟩
    · exact absurd ⟨_, ⟨mem_singleton _, Ioo_subset_Icc_self hy⟩, rfl⟩ hA
    · exact Or.inl ⟨_, ⟨⟨hx0, hx.2⟩, hy⟩, rfl⟩
  · exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ fun z hz =>
      (h.continuousAt (hsub (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by linarith) le_rfl)) z
        hz)).continuousWithinAt
  · exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ fun z hz =>
      (h.continuousAt (hsub (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hδ.le)) z
        hz)).continuousWithinAt
  · rintro _ ⟨z, hz, rfl⟩
    have hzR := hsub (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by linarith) le_rfl)) z hz
    exact ⟨hoff z hzR hz.2, hcut z hzR hz.1.1.ne'⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hzR := hsub (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hδ.le)) z hz
    exact ⟨hoff z hzR hz.2, hcut z hzR hz.1.2.ne⟩
  · exact ⟨_, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩
  · exact ⟨_, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩

end FloerTheory.BorderedUniqueness.Lower

end
