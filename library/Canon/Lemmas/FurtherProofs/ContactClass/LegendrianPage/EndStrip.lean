/-
Strips of a page that end at the binding.
-/
import Canon.Lemmas.FloerApplications.Contact.StripSign
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.PageEnds
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Feet
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.PastedStrip

/-!
# Strips that end at the binding

Two strips run from the axis of a square chart of a page to the binding, one on either side.  They
are pasted into one strip that crosses the axis.

## Main definitions

* `FurtherProofs.ContactClass.IsPageSquare π L E η`: a square chart of the page.
* `FurtherProofs.ContactClass.IsEndStrip π T δ J`: a strip that ends at the binding.
* `FurtherProofs.ContactClass.IsPageCut π T Z`: the page off `Z` is joined to the binding.

## Main results

* `FurtherProofs.ContactClass.IsEndStrip.exists_paste`: the pasted strip.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FarFloer.Contact

section Halves

variable {M : Type*} {E J J' : ℝ × ℝ → M} {δ ε : ℝ}

/-- Two strips pasted along the axis of a square at which they begin. -/
def pastedHalves (J J' : ℝ × ℝ → M) (p : ℝ × ℝ) : M :=
  if p.1 < 1 / 2 then J' (1 + -2 * p.1, 1 * p.2) else J (-1 + 2 * p.1, 1 * p.2)

/-- Near the axis the pasted strip is the square. -/
theorem pastedHalves_eq (h1 : ∀ s ∈ Icc 0 δ, ∀ u ∈ Icc (-1 : ℝ) 1, J (s, u) = E (s, ε * u))
    (h2 : ∀ s ∈ Icc 0 δ, ∀ u ∈ Icc (-1 : ℝ) 1, J' (s, u) = E (-s, ε * u)) {p : ℝ × ℝ}
    (hp : |p.1 - 1 / 2| ≤ δ / 2) (hp' : p.2 ∈ Icc (-1 : ℝ) 1) :
    pastedHalves J J' p = E (-1 + 2 * p.1, ε * p.2) := by
  have h3 := abs_le.1 hp
  rcases lt_or_ge p.1 (1 / 2) with h | h
  · rw [pastedHalves, if_pos h, one_mul, h2 _ ⟨by linarith, by linarith⟩ _ hp']
    congr 2
    ring
  · rw [pastedHalves, if_neg (not_lt.2 h), one_mul, h1 _ ⟨by linarith, by linarith⟩ _ hp']

/-- Off the axis the pasted strip consists of the two strips. -/
theorem pastedHalves_mem {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (h : p.1 ≠ 1 / 2) :
    pastedHalves J J' p ∈ J '' (Ioc 0 1 ×ˢ Icc (-1) 1) ∪ J' '' (Ioc 0 1 ×ˢ Icc (-1) 1) := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [pastedHalves, if_pos h1]
    exact Or.inr ⟨_, ⟨⟨by linarith, by linarith [hp.1.1]⟩, by rw [one_mul]; exact hp.2⟩, rfl⟩
  · rw [pastedHalves, if_neg (not_lt.2 h1.le)]
    exact Or.inl ⟨_, ⟨⟨by linarith, by linarith [hp.1.2]⟩, by rw [one_mul]; exact hp.2⟩, rfl⟩

/-- The pasted strip covers the two strips. -/
theorem image_pastedHalves (hδ : 0 ≤ δ)
    (h1 : ∀ s ∈ Icc 0 δ, ∀ u ∈ Icc (-1 : ℝ) 1, J (s, u) = E (s, ε * u))
    (h2 : ∀ s ∈ Icc 0 δ, ∀ u ∈ Icc (-1 : ℝ) 1, J' (s, u) = E (-s, ε * u)) :
    pastedHalves J J' '' (Icc 0 1 ×ˢ Icc (-1) 1) =
      J '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ J' '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
  have hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, pastedHalves J J' ((1 + s) / 2, u) = J (s, u) := fun s hs u =>
    by rw [pastedHalves, if_neg (not_lt.2 (show 1 / 2 ≤ (1 + s) / 2 by linarith [hs.1])), one_mul,
      show -1 + 2 * ((1 + s) / 2) = s by ring]
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨p, hp, rfl⟩
    rcases eq_or_ne p.1 (1 / 2) with h | h
    · refine Or.inl ⟨(0, p.2), ⟨⟨le_rfl, zero_le_one⟩, hp.2⟩, ?_⟩
      rw [← hJ 0 ⟨le_rfl, zero_le_one⟩, add_zero, ← h]
    · exact union_subset_union (image_mono (prod_mono Ioc_subset_Icc_self subset_rfl))
        (image_mono (prod_mono Ioc_subset_Icc_self subset_rfl)) (pastedHalves_mem hp h)
  · rintro _ ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
    exact ⟨((1 + s) / 2, u), ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hu⟩, hJ s hs u⟩
  · rintro _ ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
    rcases hs.1.eq_or_lt with rfl | h
    · refine ⟨(1 / 2, u), ⟨by norm_num, hu⟩, ?_⟩
      rw [pastedHalves_eq (p := (1 / 2, u)) h1 h2 (by rw [sub_self, abs_zero]; linarith) hu,
        h2 0 ⟨le_rfl, hδ⟩ u hu]
      norm_num
    · refine ⟨((1 - s) / 2, u), ⟨⟨by linarith [hs.2], by linarith⟩, hu⟩, ?_⟩
      rw [pastedHalves, if_pos (show (1 - s) / 2 < 1 / 2 by linarith), one_mul,
        show 1 + -2 * ((1 - s) / 2) = s by ring]

/-- The points of a thinner strip. -/
theorem image_thin {μ : ℝ} (hμ : 0 < μ) :
    (fun p : ℝ × ℝ => J (0 + 1 * p.1, μ * p.2)) '' (Icc 0 1 ×ˢ Icc (-1) 1) =
      J '' (Icc 0 1 ×ˢ Icc (-μ) μ) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
    exact ⟨(0 + 1 * s, μ * u), ⟨by rwa [zero_add, one_mul], by nlinarith [hu.1],
      by nlinarith [hu.2]⟩, rfl⟩
  · rintro _ ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
    refine ⟨(s, u / μ), ⟨hs, ?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hμ]
      linarith [hu.1]
    · rw [div_le_one hμ]
      exact hu.2
    · show J (0 + 1 * s, μ * (u / μ)) = _
      rw [zero_add, one_mul, mul_div_cancel₀ _ hμ.ne']

end Halves

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {E J J' : ℝ × ℝ → M} {η δ ε μ : ℝ}

/-- The map `E` is a chart of the page on the square of half width `η`. -/
structure IsPageSquare (π : M → ℂ) (L : Knot.Link (𝓡 3) M n) (E : ℝ × ℝ → M) (η : ℝ) : Prop where
  /-- The square is not empty. -/
  pos : 0 < η
  /-- The chart is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ E (Ioo (-η) η ×ˢ Ioo (-η) η)
  /-- It is injective. -/
  injOn : InjOn E (Ioo (-η) η ×ˢ Ioo (-η) η)
  /-- It is immersed. -/
  injective_mfderiv : ∀ p ∈ Ioo (-η) η ×ˢ Ioo (-η) η, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) E p)
  /-- It lies in the page. -/
  mapsTo : MapsTo E (Ioo (-η) η ×ˢ Ioo (-η) η) (openPage L π)

/-- A smaller square. -/
theorem IsPageSquare.mono (h : IsPageSquare π L E η) {η' : ℝ} (h0 : 0 < η') (h1 : η' ≤ η) :
    IsPageSquare π L E η' := by
  have hsub : Ioo (-η') η' ×ˢ Ioo (-η') η' ⊆ Ioo (-η) η ×ˢ Ioo (-η) η :=
    prod_mono (Ioo_subset_Ioo (neg_le_neg h1) h1) (Ioo_subset_Ioo (neg_le_neg h1) h1)
  exact ⟨h0, h.contMDiffOn.mono hsub, h.injOn.mono hsub,
    fun p hp => h.injective_mfderiv p (hsub hp), h.mapsTo.mono_left hsub⟩

/-- The square chart with its first axis turned. -/
theorem IsPageSquare.flip (h : IsPageSquare π L E η) :
    IsPageSquare π L (fun p => E (0 + -1 * p.1, 1 * p.2)) η := by
  have hO : IsOpen (Ioo (-η) η ×ˢ Ioo (-η) η) := isOpen_Ioo.prod isOpen_Ioo
  have hm : ∀ p ∈ Ioo (-η) η ×ˢ Ioo (-η) η,
      ((0 + -1 * p.1, 1 * p.2) : ℝ × ℝ) ∈ Ioo (-η) η ×ˢ Ioo (-η) η := fun p hp =>
    ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, by rw [one_mul]; exact hp.2⟩
  refine ⟨h.pos, fun p hp => (contMDiffAt_rescale
    (h.contMDiffOn.contMDiffAt (hO.mem_nhds (hm p hp)))).contMDiffWithinAt, fun p hp q hq he => ?_,
    fun p hp => injective_mfderiv_rescale (by norm_num) one_ne_zero
      (h.contMDiffOn.contMDiffAt (hO.mem_nhds (hm p hp))) (h.injective_mfderiv _ (hm p hp)),
    fun p hp => h.mapsTo (hm p hp)⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (h.injOn (hm p hp) (hm q hq) he)
  exact Prod.ext (by simpa using h1) (by simpa using h2)

/-- The strip `J` lies in the page of angle `π` and ends at the binding, where it is straight in the
tubes at distance at most `δ`. -/
structure IsEndStrip (π : M → ℂ) (T : Knot.Tube L) (δ : ℝ) (J : ℝ × ℝ → M) : Prop where
  /-- The straight part is not empty. -/
  pos : 0 < δ
  /-- The straight part is short. -/
  le_quarter : δ ≤ 1 / 4
  /-- The strip is continuous. -/
  continuousOn : ContinuousOn J (Icc 0 1 ×ˢ Icc (-1) 1)
  /-- It is embedded. -/
  injOn : InjOn J (Icc 0 1 ×ˢ Icc (-1) 1)
  /-- Off its ends it lies in the page. -/
  mem_page : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, J p ∈ openPage L π
  /-- It is smooth on the open box. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ J (Ioo 0 1 ×ˢ Ioo (-1) 1)
  /-- It is immersed there. -/
  injective_mfderiv : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) J p)
  /-- It ends straight at the binding. -/
  exists_end : ∃ (j : Fin n) (t c k : ℝ), c ≠ 0 ∧ 0 < k ∧ k ≤ 1 / 3 ∧
    ∀ s ∈ Icc (1 - δ) 1, ∀ u ∈ Icc (-1 : ℝ) 1,
      J (s, u) = T j (t + c * u, ((-(k * (1 - s)) : ℝ) : ℂ))

/-- A thinner strip. -/
theorem IsEndStrip.thin (h : IsEndStrip π T δ J) {δ' : ℝ} (h0 : 0 < δ') (h1 : δ' ≤ δ) (hμ : 0 < μ)
    (hμ1 : μ ≤ 1) : IsEndStrip π T δ' fun p => J (0 + 1 * p.1, μ * p.2) := by
  have hI : ∀ u ∈ Icc (-1 : ℝ) 1, μ * u ∈ Icc (-1 : ℝ) 1 := fun u hu =>
    ⟨by nlinarith [hu.1, hu.2], (mul_le_of_le_one_right hμ.le hu.2).trans hμ1⟩
  have hC : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ((0 + 1 * p.1, μ * p.2) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun p hp =>
    ⟨by rw [zero_add, one_mul]; exact hp.1, hI _ hp.2⟩
  have hO : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
      ((0 + 1 * p.1, μ * p.2) : ℝ × ℝ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun p hp =>
    ⟨by rw [zero_add, one_mul]; exact hp.1, by nlinarith [hp.2.1, hp.2.2],
      (mul_lt_of_lt_one_right hμ hp.2.2).trans_le hμ1⟩
  have hs := fun p hp =>
    h.contMDiffOn.contMDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hO p hp))
  obtain ⟨j, t, c, k, hc, hk, hk3, he⟩ := h.exists_end
  refine ⟨h0, h1.trans h.le_quarter, h.continuousOn.comp (by fun_prop) hC, fun p hp q hq he => ?_,
    fun p hp => h.mem_page _ ⟨by rw [zero_add, one_mul]; exact hp.1, hI _ hp.2⟩,
    fun p hp => (contMDiffAt_rescale (hs p hp)).contMDiffWithinAt,
    fun p hp => injective_mfderiv_rescale one_ne_zero hμ.ne' (hs p hp)
      (h.injective_mfderiv _ (hO p hp)), j, t, c * μ, k, mul_ne_zero hc hμ.ne', hk, hk3,
    fun s hs u hu => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (h.injOn (hC p hp) (hC q hq) he)
    exact Prod.ext (by simpa using h1) (mul_left_cancel₀ hμ.ne' h2)
  · show J (0 + 1 * s, μ * u) = _
    rw [zero_add, one_mul, he s ⟨(sub_le_sub (by norm_num) h1).trans hs.1, hs.2⟩ _ (hI u hu),
        mul_assoc]

/-- A strip ends at the binding. -/
theorem IsEndStrip.apply_one_mem (h : IsEndStrip π T δ J) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    J (1, u) ∈ ⋃ i, range (L i) := by
  obtain ⟨j, t, c, k, -, -, -, he⟩ := h.exists_end
  rw [he 1 ⟨sub_le_self _ h.pos.le, le_rfl⟩ u hu, sub_self, mul_zero, neg_zero, Complex.ofReal_zero,
    T.core]
  exact mem_iUnion.2 ⟨j, _, rfl⟩

/-- An arc of a strip that runs in a part of the page arrives at its end. -/
theorem IsEndStrip.mem_withFeet (h : IsEndStrip π T δ J) {S : Set M} {u : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1) (hS : ∀ s ∈ Ioo (0 : ℝ) 1, J (s, u) ∈ S) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) : J (s, u) ∈ withFeet T S := by
  rcases hs.2.lt_or_eq with h1 | rfl
  · exact subset_withFeet (hS s ⟨hs.1, h1⟩)
  · obtain ⟨j, t, c, k, -, hk, -, he⟩ := h.exists_end
    exact mem_withFeet_of_straight_end (γ := fun s => J (s, u)) hS h.pos
      (h.le_quarter.trans (by norm_num)) hk fun s hs => he s hs u hu

/-- A strip that ends at the binding contains the page near some of its points. -/
theorem IsEndStrip.meetsEnd (h : IsEndStrip π T δ J) {a b : ℝ} (ha : -1 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : MeetsEnd T (J '' (Ioo 0 1 ×ˢ Ioo a b)) := by
  obtain ⟨j, t, c, k, hc, hk, -, he⟩ := h.exists_end
  have hc' : 0 < |c| := abs_pos.2 hc
  have hδ := h.pos
  have hδ4 := h.le_quarter
  refine ⟨j, t + c * ((a + b) / 2), min (|c| * ((b - a) / 2)) (k * δ), lt_min (mul_pos hc'
    (by linarith)) (mul_pos hk hδ), fun s r hs hr hr' => ⟨(1 - r / k, (s - t) / c), ?_, ?_⟩⟩
  all_goals
    have h1 : r / k < δ := by
      rw [div_lt_iff₀ hk, mul_comm]
      exact hr'.trans_le (min_le_right _ _)
    have h2 : 0 < r / k := by positivity
    have h3 : |(s - t) / c - (a + b) / 2| < (b - a) / 2 := by
      have h4 : (s - t) / c - (a + b) / 2 = (s - (t + c * ((a + b) / 2))) / c := by
        field_simp
        ring
      rw [h4, abs_div, div_lt_iff₀ hc', mul_comm ((b - a) / 2)]
      exact hs.trans_le (min_le_left _ _)
    have h5 := abs_lt.1 h3
  · exact ⟨⟨sub_pos.2 (h1.trans_le (hδ4.trans (by norm_num))), sub_lt_self _ h2⟩, by linarith
      [h5.1], by linarith [h5.2]⟩
  · rw [he _ ⟨sub_le_sub (by norm_num) h1.le, sub_le_self _ h2.le⟩ _
      ⟨by linarith [h5.1], by linarith [h5.2]⟩,
      sub_sub_cancel, mul_div_cancel₀ _ hk.ne', mul_div_cancel₀ _ hc, add_sub_cancel]

/-- The closed set `Z` consists of a part of the page and points of the binding at which it arrives,
and the page is joined to the binding off it. -/
structure IsPageCut (π : M → ℂ) (T : Knot.Tube L) (Z : Set M) : Prop where
  /-- The set is closed. -/
  isClosed : IsClosed Z
  /-- It consists of a part of the page and its feet. -/
  subset_withFeet : Z ⊆ withFeet T (Z ∩ openPage L π)
  /-- The rest of the page is joined to the binding. -/
  reachesEnd : ReachesEnd π T Z

section Paste

variable (hE : IsPageSquare π L E η) (hJ : IsEndStrip π T δ J) (hJ' : IsEndStrip π T δ J')
  (hε : 0 < ε) (hεη : ε < η)
  (h1 : ∀ s ∈ Icc 0 δ, ∀ u ∈ Icc (-1 : ℝ) 1, J (s, u) = E (s, ε * u))
  (h2 : ∀ s ∈ Icc 0 δ, ∀ u ∈ Icc (-1 : ℝ) 1, J' (s, u) = E (-s, ε * u))
  (hd : Disjoint (J '' (Ioc 0 1 ×ˢ Icc (-1) 1)) (J' '' (Ioc 0 1 ×ˢ Icc (-1) 1)))

include hE hJ hJ' hε hεη h1 h2 in
/-- The pasted strip is smooth and immersed. -/
theorem pastedHalves_smooth {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (pastedHalves J J') p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (pastedHalves J J') p) := by
  have hcase : ∀ g : ℝ × ℝ → M, pastedHalves J J' =ᶠ[𝓝 p] g →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ g p → Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) g p) →
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (pastedHalves J J') p ∧
          Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (pastedHalves J J') p) := fun g h h1 h2 =>
    ⟨h1.congr_of_eventuallyEq h, by rwa [h.mfderiv_eq]⟩
  have hO : IsOpen (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := isOpen_Ioo.prod isOpen_Ioo
  have hu : 1 * p.2 ∈ Ioo (-1 : ℝ) 1 := by rw [one_mul]; exact hp.2
  rcases lt_trichotomy p.1 (1 / 2) with h | h | h
  · have h3 : ((1 + -2 * p.1, 1 * p.2) : ℝ × ℝ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 :=
      ⟨⟨by linarith, by linarith [hp.1.1]⟩, hu⟩
    have h4 := hJ'.contMDiffOn.contMDiffAt (hO.mem_nhds h3)
    exact hcase _ (eventually_of_mem ((isOpen_lt continuous_fst continuous_const).mem_nhds h)
      fun q hq => if_pos hq) (contMDiffAt_rescale h4)
      (injective_mfderiv_rescale (by norm_num) one_ne_zero h4 (hJ'.injective_mfderiv _ h3))
  · have h3 : ((-1 + 2 * p.1, ε * p.2) : ℝ × ℝ) ∈ Ioo (-η) η ×ˢ Ioo (-η) η := by
      rw [h]
      norm_num
      exact ⟨hE.pos, by nlinarith [hp.2.1], (mul_le_of_le_one_right hε.le hp.2.2.le).trans_lt hεη⟩
    have h4 := hE.contMDiffOn.contMDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds h3)
    refine hcase _ ?_ (contMDiffAt_rescale h4)
      (injective_mfderiv_rescale (by norm_num) hε.ne' h4 (hE.injective_mfderiv _ h3))
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      (show p ∈ Ioo (1 / 2 - δ / 2) (1 / 2 + δ / 2) ×ˢ Ioo (-1 : ℝ) 1 from
        ⟨⟨by linarith [hJ.pos], lt_add_of_le_of_pos h.le (div_pos hJ.pos zero_lt_two)⟩, hp.2⟩)] with
            q hq
    exact pastedHalves_eq h1 h2 (abs_le.2 ⟨le_sub_iff_add_le'.2 hq.1.1.le, by linarith [hq.1.2]⟩)
      (Ioo_subset_Icc_self hq.2)
  · have h3 : ((-1 + 2 * p.1, 1 * p.2) : ℝ × ℝ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 :=
      ⟨⟨by linarith, by linarith [hp.1.2]⟩, hu⟩
    have h4 := hJ.contMDiffOn.contMDiffAt (hO.mem_nhds h3)
    exact hcase _ (eventually_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds h)
      fun q hq => if_neg (not_lt.2 (le_of_lt hq))) (contMDiffAt_rescale h4)
      (injective_mfderiv_rescale (by norm_num) one_ne_zero h4 (hJ.injective_mfderiv _ h3))

include hJ hJ' h1 h2 in
/-- The pasted strip is continuous. -/
theorem continuousOn_pastedHalves :
    ContinuousOn (pastedHalves J J') (Icc 0 1 ×ˢ Icc (-1) 1) := by
  have hcl : ∀ a b : ℝ, IsClosed (Icc a b ×ˢ Icc (-1 : ℝ) 1) := fun a b =>
    isClosed_Icc.prod isClosed_Icc
  rw [show Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 from
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm, union_prod]
  refine ContinuousOn.union_of_isClosed ((hJ'.continuousOn.comp
    (f := fun p : ℝ × ℝ => ((1 + -2 * p.1, 1 * p.2) : ℝ × ℝ)) (by fun_prop) fun p hp =>
      ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, by simpa using hp.2⟩).congr
        fun p hp => ?_) ((hJ.continuousOn.comp
    (f := fun p : ℝ × ℝ => ((-1 + 2 * p.1, 1 * p.2) : ℝ × ℝ)) (by fun_prop) fun p hp =>
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by simpa using hp.2⟩).congr
        fun p hp => if_neg (not_lt.2 hp.1.1)) (hcl _ _) (hcl _ _)
  rcases hp.1.2.lt_or_eq with h | h
  · exact if_pos h
  · rw [pastedHalves_eq h1 h2 (by rw [h, sub_self, abs_zero]; linarith [hJ.pos]) hp.2, comp_apply,
      one_mul, h2 _ (by rw [h]; norm_num; exact hJ.pos.le) _ hp.2]
    congr 2
    ring

include hJ hJ' h1 h2 hd in
/-- The pasted strip is embedded. -/
theorem injOn_pastedHalves : InjOn (pastedHalves J J') (Icc 0 1 ×ˢ Icc (-1) 1) := by
  have hm : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, p.1 < 1 / 2 →
      ((1 + -2 * p.1, 1 * p.2) : ℝ × ℝ) ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun p hp h =>
    ⟨⟨by linarith, by linarith [hp.1.1]⟩, by rw [one_mul]; exact hp.2⟩
  have hm' : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, 1 / 2 ≤ p.1 →
      ((-1 + 2 * p.1, 1 * p.2) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun p hp h =>
    ⟨⟨by linarith, by linarith [hp.1.2]⟩, by rw [one_mul]; exact hp.2⟩
  have hsub : Ioc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆ Icc 0 1 ×ˢ Icc (-1) 1 :=
    prod_mono Ioc_subset_Icc_self subset_rfl
  have hne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      p.1 < 1 / 2 → 1 / 2 ≤ q.1 → pastedHalves J J' p ≠ pastedHalves J J' q :=
    fun p hp q hq h h' he => by
      rw [pastedHalves, pastedHalves, if_pos h, if_neg (not_lt.2 h')] at he
      rcases h'.lt_or_eq with h3 | h3
      · exact disjoint_left.1 hd ⟨_, ⟨⟨by linarith, (hm' q hq h').1.2⟩, (hm' q hq h').2⟩, rfl⟩
          ⟨_, hm p hp h, he⟩
      · have h4 : J (-1 + 2 * q.1, 1 * q.2) = J' (0, 1 * q.2) := by
          rw [← h3, h2 0 ⟨le_rfl, hJ.pos.le⟩ _ (hm' q hq h').2, neg_zero,
            show (-1 + 2 * (1 / 2) : ℝ) = 0 by norm_num, h1 0 ⟨le_rfl, hJ.pos.le⟩ _ (hm' q hq h').2]
        have h5 := (Prod.ext_iff.1 (hJ'.injOn (hsub (hm p hp h)) (show ((0, 1 * q.2) : ℝ × ℝ) ∈ _
          from ⟨⟨le_rfl, zero_le_one⟩, (hm' q hq h').2⟩) (he.trans h4))).1
        linarith [(hm p hp h).1.1]
  intro p hp q hq he
  rcases lt_or_ge p.1 (1 / 2) with h | h <;> rcases lt_or_ge q.1 (1 / 2) with h' | h'
  · rw [pastedHalves, pastedHalves, if_pos h, if_pos h'] at he
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hJ'.injOn (hsub (hm p hp h)) (hsub (hm q hq h')) he)
    exact Prod.ext (by simpa using h3) (by simpa using h4)
  · exact absurd he (hne p hp q hq h h')
  · exact absurd he.symm (hne q hq p hp h' h)
  · rw [pastedHalves, pastedHalves, if_neg (not_lt.2 h), if_neg (not_lt.2 h')] at he
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hJ.injOn (hm' p hp h) (hm' q hq h') he)
    exact Prod.ext (by simpa using h3) (by simpa using h4)

include hE hJ hJ' hε hεη h1 h2 in
/-- The pasted strip lies in the page. -/
theorem pastedHalves_mem_page {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    pastedHalves J J' p ∈ openPage L π := by
  have hu : 1 * p.2 ∈ Icc (-1 : ℝ) 1 := by rw [one_mul]; exact hp.2
  rcases lt_trichotomy p.1 (1 / 2) with h | h | h
  · rw [pastedHalves, if_pos h]
    exact hJ'.mem_page _ ⟨⟨by linarith, by linarith [hp.1.1]⟩, hu⟩
  · rw [pastedHalves_eq h1 h2 (by rw [h, sub_self, abs_zero]; linarith [hJ.pos]) hp.2, h]
    refine hE.mapsTo ⟨?_, by nlinarith [hp.2.1], by nlinarith [hp.2.2]⟩
    norm_num
    exact hE.pos
  · rw [pastedHalves, if_neg (not_lt.2 h.le)]
    exact hJ.mem_page _ ⟨⟨by linarith, by linarith [hp.1.2]⟩, hu⟩

include hE hJ hJ' hε hεη h1 h2 hd in
/-- The pasted strip runs with the binding at one end and against it at the other one. -/
theorem isStripSystem_pastedHalves {j j' : Fin n} {t c k t' c' k' : ℝ} (hc : 0 < c) (hc' : c' < 0)
    (hk : 0 < k) (hk3 : k ≤ 1 / 3) (hk' : 0 < k') (hk'3 : k' ≤ 1 / 3)
    (he : ∀ s ∈ Icc (1 - δ) 1, ∀ u ∈ Icc (-1 : ℝ) 1,
      J (s, u) = T j (t + c * u, ((-(k * (1 - s)) : ℝ) : ℂ)))
    (he' : ∀ s ∈ Icc (1 - δ) 1, ∀ u ∈ Icc (-1 : ℝ) 1,
      J' (s, u) = T j' (t' + c' * u, ((-(k' * (1 - s)) : ℝ) : ℂ))) :
    IsStripSystem π T (δ / 2) fun _ : Unit => pastedHalves J J' := by
  have hδ := hJ.pos
  have hδ4 := hJ.le_quarter
  have hs := fun p hp => pastedHalves_smooth hE hJ hJ' hε hεη h1 h2 (p := p) hp
  refine ⟨div_pos hδ zero_lt_two, (div_le_iff₀ zero_lt_two).2 (hδ4.trans (by norm_num)), fun _ =>
      continuousOn_pastedHalves hJ hJ' h1 h2,
    fun _ => injOn_pastedHalves hJ hJ' h1 h2 hd, fun i l hil => absurd rfl hil,
    fun _ p hp => pastedHalves_mem_page hE hJ hJ' hε hεη h1 h2 hp,
    fun _ p hp => (hs p hp).1.contMDiffWithinAt, fun _ p hp => (hs p hp).2,
    fun _ => ⟨j, t, c, 2 * k, hc, mul_pos zero_lt_two hk, by linarith, fun s hs u hu => ?_⟩,
    fun _ => ⟨j', t', -c', 2 * k', neg_pos.2 hc', mul_pos zero_lt_two hk', by linarith, fun s hs u
        hu
        => ?_⟩⟩
  · rw [pastedHalves, if_neg (not_lt.2 (by linarith [hs.1])), one_mul,
      he _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ _ hu,
      show k * (1 - (-1 + 2 * s)) = 2 * k * (1 - s) by ring]
  · rw [pastedHalves, if_pos (show s < 1 / 2 by linarith [hs.2]), one_mul,
      he' _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _ hu,
      show k' * (1 - (1 + -2 * s)) = 2 * k' * s by ring, neg_mul, sub_neg_eq_add]

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

include hE hJ hJ' hε hεη h1 h2 hd in
/-- **Two strips pasted into one.**  Two strips run from the axis of a square to the binding on
either side of it.  They are pasted into one strip that crosses the axis. -/
theorem IsEndStrip.exists_paste {o : Manifold.Orientation (𝓡 3) M} (hT : T.PreservesOrientation o)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) :
    ∃ F : ℝ × ℝ → M, IsStripSystem π T (δ / 2) (fun _ : Unit => F) ∧
      (∀ u ∈ Icc (-1 : ℝ) 1, F (1 / 2, u) = E (0, ε * u)) ∧
      F '' (Icc 0 1 ×ˢ Icc (-1) 1) = J '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ J' '' (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, p.1 ≠ 1 / 2 →
        F p ∈ J '' (Ioc 0 1 ×ˢ Icc (-1) 1) ∪ J' '' (Ioc 0 1 ×ˢ Icc (-1) 1) := by
  obtain ⟨j, t, c, k, hc, hk, hk3, he⟩ := hJ.exists_end
  obtain ⟨j', t', c', k', hc', hk', hk'3, he'⟩ := hJ'.exists_end
  have hδ := hJ.pos
  have hδ4 := hJ.le_quarter
  have hs := fun p hp => pastedHalves_smooth hE hJ hJ' hε hεη h1 h2 (p := p) hp
  have hcc : c * c' < 0 := mul_neg_of_straight_ends (F := pastedHalves J J') hT hsm hπ one_pos
    (half_pos hδ) (by linarith) (fun p hp => (hs p hp).1.contMDiffWithinAt)
    (fun p hp => (hs p hp).2) (fun p hp => pastedHalves_mem_page hE hJ hJ' hε hεη h1 h2
      ⟨hp.1, Ioo_subset_Icc_self hp.2⟩) hc hc' (k₁ := 2 * k) (k₀ := 2 * k') (by linarith)
    (by linarith) (by nlinarith) (by nlinarith)
    (fun s hs u hu => by
      rw [pastedHalves, if_neg (not_lt.2 (by linarith [hs.1])), one_mul,
        he _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ _ (Ioo_subset_Icc_self hu),
        show k * (1 - (-1 + 2 * s)) = 2 * k * (1 - s) by ring])
    fun s hs u hu => by
      rw [pastedHalves, if_pos (show s < 1 / 2 by linarith [hs.2]), one_mul,
        he' _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _ (Ioo_subset_Icc_self hu),
        show k' * (1 - (1 + -2 * s)) = 2 * k' * s by ring]
  have hmid : ∀ u ∈ Icc (-1 : ℝ) 1, pastedHalves J J' (1 / 2, u) = E (0, ε * u) := fun u hu => by
    rw [pastedHalves_eq h1 h2 (by rw [sub_self, abs_zero]; linarith) hu]
    norm_num
  rcases hc.lt_or_gt with h0 | h0
  · let E' : ℝ × ℝ → M := fun p => E (0 + -1 * p.1, 1 * p.2)
    have h1' : ∀ s ∈ Icc 0 δ, ∀ u ∈ Icc (-1 : ℝ) 1, J' (s, u) = E' (s, ε * u) := fun s hs u hu => by
      rw [h2 s hs u hu]
      simp [E']
    have h2' : ∀ s ∈ Icc 0 δ, ∀ u ∈ Icc (-1 : ℝ) 1, J (s, u) = E' (-s, ε * u) := fun s hs u hu => by
      rw [h1 s hs u hu]
      simp [E']
    refine ⟨pastedHalves J' J, isStripSystem_pastedHalves hE.flip hJ' hJ hε hεη h1' h2' hd.symm
      (by nlinarith) h0 hk' hk'3 hk hk3 he' he, fun u hu => ?_, ?_, fun p hp h => ?_⟩
    · rw [pastedHalves_eq (δ := δ) (E := E') h1' h2' (by rw [sub_self, abs_zero]; linarith) hu]
      norm_num [E']
    · rw [image_pastedHalves (E := E') hδ.le h1' h2', union_comm]
    · rw [union_comm]
      exact pastedHalves_mem hp h
  · exact ⟨pastedHalves J J', isStripSystem_pastedHalves hE hJ hJ' hε hεη h1 h2 hd h0
      (by nlinarith) hk hk3 hk' hk'3 he he', hmid, image_pastedHalves hδ.le h1 h2,
      fun p hp h => pastedHalves_mem hp h⟩

end Paste

end FurtherProofs.ContactClass

end
