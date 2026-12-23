/-
A page cut along an arc is cut along a strip that crosses the arc.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.EndStrip
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.PageOpen
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.PageStrip

/-!
# A strip across an arc

A closed part of a page is an arc near one of its points, and the rest of the page is joined to the
binding.  Then a strip crosses the arc and runs to the binding on either side of it, and the page
is still joined to the binding off the strip.

## Main results

* `FurtherProofs.ContactClass.IsPageCut.exists_strip`: the strip.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FarFloer.Contact

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {π : M → ℂ} {T : Knot.Tube L} {Z : Set M} {E J : ℝ × ℝ → M} {η δ μ : ℝ}
  (o : Manifold.Orientation (𝓡 3) M)
  (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
  (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))

include o hsm hπ

/-- A thin strip that begins in the part is added to it. -/
theorem IsPageCut.union (hZ : IsPageCut π T Z) (hJ : IsEndStrip π T δ J)
    (hJ0 : ∀ u ∈ Icc (-1 : ℝ) 1, J (0, u) ∈ Z)
    (hJZ : ∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, J p ∉ Z) (hμ : 0 < μ) (hμ1 : μ < 1) :
    IsPageCut π T (Z ∪ J '' (Icc 0 1 ×ˢ Icc (-μ) μ)) := by
  have hO : IsOpen (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := isOpen_Ioo.prod isOpen_Ioo
  have hμI : Icc (-μ) μ ⊆ Ioo (-1) 1 := fun u hu =>
      ⟨(neg_lt_neg hμ1).trans_le hu.1, hu.2.trans_lt hμ1⟩
  have hbox : Icc (0 : ℝ) 1 ×ˢ Icc (-μ) μ ⊆ Icc 0 1 ×ˢ Icc (-1) 1 :=
    prod_mono subset_rfl (hμI.trans Ioo_subset_Icc_self)
  have hK : IsClosed (J '' (Icc 0 1 ×ˢ Icc (-μ) μ)) :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hJ.continuousOn.mono hbox)).isClosed
  have hpage := fun (p : ℝ × ℝ) (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) =>
    hJ.mem_page p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
  obtain ⟨N, hN, hJN⟩ := exists_isOpen_image_eq o hsm hπ hO hJ.contMDiffOn hJ.injective_mfderiv
    hpage
  refine ⟨hZ.isClosed.union hK, union_subset (hZ.subset_withFeet.trans (withFeet_mono
    (inter_subset_inter_left _ subset_union_left))) ?_, hZ.reachesEnd.union hsm hZ.isClosed hK hN
      ?_ fun x hx => ?_⟩
  · rintro _ ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
    rcases hs.1.eq_or_lt with rfl | h
    · exact withFeet_mono (inter_subset_inter_left _ subset_union_left)
        (hZ.subset_withFeet (hJ0 u (Ioo_subset_Icc_self (hμI hu))))
    · refine hJ.mem_withFeet (Ioo_subset_Icc_self (hμI hu)) (fun s hs => ?_) ⟨h, hs.2⟩
      exact ⟨Or.inr ⟨(s, u), ⟨Ioo_subset_Icc_self hs, hu⟩, rfl⟩, hpage (s, u) ⟨hs, hμI hu⟩⟩
  · rintro x ⟨⟨hx, hxZ⟩, ⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
    refine (hJN.le ⟨(s, u), ⟨⟨lt_of_le_of_ne hs.1 fun h => hxZ ?_, lt_of_le_of_ne hs.2 fun h => ?_⟩,
      hμI hu⟩, rfl⟩).1
    · obtain rfl : 0 = s := h
      exact hJ0 u (Ioo_subset_Icc_self (hμI hu))
    · obtain rfl : s = 1 := h
      exact hx.2 (hJ.apply_one_mem (Ioo_subset_Icc_self (hμI hu)))
  · obtain ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩ := hJN.ge ⟨hx.1.2, hx.1.1⟩
    have key : ∀ a b : ℝ, -1 ≤ a → a < b → b ≤ 1 → u ∈ Ioo a b → Disjoint (Ioo a b) (Icc (-μ) μ) →
        ∃ C ⊆ openPage L π \ (Z ∪ J '' (Icc 0 1 ×ˢ Icc (-μ) μ)), IsPreconnected C ∧ J (s, u) ∈ C ∧
          MeetsEnd T C := fun a b ha hab hb hu hd => by
      have hI : Ioo a b ⊆ Ioo (-1) 1 := Ioo_subset_Ioo ha hb
      refine ⟨J '' (Ioo 0 1 ×ˢ Ioo a b), ?_, (isPreconnected_Ioo.prod isPreconnected_Ioo).image J
        (hJ.continuousOn.mono (prod_mono Ioo_subset_Icc_self (hI.trans Ioo_subset_Icc_self))),
        ⟨(s, u), ⟨hs, hu⟩, rfl⟩, hJ.meetsEnd ha hab hb⟩
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨hpage p ⟨hp.1, hI hp.2⟩, ?_⟩
      rintro (h | ⟨q, hq, h⟩)
      · exact hJZ p ⟨Ioo_subset_Ioc_self hp.1, Ioo_subset_Icc_self (hI hp.2)⟩ h
      · obtain rfl := hJ.injOn (hbox hq) ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self (hI hp.2)⟩ h
        exact disjoint_left.1 hd hp.2 hq.2
    rcases le_or_gt (-μ) u with h | h
    · have h1 : μ < u := by
        by_contra! h1
        exact hx.2 (Or.inr ⟨(s, u), ⟨Ioo_subset_Icc_self hs, h, h1⟩, rfl⟩)
      exact key μ 1 (le_trans (by norm_num) hμ.le) hμ1 le_rfl ⟨h1, hu.2⟩
        (disjoint_left.2 fun v hv hv' => not_le.2 hv.1 hv'.2)
    · exact key (-1) (-μ) le_rfl (neg_lt_neg hμ1) (neg_le.2 (le_trans (by norm_num) hμ.le))
        ⟨hu.1, h⟩
        (disjoint_left.2 fun v hv hv' => not_le.2 hv.2 hv'.1)

/-- A strip runs from the axis of a square to the binding if one half of the square lies off a part
off which the page is joined to the binding. -/
theorem IsPageCut.exists_isEndStrip (hZ : IsPageCut π T Z) (hE : IsPageSquare π L E η)
    (hE0 : E 0 ∈ Z) (hEZ : ∀ p ∈ Ioo (-η) η ×ˢ Ioo (-η) η, 0 < p.1 → E p ∉ Z) :
    ∃ (J : ℝ × ℝ → M) (δ ε : ℝ), 0 < ε ∧ ε < η ∧ δ < η ∧ IsEndStrip π T δ J ∧
      (∀ s ∈ Icc 0 δ, ∀ u ∈ Icc (-1 : ℝ) 1, J (s, u) = E (s, ε * u)) ∧
      ∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, J p ∉ Z := by
  have hη := hE.pos
  let H : Set M := E '' (Ioo 0 η ×ˢ Ioo (-η) η)
  have hsq : Ioo 0 η ×ˢ Ioo (-η) η ⊆ Ioo (-η) η ×ˢ Ioo (-η) η :=
    prod_mono (Ioo_subset_Ioo (by linarith) le_rfl) subset_rfl
  have hH : IsPreconnected H := (isPreconnected_Ioo.prod isPreconnected_Ioo).image E
    (hE.contMDiffOn.continuousOn.mono hsq)
  have hHZ : H ⊆ openPage L π \ Z := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hE.mapsTo (hsq hp), hEZ p (hsq hp) hp.1.1⟩
  have hx : E (η / 2, 0) ∈ H := ⟨_, ⟨⟨div_pos hη zero_lt_two, half_lt_self hη⟩, neg_lt_zero.2 hη,
      hη⟩, rfl⟩
  set U := connectedComponentIn (openPage L π \ Z) (E (η / 2, 0))
  have hU : U ⊆ openPage L π \ Z := connectedComponentIn_subset _ _
  obtain ⟨W, hW, hUW : U = W ∩ openPage L π⟩ := exists_isOpen_component hsm hZ.isClosed _
  obtain ⟨C, hC, hCp, hxC, j, t, η', hη', hT⟩ := hZ.reachesEnd _ (hHZ hx)
  have hCU := hCp.subset_connectedComponentIn hxC hC
  have hm : 0 < min η η' := lt_min hη hη'
  have hsub : Ioo (-min η η') (min η η') ×ˢ Ioo (-min η η') (min η η') ⊆
      Ioo (-η) η ×ˢ Ioo (-η) η := by
    have h1 := Ioo_subset_Ioo (neg_le_neg (min_le_left η η')) (min_le_left η η')
    exact prod_mono h1 h1
  have hE' := hE.mono hm (min_le_left _ _)
  obtain ⟨J, ε, δ, t', c, k, hε, hεη, hδ, hδη, hδ4, hc, hk, hk3, hJc, hJi, hJU, hJs, hJd, hJ0,
    hJ1⟩ := exists_pageStrip o hsm hπ hW hUW isPreconnected_connectedComponentIn hm hE'.contMDiffOn
      hE'.injOn hE'.injective_mfderiv hE'.mapsTo (fun p hp h =>
        hH.subset_connectedComponentIn hx hHZ ⟨p, ⟨⟨h, (hsub hp).1.2⟩, (hsub hp).2⟩, rfl⟩)
      (fun h => (hU h).2 hE0) fun s r h1 h2 h3 => hCU (hT s r (h1.trans_le (min_le_right _ _)) h2
        (h3.trans_le (min_le_right _ _)))
  have hJ : IsEndStrip π T δ J := ⟨hδ, hδ4, hJc, hJi, fun p hp => (hU (hJU p hp)).1, hJs, hJd,
    j, t', c, k, hc, hk, hk3, hJ1⟩
  refine ⟨J, δ, ε, hε, hεη.trans_le (min_le_left _ _), hδη.trans_le (min_le_left _ _), hJ, hJ0,
    fun p hp h => disjoint_left.1 (disjoint_withFeet (hU.trans sdiff_subset) inter_subset_right
      (disjoint_left.2 fun x hx hx' => (hU hx).2 hx'.1))
      (hJ.mem_withFeet hp.2 (fun s hs => hJU _ ⟨hs, hp.2⟩) hp.1) (hZ.subset_withFeet h)⟩

omit o in
/-- **A strip across an arc.**  The page is joined to the binding off a closed part, which is the
axis in a square.  A strip crosses the axis and runs to the binding on either side, and the page is
still joined to the binding off the strip. -/
theorem IsPageCut.exists_strip {o : Manifold.Orientation (𝓡 3) M} (hT : T.PreservesOrientation o)
    (hZ : IsPageCut π T Z) (hE : IsPageSquare π L E η)
    (hEZ : ∀ p ∈ Ioo (-η) η ×ˢ Ioo (-η) η, E p ∈ Z ↔ p.1 = 0) :
    ∃ (F : ℝ × ℝ → M) (δ ε : ℝ), 0 < ε ∧ ε < η ∧ IsStripSystem π T δ (fun _ : Unit => F) ∧
      (∀ u ∈ Icc (-1 : ℝ) 1, F (1 / 2, u) = E (0, ε * u)) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, p.1 ≠ 1 / 2 → F p ∉ Z) ∧
      IsPageCut π T (Z ∪ F '' (Icc 0 1 ×ˢ Icc (-1) 1)) := by
  have hη := hE.pos
  have h00 : (0 : ℝ × ℝ) ∈ Ioo (-η) η ×ˢ Ioo (-η) η := by simp [hη]
  have hE0 : E 0 ∈ Z := (hEZ 0 h00).2 rfl
  have haxis : ∀ u ∈ Ioo (-η) η, E (0, u) ∈ Z := fun u hu =>
    (hEZ (0, u) ⟨⟨neg_lt_zero.2 hη, hη⟩, hu⟩).2 rfl
  -- the strip on the right
  obtain ⟨J₁, δ₁, ε₁, hε₁, hεη₁, hδη₁, hJ₁, hJE₁, hJZ₁⟩ := hZ.exists_isEndStrip o hsm hπ hE hE0
    fun p hp h h' => h.ne' ((hEZ p hp).1 h')
  have hJ0₁ : ∀ u ∈ Icc (-1 : ℝ) 1, J₁ (0, u) ∈ Z := fun u hu => by
    rw [hJE₁ 0 ⟨le_rfl, hJ₁.pos.le⟩ u hu]
    exact haxis _ ⟨by nlinarith [hu.1], (mul_le_of_le_one_right hε₁.le hu.2).trans_lt hεη₁⟩
  have hhalf : Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ Icc 0 1 ×ˢ Icc (-1) 1 :=
    prod_mono subset_rfl (Icc_subset_Icc (by norm_num) (by norm_num))
  set Z₁ : Set M := Z ∪ J₁ '' (Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2))
  have hZ₁ : IsPageCut π T Z₁ := hZ.union o hsm hπ hJ₁ hJ0₁ hJZ₁ (by norm_num) (by norm_num)
  -- it does not come back to the square
  obtain ⟨η', hη', hη'η, hEZ'⟩ : ∃ η' > 0, η' ≤ η ∧ ∀ p ∈ Ioo (-η') η' ×ˢ Ioo (-η') η', 0 < p.1 →
      E (0 + -1 * p.1, 1 * p.2) ∉ Z₁ := by
    have hK : IsClosed (J₁ '' (Icc δ₁ 1 ×ˢ Icc (-1) 1)) :=
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hJ₁.continuousOn.mono
        (prod_mono (Icc_subset_Icc hJ₁.pos.le le_rfl) subset_rfl))).isClosed
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ((hE.contMDiffOn.continuousOn.continuousAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds h00)).preimage_mem_nhds (hK.isOpen_compl.mem_nhds
        (by
          rintro ⟨p, hp, he⟩
          exact hJZ₁ p ⟨⟨hJ₁.pos.trans_le hp.1.1, hp.1.2⟩, hp.2⟩ (he ▸ hE0))))
    refine ⟨min η r, lt_min hη hr, min_le_left _ _, fun p hp h0 => ?_⟩
    have h1 : |p.1| < min η r := abs_lt.2 hp.1
    have h2 : |p.2| < min η r := abs_lt.2 hp.2
    have h3 : ((0 + -1 * p.1, 1 * p.2) : ℝ × ℝ) ∈ Ioo (-η) η ×ˢ Ioo (-η) η :=
      ⟨abs_lt.1 (by simpa using h1.trans_le (min_le_left _ _)),
        abs_lt.1 (by simpa using h2.trans_le (min_le_left _ _))⟩
    rintro (h | ⟨⟨s, u⟩, ⟨hs, hu⟩, he⟩)
    · have h4 : 0 + -1 * p.1 = 0 := (hEZ _ h3).1 h
      linarith
    have hu' : u ∈ Icc (-1 : ℝ) 1 := ⟨le_trans (by norm_num) hu.1, hu.2.trans (by norm_num)⟩
    rcases le_or_gt δ₁ s with h | h
    · refine hball (?_ : ((0 + -1 * p.1, 1 * p.2) : ℝ × ℝ) ∈ _) ⟨(s, u), ⟨⟨h, hs.2⟩, hu'⟩, he⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa using h1.trans_le (min_le_right _ _),
        by simpa using h2.trans_le (min_le_right _ _)⟩
    · rw [hJE₁ s ⟨hs.1, h.le⟩ u hu'] at he
      have h4 := (Prod.ext_iff.1 (hE.injOn ⟨⟨by linarith [hs.1], by linarith⟩,
        by nlinarith [hu'.1], by nlinarith [hu'.2]⟩ h3 he)).1
      have h5 : s = 0 + -1 * p.1 := h4
      linarith [hs.1]
  -- the strip on the left
  obtain ⟨J₂, δ₂, ε₂, hε₂, hεη₂, hδη₂, hJ₂, hJE₂, hJZ₂⟩ := hZ₁.exists_isEndStrip o hsm hπ
    (hE.flip.mono hη' hη'η) (Or.inl (by simpa using haxis 0 ⟨neg_lt_zero.2 hη, hη⟩)) hEZ'
  -- both made equally thin
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε > 0, 2 * ε ≤ ε₁ ∧ 2 * ε ≤ ε₂ :=
    ⟨min ε₁ ε₂ / 2, half_pos (lt_min hε₁ hε₂), by linarith [min_le_left ε₁ ε₂],
      by linarith [min_le_right ε₁ ε₂]⟩
  have hμ : ∀ {e : ℝ}, 0 < e → 2 * ε ≤ e →
      0 < ε / e ∧ ε / e ≤ 1 / 2 ∧ ∀ u, e * (ε / e * u) = ε * u := fun he h =>
    ⟨div_pos hε he, by rw [div_le_iff₀ he]; linarith, fun u => by field_simp⟩
  obtain ⟨hμ₁, hμ₁2, hμ₁e⟩ := hμ hε₁ hε1
  obtain ⟨hμ₂, hμ₂2, hμ₂e⟩ := hμ hε₂ hε2
  have hI : ∀ {μ u : ℝ}, 0 < μ → μ ≤ 1 / 2 → u ∈ Icc (-1 : ℝ) 1 →
      μ * u ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ∧ μ * u ∈ Icc (-1 : ℝ) 1 := fun h h' hu =>
    ⟨⟨by nlinarith [hu.1], (mul_le_of_le_one_right h.le hu.2).trans h'⟩, by nlinarith [hu.1],
        by nlinarith [hu.2]⟩
  have hδ : 0 < min δ₁ δ₂ := lt_min hJ₁.pos hJ₂.pos
  have hsub : Z ∪ J₁ '' (Icc 0 1 ×ˢ Icc (-(ε / ε₁)) (ε / ε₁)) ⊆ Z₁ :=
    union_subset_union_right _ (image_mono (prod_mono subset_rfl
      (Icc_subset_Icc (neg_le_neg hμ₁2) hμ₁2)))
  obtain ⟨F, hF, hF0, hFi, hFm⟩ := IsEndStrip.exists_paste hE
    (hJ₁.thin hδ (min_le_left _ _) hμ₁ (hμ₁2.trans (by norm_num)))
    (hJ₂.thin hδ (min_le_right _ _) hμ₂ (hμ₂2.trans (by norm_num))) hε
        (((le_mul_of_one_le_left hε.le one_le_two).trans hε1).trans_lt hεη₁)
    (fun s hs u hu => by
      rw [zero_add, one_mul, hJE₁ s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ _ (hI hμ₁ hμ₁2 hu).2,
        hμ₁e])
    (fun s hs u hu => by
      rw [zero_add, one_mul, hJE₂ s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ _ (hI hμ₂ hμ₂2 hu).2,
        hμ₂e, zero_add, neg_one_mul, one_mul])
    (by
      refine disjoint_left.2 ?_
      rintro _ ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩ ⟨⟨s', u'⟩, ⟨hs', hu'⟩, he⟩
      refine hJZ₂ (0 + 1 * s', ε / ε₂ * u') ⟨by rwa [zero_add, one_mul], (hI hμ₂ hμ₂2 hu').2⟩ ?_
      exact Or.inr ⟨(0 + 1 * s, ε / ε₁ * u), ⟨Ioc_subset_Icc_self (by rwa [zero_add, one_mul]),
        (hI hμ₁ hμ₁2 hu).1⟩, he.symm⟩) hT hsm hπ
  refine ⟨F, _, ε, hε, ((le_mul_of_one_le_left hε.le one_le_two).trans hε1).trans_lt hεη₁, hF, hF0,
      fun p hp h => ?_, ?_⟩
  · rcases hFm p hp h with ⟨q, hq, he⟩ | ⟨q, hq, he⟩
    · rw [← he]
      exact hJZ₁ _ ⟨by rw [zero_add, one_mul]; exact hq.1, (hI hμ₁ hμ₁2 hq.2).2⟩
    · rw [← he]
      exact fun h => hJZ₂ _ ⟨by rw [zero_add, one_mul]; exact hq.1, (hI hμ₂ hμ₂2 hq.2).2⟩ (Or.inl h)
  · rw [hFi, image_thin hμ₁, image_thin hμ₂, ← union_assoc]
    refine (hZ.union o hsm hπ hJ₁ hJ0₁ hJZ₁ hμ₁ (hμ₁2.trans_lt (by norm_num))).union o hsm hπ hJ₂
        (fun u hu => ?_)
      (fun p hp h => hJZ₂ p hp (hsub h)) hμ₂ (hμ₂2.trans_lt (by norm_num))
    rw [hJE₂ 0 ⟨le_rfl, hJ₂.pos.le⟩ u hu, mul_zero, add_zero, one_mul]
    exact Or.inl (haxis _ ⟨by nlinarith [hu.1],
        ((mul_le_of_le_one_right hε₂.le hu.2).trans_lt hεη₂).trans_le hη'η⟩)

end FurtherProofs.ContactClass

end
