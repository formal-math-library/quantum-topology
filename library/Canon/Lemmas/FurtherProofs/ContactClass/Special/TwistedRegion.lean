/-
The region of the basepoint of a diagram with a twist about the binding.
-/
import Canon.Lemmas.FloerAnalysis.Contact.StripOrientation
import Canon.Lemmas.FurtherProofs.ContactClass.Special.Blocked
import Canon.Lemmas.FurtherProofs.ContactClass.Special.OneSided
import Canon.Lemmas.FurtherProofs.ContactClass.Special.TubeChart

/-!
# The region of the basepoint with a twist about the binding

On the double of a page the region of the basepoint leaves the page of angle `π` through the gaps of
the binding between the arcs.  If the half turn of the pages twists the tubes by more than a half
turn, the arcs on the page of angle `0` close these gaps with triangles.  So the region lies on one
side of the upper circles at all crossings of this page.

## Main definitions

* `FurtherProofs.ContactClass.IsTwistedDouble`: the double of a page with its circles.

## Main results

* `FurtherProofs.ContactClass.IsTwistedDouble.isOneSidedAt`: the region at the crossings.
-/

open Set Function Filter Topology FarFloer.Contact FloerAnalysis.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {S : Type*} [TopologicalSpace S]

/-- The surface `S` with the map `θ` is the double of the page of angle `π`, and `a i` and `b i` are
the graphs of `g` and the lines at the height `c` in the strips of this page together with their
half turns `K` and back, where `K` twists the tubes by the angle `h`. -/
structure IsTwistedDouble (ρ : M → ℂ) (T : Knot.Tube L) (F : Fin d → ℝ × ℝ → M) (g : ℝ → ℝ)
    (c : ℝ) (h : ℝ → ℝ) (K : M → M) (θ : S → M) (a b : Fin d → Set S) : Prop where
  isEmbedding : IsEmbedding θ
  range_eq : range θ = {q | q ∈ (⋃ i, range (L i)) ∨ ρ q = 1 ∨ ρ q = -1}
  apply_tube : ∀ i t (w : ℂ), w ≠ 0 → ρ (T i (t, w)) = w / (‖w‖ : ℂ)
  turn_tube : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → K (T i p) = T i (p.1 + h ‖p.2‖, -p.2)
  lower : ∀ i x, x ∈ a i ↔ θ x ∈ (fun s => F i (s, g s)) '' Icc 0 1 ∪
    K '' ((fun s => F i (s, g s)) '' Icc 0 1)
  upper : ∀ i x, x ∈ b i ↔ θ x ∈ (fun s => F i (s, c)) '' Icc 0 1 ∪
    K ⁻¹' ((fun s => F i (s, c)) '' Icc 0 1)

namespace IsTwistedDouble

variable {ρ : M → ℂ} {T : Knot.Tube L} {F : Fin d → ℝ × ℝ → M} {g h : ℝ → ℝ} {c r δ : ℝ} {K : M → M}
  {θ : S → M} {a b : Fin d → Set S}

section Curves

variable (H : IsTwistedDouble ρ T F g c h K θ a b) (hneg : ∀ x ≤ 0, h x = 0)

include H hneg

/-- The lines in the tubes, turned by the twist, are in the upper circles. -/
theorem mem_upper {j : Fin n} {x : S} {w : ℂ} (hx : θ x = T j (w.re, (w.im : ℂ))) (hw : |w.im| ≤ 1)
    {i : Fin d}
    (hup : T j (w.re + h w.im, ((-|w.im| : ℝ) : ℂ)) ∈ (fun s => F i (s, c)) '' Icc 0 1) :
    x ∈ b i := by
  rw [H.upper, hx]
  rcases le_or_gt w.im 0 with h0 | h0
  · rw [hneg _ h0, add_zero, abs_of_nonpos h0, neg_neg] at hup
    exact Or.inl hup
  · rw [abs_of_pos h0] at hup hw
    refine Or.inr ?_
    rw [mem_preimage, H.turn_tube _ _ (by simpa [abs_of_pos h0] using hw)]
    simpa [abs_of_pos h0] using hup

/-- The graphs in the tubes, turned back by the twist, are in the lower circles. -/
theorem mem_lower {j : Fin n} {x : S} {w : ℂ} (hx : θ x = T j (w.re, (w.im : ℂ))) (hw : |w.im| ≤ 1)
    {i : Fin d}
    (hlow : T j (w.re - h w.im, ((-|w.im| : ℝ) : ℂ)) ∈ (fun s => F i (s, g s)) '' Icc 0 1) :
    x ∈ a i := by
  rw [H.lower, hx]
  rcases le_or_gt w.im 0 with h0 | h0
  · rw [hneg _ h0, sub_zero, abs_of_nonpos h0, neg_neg] at hlow
    exact Or.inl hlow
  · rw [abs_of_pos h0] at hlow hw
    refine Or.inr ⟨_, hlow, ?_⟩
    rw [H.turn_tube _ _ (by simpa [abs_of_pos h0] using hw)]
    simp [abs_of_pos h0]

end Curves

/-- The lines of the strips are on the page of angle `π` and the binding. -/
theorem strip_mem_page (hF : IsStripSystem ρ T δ F) {i : Fin d} {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    F i p ∈ ⋃ i, range (L i) ∨ (ρ (F i p) = -1 ∧ F i p ∉ ⋃ i, range (L i)) ∧ p.1 ∈ Ioo 0 1 := by
  have hδ := hF.pos
  rcases hp.1.1.eq_or_lt with h0 | h0
  · obtain ⟨j, t, m, k, -, -, -, he⟩ := hF.exists_end_zero i
    refine Or.inl (mem_iUnion.2 ⟨j, t - m * p.2, ?_⟩)
    rw [← T.core, show p = (0, p.2) from Prod.ext h0.symm rfl, he 0 ⟨le_rfl, hδ.le⟩ _ hp.2]
    simp
  rcases hp.1.2.eq_or_lt with h1 | h1
  · obtain ⟨j, t, m, k, -, -, -, he⟩ := hF.exists_end_one i
    refine Or.inl (mem_iUnion.2 ⟨j, t + m * p.2, ?_⟩)
    rw [← T.core, show p = (1, p.2) from Prod.ext h1 rfl, he 1 ⟨by linarith, le_rfl⟩ _ hp.2]
    simp
  · exact Or.inr ⟨hF.mem_page i p ⟨⟨h0, h1⟩, hp.2⟩, h0, h1⟩

variable [T2Space M] [ChartedSpace ℂ S]

/-- **The region of the basepoint is one-sided** at the points of the upper circles on the page of
angle `0`, if each component of the binding meets a line and the twist is more than a half turn. -/
theorem isOneSidedAt (H : IsTwistedDouble ρ T F g c h K θ a b)
    (hρ : ContinuousOn ρ (⋃ i, range (L i))ᶜ) (hF : IsStripSystem ρ T δ F) (hR : HasRays T F g c r)
    (hr1 : r ≤ 1) (hg : Continuous g) (hg1 : ∀ s, |g s| < 1) (hc : |c| < 1)
    (hh : Continuous h) (h0 : ∀ x, 0 ≤ h x) (hneg : ∀ x ≤ 0, h x = 0) (hπ : Real.pi < h r)
    (hL : ∀ j, ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, F i (s, c) ∈ range (L j)) {z : S} (hz : ρ (θ z) = -1)
    (hzZ : θ z ∉ thinSet F g c) {x : S} (hx1 : ρ (θ x) = 1) (hxL : θ x ∉ ⋃ i, range (L i))
    (hxb : x ∈ ⋃ i, b i) :
    IsOneSidedAt (⋃ k, b k) (connectedComponentIn ((⋃ k, a k) ∪ ⋃ k, b k)ᶜ z) x := by
  choose C hC hCn using exists_tubeChart (S := S) H.apply_tube H.isEmbedding H.range_eq
  have hpages := tube_mem_pages H.apply_tube
  have hinj := H.isEmbedding.injective
  set Z := thinSet F g c with hZdef
  have hZ : IsClosed Z := isClosed_thinSet hF.continuousOn hg hg1 hc
  have hN := fun j => isClosed_blocked (T := T) hZ hh h0 j
  have hr : 0 < r := by
    by_contra! h
    rw [hneg r h] at hπ
    exact hπ.not_gt Real.pi_pos
  -- the free points
  set W : Set S := {x | (θ x ∈ ⋃ i, range (L i) ∨ ρ (θ x) = -1) ∧ θ x ∉ Z} ∪
    ⋃ j, C j '' {w | w.im ∈ Ioo 0 r ∧ w ∉ blocked T Z h j} with hW
  have hW1 : ∀ j w, |w.im| < r → (C j w ∈ W ↔ w ∉ blocked T Z h j) := by
    intro j w hw
    obtain ⟨p0, p1, p2, p3⟩ := hpages j w.re w.im
    have him : ∀ {k v}, C k v = C j w → v.im = w.im ∧ (v ∈ blocked T Z h k ↔ w ∈ blocked T Z h j) :=
      fun {k v} e => by
        have e' := congrArg θ e
        rw [hC, hC] at e'
        exact ⟨Complex.ofReal_injective (T.injective e').2.1, mem_blocked_iff_of_apply_eq e'⟩
    constructor
    · rintro (⟨h1, h2⟩ | h2)
      · rw [hC] at h1 h2
        rcases lt_or_ge 0 w.im with h3 | h3
        · rw [p1 h3] at h1
          exact absurd (h1.resolve_right (by norm_num)) (p3 h3.ne')
        · rintro ⟨τ, hτ, h4⟩
          rw [hneg _ h3, abs_nonpos_iff] at hτ
          rw [hτ, add_zero, abs_of_nonpos h3, neg_neg] at h4
          exact h2 h4
      · obtain ⟨k, v, hv, e⟩ := mem_iUnion.1 h2
        exact fun h => hv.2 ((him e).2.2 h)
    · intro h1
      rcases lt_or_ge 0 w.im with h3 | h3
      · exact Or.inr (mem_iUnion.2 ⟨j, w, ⟨⟨h3, (le_abs_self _).trans_lt hw⟩, h1⟩, rfl⟩)
      · refine Or.inl ⟨?_, fun h4 => h1 ⟨0, ?_, ?_⟩⟩
        · rw [hC]
          exact h3.eq_or_lt.imp p0 p2
        · rw [abs_zero]
          exact h0 _
        · rwa [hC, ← neg_neg w.im, ← abs_of_nonpos h3, ← add_zero w.re] at h4
  have hLc : IsClosed (⋃ i, range (L i)) := L.isClosed_carrier
  have him : ∀ w : ℂ, |w.im| < r → ∀ᶠ v : ℂ in 𝓝 w, |v.im| < r := fun w hw =>
    (by fun_prop : Continuous fun v : ℂ => |v.im|).continuousAt.eventually_lt_const hw
  have htubeL : ∀ x, θ x ∈ ⋃ i, range (L i) → ∃ j w, |w.im| < r ∧ C j w = x := fun x hx => by
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 hx
    refine ⟨j, t, by simpa using hr, hinj ?_⟩
    rw [hC, ← ht, ← T.core]
    simp
  have hsign : ∀ x, θ x ∉ ⋃ i, range (L i) → ∀ᶠ y in 𝓝 x, θ y ∉ ⋃ i, range (L i) ∧
      ρ (θ y) = ρ (θ x) := fun x hx => by
    have hval : ∀ y, θ y ∉ ⋃ i, range (L i) → ρ (θ y) = 1 ∨ ρ (θ y) = -1 := fun y hy =>
      (H.range_eq.le (mem_range_self y)).resolve_left hy
    have h1 : ContinuousAt (ρ ∘ θ) x :=
      (hρ.continuousAt (hLc.isOpen_compl.mem_nhds hx)).comp H.isEmbedding.continuous.continuousAt
    filter_upwards [(hLc.isOpen_compl.preimage H.isEmbedding.continuous).mem_nhds hx,
      h1.eventually (Metric.ball_mem_nhds _ one_pos)] with y h2 h3
    refine ⟨h2, ?_⟩
    rcases hval x hx with h4 | h4 <;> rcases hval y h2 with h5 | h5 <;> rw [h4, h5] <;>
      simp only [comp_apply, h4, h5, dist_eq_norm] at h3 <;> norm_num at h3
  have hZW : ∀ x, θ x ∈ Z → x ∉ W := by
    rintro x hx (⟨-, h1⟩ | h1)
    · exact h1 hx
    · obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 h1
      obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 hx
      rw [hC] at he
      obtain ⟨-, p1, -, p3⟩ := hpages j w.re w.im
      rcases strip_mem_page hF (i := i)
        ⟨hp.1, Ioo_subset_Icc_self (uIcc_subset_heights hg1 hc _ hp.2)⟩ with h2 | ⟨h2, -⟩
      · exact p3 hw.1.1.ne' (he ▸ h2)
      · rw [he, p1 hw.1.1] at h2
        norm_num at h2
  have hWo : ∀ x ∈ W, W ∈ 𝓝 x := by
    intro x hx
    by_cases hxt : ∃ j w, |w.im| < r ∧ C j w = x
    · obtain ⟨j, w, hw, rfl⟩ := hxt
      rw [← hCn, mem_map]
      filter_upwards [(hN j).isOpen_compl.mem_nhds ((hW1 j w hw).1 hx), him w hw] with v h1 h2
      exact (hW1 j v h2).2 h1
    · rcases hx with ⟨h1 | h1, h2⟩ | h1
      · exact (hxt (htubeL x h1)).elim
      · filter_upwards [hsign x fun h => hxt (htubeL x h),
          (hZ.isOpen_compl.preimage H.isEmbedding.continuous).mem_nhds h2] with y h3 h4
        exact Or.inl ⟨Or.inr (h3.2.trans h1), h4⟩
      · obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 h1
        exact (hxt ⟨j, w, by rw [abs_of_pos hw.1.1]; exact hw.1.2, rfl⟩).elim
  have hbeyond : ∀ x, ρ (θ x) = 1 → θ x ∉ ⋃ i, range (L i) → (∀ j w, |w.im| < r → C j w ≠ x) →
      Wᶜ ∈ 𝓝 x := by
    intro x h1 h2 h3
    obtain ⟨s, hs, hsr⟩ : ∃ s < r, ∀ y ∈ Icc s r, Real.pi < h y := by
      obtain ⟨l, hl, hlr⟩ := exists_Ioc_subset_of_mem_nhds
        (hh.continuousAt.eventually_const_lt hπ) ⟨r - 1, by linarith⟩
      exact ⟨(l + r) / 2, by linarith [hl], fun y hy =>
        hlr ⟨by linarith [hy.1, hl], hy.2⟩⟩
    have h4 : θ x ∉ thickLink T s := fun h4 => by
      obtain ⟨j, ⟨t, v⟩, hv, he⟩ := mem_iUnion.1 h4
      have hv0 : v ≠ 0 := by
        rintro rfl
        rw [T.core] at he
        exact h2 (mem_iUnion.2 ⟨j, t, he⟩)
      have hvn : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv0)
      rw [← he, H.apply_tube _ _ _ hv0, div_eq_one_iff_eq hvn] at h1
      refine h3 j ⟨t, ‖v‖⟩ ?_ (hinj ?_)
      · rw [abs_norm]
        exact lt_of_le_of_lt hv hs
      · rw [hC, ← he]
        exact congrArg (fun v => T j (t, v)) h1.symm
    filter_upwards [hsign x h2, (isClosed_thickLink.isOpen_compl.preimage
      H.isEmbedding.continuous).mem_nhds h4] with y h5 h6 h7
    rcases h7 with ⟨h7 | h7, -⟩ | h7
    · exact h5.1 h7
    · rw [h5.2, h1] at h7
      norm_num at h7
    · obtain ⟨j, w, ⟨hw, hwN⟩, rfl⟩ := mem_iUnion.1 h7
      obtain ⟨i, u, hu, hiu⟩ := hL j
      have h8 : s < w.im := by
        by_contra! h8
        refine h6 ?_
        rw [hC, apply_mem_thickLink, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw.1]
        exact h8
      exact hwN (hR.mem_blocked hg1 hc hu hiu (by rw [abs_of_pos hw.1]; exact hw.2.le)
        (hsr _ ⟨h8.le, hw.2.le⟩).le)
  have hWc : ∀ x ∉ (⋃ k, a k) ∪ ⋃ k, b k, x ∉ W → Wᶜ ∈ 𝓝 x := by
    intro x hx hxW
    by_cases hxt : ∃ j w, |w.im| < r ∧ C j w = x
    · obtain ⟨j, w, hw, rfl⟩ := hxt
      rw [← hCn, mem_map]
      filter_upwards [him w hw, hR.blocked_mem_nhds hg hg1 hc hh h0
        (not_not.1 fun h => hxW ((hW1 j w hw).2 h)) hw
        (fun h => hx (Or.inr (mem_iUnion.2 ((mem_iUnion.1 h).imp fun i hi =>
          H.mem_upper hneg (hC j w) (hw.le.trans hr1) hi))))
        fun h => hx (Or.inl (mem_iUnion.2 ((mem_iUnion.1 h).imp fun i hi =>
          H.mem_lower hneg (hC j w) (hw.le.trans hr1) hi)))] with v h1 h2 h3
      exact (hW1 j v h1).1 h3 h2
    have hxL : θ x ∉ ⋃ i, range (L i) := fun h => hxt (htubeL x h)
    rcases (H.range_eq.le (mem_range_self x)).resolve_left hxL with h1 | h1
    · exact hbeyond x h1 hxL fun j w hw e => hxt ⟨j, w, hw, e⟩
    -- the open triangles
    have hxZ : θ x ∈ Z := by
      by_contra h2
      exact hxW (Or.inl ⟨Or.inr h1, h2⟩)
    obtain ⟨i, ⟨s, u⟩, ⟨hs, hu⟩, he⟩ := mem_iUnion.1 hxZ
    have hu1 := uIcc_subset_heights hg1 hc _ hu
    have hs1 : s ∈ Ioo (0 : ℝ) 1 := ((strip_mem_page hF (i := i) (p := (s, u))
      ⟨hs, Ioo_subset_Icc_self hu1⟩).resolve_left (he ▸ hxL)).2
    have hug : u ≠ g s := fun h => hx (Or.inl (mem_iUnion.2 ⟨i, (H.lower i x).2
      (Or.inl ⟨s, hs, by rw [← he, h]⟩)⟩))
    have huc : u ≠ c := fun h => hx (Or.inr (mem_iUnion.2 ⟨i, (H.upper i x).2
      (Or.inl ⟨s, hs, by rw [← he, h]⟩)⟩))
    have : Nonempty S := ⟨x⟩
    have hmaps : MapsTo (F i) (Icc 0 1 ×ˢ Icc (-1) 1) (range θ) := fun p hp => by
      rw [H.range_eq]
      exact (strip_mem_page hF hp).imp id fun h => Or.inr h.1.1
    have hG := fun z hz => comp_stripMap hmaps (z := z) hz
    have hO : IsOpen (openStrip ∩ {w | min (g w.re) c < w.im ∧ w.im < max (g w.re) c}) :=
      isOpen_openStrip.inter ((isOpen_lt (by fun_prop) Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im (by fun_prop)))
    have hsub := inter_subset_left.trans (openStrip_subset_closedStrip) (a :=
      openStrip ∩ {w | min (g w.re) c < w.im ∧ w.im < max (g w.re) c})
    have hmem : (⟨s, u⟩ : ℂ) ∈
        openStrip ∩ {w | min (g w.re) c < w.im ∧ w.im < max (g w.re) c} := by
      refine ⟨⟨hs1, hu1⟩, lt_of_le_of_ne hu.1 fun h => ?_, lt_of_le_of_ne hu.2 fun h => ?_⟩
      · exact (min_choice (g s) c).elim (fun h' => hug (h.symm.trans h')) fun h' =>
          huc (h.symm.trans h')
      · exact (max_choice (g s) c).elim (fun h' => hug (h.trans h')) fun h' => huc (h.trans h')
    refine mem_of_superset ((isOpen_image_plane hO ((continuousOn_stripMap H.isEmbedding hmaps
      (hF.continuousOn i)).mono hsub) ((injOn_stripMap hmaps (hF.injOn i)).mono hsub)).mem_nhds
        ⟨_, hmem, hinj ((hG _ (hsub hmem)).trans he)⟩) ?_
    rintro _ ⟨w, hw, rfl⟩
    refine hZW _ (mem_iUnion.2 ⟨i, (w.re, w.im), ⟨Ioo_subset_Icc_self hw.1.1, hw.2.1.le, hw.2.2.le⟩,
      (hG w (hsub hw)).symm⟩)
  have hRW : connectedComponentIn ((⋃ k, a k) ∪ ⋃ k, b k)ᶜ z ⊆ W := by
    by_cases hzc : z ∈ ((⋃ k, a k) ∪ ⋃ k, b k)ᶜ
    · refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
        (isOpen_iff_mem_nhds.2 hWo) (isOpen_interior (s := Wᶜ)) (disjoint_left.2 fun x hx hx' =>
          interior_subset hx' hx) (fun x hx => ?_)
        ⟨z, mem_connectedComponentIn hzc, Or.inl ⟨Or.inr hz, hzZ⟩⟩
      by_cases hxW : x ∈ W
      · exact Or.inl hxW
      · exact Or.inr (mem_interior_iff_mem_nhds.2
          (hWc x (connectedComponentIn_subset _ _ hx) hxW))
    · rw [connectedComponentIn_eq_empty hzc]
      exact empty_subset _
  intro U hU
  by_cases hxt : ∃ j w, |w.im| < r ∧ C j w = x
  swap
  · refine ⟨∅, empty_subset _, isPreconnected_empty, disjoint_bot_left, ?_⟩
    filter_upwards [hbeyond x hx1 hxL fun j w hw e => hxt ⟨j, w, hw, e⟩] with y h1 h2
    exact h1 (hRW h2)
  -- the triangle at a crossing
  obtain ⟨j, w, hw, rfl⟩ := hxt
  have hup : ∀ v : ℂ, 0 < v.im → |v.im| < r → C j v ∈ ⋃ i, b i →
      T j (v.re + h v.im, ((-|v.im| : ℝ) : ℂ)) ∈ ⋃ i, (fun s => F i (s, c)) '' Icc 0 1 := by
    intro v hv hvr hvb
    obtain ⟨-, p1, -, p3⟩ := hpages j v.re v.im
    obtain ⟨i, hi⟩ := mem_iUnion.1 hvb
    rw [H.upper, hC] at hi
    rcases hi with ⟨s, hs, he⟩ | hi
    · rcases strip_mem_page hF (i := i) (p := (s, c)) ⟨hs, abs_le.1 hc.le⟩ with h1 | h1
      · exact absurd (he ▸ h1) (p3 hv.ne')
      · have h2 : ρ (F i (s, c)) = 1 := (congrArg ρ he).trans (p1 hv)
        rw [h2] at h1
        norm_num at h1
    · rw [abs_of_pos hv] at hvr ⊢
      have hn : ‖(v.im : ℂ)‖ = v.im := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv]
      rw [mem_preimage, H.turn_tube _ _ (hn.le.trans (hvr.le.trans hr1))] at hi
      refine mem_iUnion.2 ⟨i, ?_⟩
      simpa only [hn, Complex.ofReal_neg] using hi
  have hw0 : 0 < w.im := by
    obtain ⟨p0, -, p2, -⟩ := hpages j w.re w.im
    rw [hC] at hx1 hxL
    by_contra! h1
    rcases h1.eq_or_lt with h1 | h1
    · exact hxL (p0 h1)
    · rw [p2 h1] at hx1
      norm_num at hx1
  obtain ⟨hside, η, hη, hfree⟩ := hR.exists_side hF hg hg1 hc hh h0 hw (hup w hw0 hw hxb)
  set t := w.re + h w.im with ht
  let Φ : ℝ × ℝ → ℂ := fun p => ((p.1 - h p.2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I
  have hΦ : Continuous Φ := by fun_prop
  have hΦre : ∀ p, (Φ p).re = p.1 - h p.2 := fun p => by simp [Φ]
  have hΦim : ∀ p, (Φ p).im = p.2 := fun p => by simp [Φ]
  have hΦv : ∀ v : ℂ, Φ (v.re + h v.im, v.im) = v := fun v =>
    Complex.ext (by rw [hΦre, add_sub_cancel_right]) (hΦim _)
  have hgood : ∀ᶠ p in 𝓝 (t, w.im), C j (Φ p) ∈ U ∧ 0 < (Φ p).im ∧ |(Φ p).im| < r := by
    have hU' : ∀ᶠ v in 𝓝 w, C j v ∈ U := by
      rw [← eventually_map (m := C j), hCn]
      exact hU
    exact (hΦ.tendsto' (t, w.im) w (hΦv w)).eventually
      (hU'.and ((Complex.continuous_im.continuousAt.eventually_const_lt hw0).and (him w hw)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  have hε' : 0 < min ε η := lt_min hε hη
  have hbox : ∀ p ∈ Ioo (t - min ε η) t ×ˢ Ioo (w.im - min ε η) (w.im + min ε η),
      C j (Φ p) ∈ U ∧ 0 < (Φ p).im ∧ |(Φ p).im| < r := fun p hp => by
    refine hball p (Metric.mem_ball.2 (max_lt ?_ ?_)) <;> rw [Real.dist_eq, abs_lt]
    · constructor <;> linarith [hp.1.1, hp.1.2, min_le_left ε η]
    · constructor <;> linarith [hp.2.1, hp.2.2, min_le_left ε η]
  have hCc : Continuous (C j) := continuous_iff_continuousAt.2 fun w => (hCn j w).le
  refine ⟨C j '' (Φ '' (Ioo (t - min ε η) t ×ˢ Ioo (w.im - min ε η) (w.im + min ε η))), ?_,
    ((isPreconnected_Ioo.prod isPreconnected_Ioo).image Φ hΦ.continuousOn).image _ hCc.continuousOn,
    disjoint_left.2 ?_, ?_⟩
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact (hbox p hp).1
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hpb
    obtain ⟨-, h1, h2⟩ := hbox p hp
    have h3 := hup _ h1 h2 hpb
    rw [hΦre, hΦim, sub_add_cancel] at h3
    rw [hΦim] at h1 h2
    exact hfree |p.2| ⟨abs_nonneg _, h2.le⟩ p.1 ⟨by linarith [hp.1.1, min_le_right ε η], hp.1.2⟩ h3
  · rw [← hCn, eventually_map]
    have h1 : ∀ᶠ v : ℂ in 𝓝 w, t - min ε η < v.re + h v.im :=
      (by fun_prop : Continuous fun v : ℂ => v.re + h v.im).continuousAt.eventually_const_lt
        (by linarith)
    have h2 : ∀ᶠ v : ℂ in 𝓝 w, v.im ∈ Ioo (w.im - min ε η) (w.im + min ε η) :=
      Complex.continuous_im.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [hside, h1, h2, him w hw] with v h3 h4 h5 h6 h7
    exact ⟨v, ⟨_, ⟨⟨h4, h3 ((hW1 j v h6).1 (hRW h7))⟩, h5⟩, hΦv v⟩, rfl⟩

end IsTwistedDouble

end FurtherProofs.ContactClass

end
