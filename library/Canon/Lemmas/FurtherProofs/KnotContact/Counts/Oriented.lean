/-
Spaces of maps of the half plane with slices are oriented by a rule for the velocities.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.OrientedEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Coordinate
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.MapTopology

/-!
# Orientations of spaces of maps

The classes of a space of maps with slices form a one-manifold: the times on an arc that crosses the
symmetries are a coordinate.  A rule that gives a sign to the velocities orients it, since two arcs
through one class are compared by the coordinate of a third.

## Main definitions

* `KnotContact.directedCharts`: the coordinates that increase along arcs with positive direction.

## Main results

* `KnotContact.HasSlices.isOpenQuotientMap_mk`: the map to the classes is open.
* `KnotContact.exists_isOrientingFamily`: the orientation of the classes.
-/

open Set Filter Topology UpperHalfPlane FloerAnalysis.GLUB
open scoped MatrixGroups

noncomputable section

namespace KnotContact

variable {S : Subgroup ℝˣ} {A : Set HalfMap} {κ : HalfMap → (ℍ → Phase) → ℤ} {u : HalfMap}
  {t₀ : ℝ}

/-- The map to the classes is open on a space with slices. -/
theorem HasSlices.isOpenQuotientMap_mk (hA : HasSlices S A) :
    IsOpenQuotientMap (MapModuli.mk S : A → MapModuli S A) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun U hU => ?_⟩
  have h : MapModuli.mk S ⁻¹' (MapModuli.mk S '' U) = ⋃ (g : SL(2, ℝ)) (c : ℝˣ) (hc : c ∈ S)
      (hg : g 1 0 = 0),
      (fun v : A => (⟨HalfMap.move g c v, hA.move_mem g c hc hg v v.2⟩ : A)) ⁻¹' U := by
    ext v
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨u, hu, huv⟩
      obtain ⟨g, c, hc, h⟩ := MapModuli.mk_eq_mk.1 huv.symm
      exact ⟨g, c, hc, hA.apply_eq_zero g c hc v v.2 (h ▸ u.2), by simpa only [h] using hu⟩
    · rintro ⟨g, c, hc, hg, hu⟩
      exact ⟨_, hu, (MapModuli.mk_eq_mk.2 ⟨g, c, hc, rfl⟩).symm⟩
  refine isOpen_coinduced.2 ?_
  change IsOpen (MapModuli.mk S ⁻¹' (MapModuli.mk S '' U))
  rw [h]
  exact isOpen_iUnion fun g => isOpen_iUnion fun c => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    hU.preimage (((HalfMap.continuous_move g c).comp continuous_subtype_val).subtype_mk _)

/-- A path of maps and its path of classes. -/
theorem continuousAt_of_eventually_mk {v : ℝ → HalfMap} {e : ℝ → MapModuli S A}
    (hv : ContinuousAt v t₀) (he : ∀ᶠ t in 𝓝 t₀, ∃ h : v t ∈ A, e t = MapModuli.mk S ⟨v t, h⟩) :
    ContinuousAt e t₀ := by
  obtain ⟨h₀, he₀⟩ := he.self_of_nhds
  intro O hO
  rw [he₀] at hO
  have h1 : Continuous (MapModuli.mk S : A → MapModuli S A) := continuous_quotient_mk'
  obtain ⟨N, hN, hNO⟩ := (mem_nhds_induced _ _ _).1 (h1.continuousAt hO)
  change ∀ᶠ t in 𝓝 t₀, e t ∈ O
  filter_upwards [he, hv.eventually hN] with t ⟨h, ht⟩ htN
  rw [ht]
  exact hNO htN

/-- Symmetries carry smooth arcs to smooth arcs. -/
theorem IsSmoothArcAt.move {v : ℝ → HalfMap} (hv : IsSmoothArcAt v t₀) {g : SL(2, ℝ)}
    (hg : g 1 0 = 0) (c : ℝ) : IsSmoothArcAt (fun t => HalfMap.move g c (v t)) t₀ := by
  obtain ⟨U, hU, hsm⟩ := hv
  refine ⟨U, hU, ?_⟩
  have h1 : ContDiff ℝ 1 fun q : ℝ × ℂ =>
      (q.1, ((g • I : ℍ) : ℂ).im * q.2 + ((g • I : ℍ) : ℂ).re) := by fun_prop
  have h2 : ContDiffOn ℝ 1 (fun q : ℝ × ℂ => (v q.1).toComplex
      (((g • I : ℍ) : ℂ).im * q.2 + ((g • I : ℍ) : ℂ).re)) (U ×ˢ {w | 0 < w.im}) :=
    hsm.comp h1.contDiffOn fun q hq => ⟨hq.1, by
      have := mul_pos (g • I : ℍ).im_pos hq.2
      simpa using this⟩
  refine (h2.fst.prodMk (h2.snd.const_smul c)).congr fun q hq => ?_
  let z : ℍ := ⟨q.2, hq.2⟩
  have h3 : (v q.1).toComplex (((g • I : ℍ) : ℂ).im * q.2 + ((g • I : ℍ) : ℂ).re) =
      v q.1 (g • z) := by
    rw [← HalfMap.toComplex_coe, coe_smul_of_apply_eq_zero hg z]
  rw [h3]
  exact HalfMap.toComplex_coe _ z

/-- Symmetries carry velocities to velocities. -/
theorem arcVelocity_move {v : ℝ → HalfMap} (hv : IsSmoothArcAt v t₀) (g : SL(2, ℝ)) (c : ℝ) :
    arcVelocity (fun t => HalfMap.move g c (v t)) t₀ = fun z =>
      ((arcVelocity v t₀ (g • z)).1, c • (arcVelocity v t₀ (g • z)).2) :=
  funext fun z => by
    exact ((((ContinuousLinearMap.fst ℝ Space Space).prod
      (c • ContinuousLinearMap.snd ℝ Space Space)).hasFDerivAt.comp_hasDerivAt t₀
        (hv.hasStrictDerivAt (g • z)).hasDerivAt)).deriv

/-- A function with positive strict derivative increases near the point. -/
theorem eventually_lt_of_hasStrictDerivAt {f : ℝ → ℝ} {r : ℝ} (h : HasStrictDerivAt f r t₀)
    (hr : 0 < r) : ∀ᶠ p in 𝓝 t₀ ×ˢ 𝓝 t₀, p.1 < p.2 → f p.1 < f p.2 := by
  rw [← nhds_prod_eq]
  filter_upwards [h.isLittleO.def (half_pos hr)] with p hp hlt
  have h1 : |f p.1 - f p.2 - (p.1 - p.2) * r| ≤ r / 2 * |p.1 - p.2| := hp
  rw [abs_sub_comm p.1, abs_of_pos (sub_pos.2 hlt)] at h1
  nlinarith [(abs_le.1 h1).2, mul_pos hr (sub_pos.2 hlt)]

/-- The velocities of the symmetries are linear in the parameters. -/
theorem HalfMap.symmetryField_neg (u : HalfMap) (a b c : ℝ) :
    u.symmetryField (-a) (-b) (-c) = -u.symmetryField a b c :=
  funext fun z => by
    have h : ((-a : ℝ) : ℂ) * z + ((-b : ℝ) : ℂ) = -(a * z + b) := by push_cast; ring
    rw [Pi.neg_apply, HalfMap.symmetryField, HalfMap.symmetryField, h, map_neg, neg_add,
      _root_.neg_smul]
    exact congrArg _ (Prod.ext neg_zero.symm rfl)

/-- A function near the map `u` that depends on the class alone and increases along arcs with
positive direction. -/
theorem HasSlices.exists_height (hS : S = ⊥ ∨ S = Units.posSubgroup ℝ) (hA : HasSlices S A)
    (hκ : IsDirection S A κ) (hu : u ∈ A) : ∃ T : HalfMap → ℝ,
      (∀ᶠ x in 𝓝[A] u ×ˢ 𝓝[A] u, HalfMap.IsMoved S x.1 x.2 → T x.1 = T x.2) ∧
        ∀ (v : ℝ → HalfMap) (t₀ : ℝ), v t₀ = u → IsSmoothArcAt v t₀ → (∀ᶠ t in 𝓝 t₀, v t ∈ A) →
          κ u (arcVelocity v t₀) ≠ 0 → ∀ᶠ p in 𝓝 t₀ ×ˢ 𝓝 t₀, p.1 < p.2 →
            (κ u (arcVelocity v t₀) : ℝ) * T (v p.1) < κ u (arcVelocity v t₀) * T (v p.2) := by
  obtain ⟨γ, T, rfl, hγA, hγ, hcross, -, -, -, hmm, hder⟩ := hA.exists_coordinate hS hu
  have h0 := (hκ.eq_one_or γ 0 hγ hγA hcross).1
  refine ⟨fun v => κ (γ 0) (arcVelocity γ 0) * T v, hmm.mono fun x hx h => congrArg _ (hx h),
    fun v t₀ hv hsm hvA hne => ?_⟩
  obtain ⟨r, a, b, c, hc, hr, hV⟩ := hder v t₀ hv hsm hvA
  have h1 : (κ (γ 0) (arcVelocity γ 0) : ℝ) * κ (γ 0) (arcVelocity γ 0) = 1 := by
    rcases h0 with h | h <;> simp [h]
  have hpos : 0 < (κ (γ 0) (arcVelocity v t₀) * κ (γ 0) (arcVelocity γ 0) : ℝ) * r := by
    rcases lt_trichotomy r 0 with hr0 | rfl | hr0
    · have h2 : arcVelocity v t₀ =
          -((-r) • arcVelocity γ 0 + (γ 0).symmetryField (-a) (-b) (-c)) := by
        rw [hV, HalfMap.symmetryField_neg, _root_.neg_smul, ← neg_add, neg_neg]
      rw [h2, hκ.neg _ hu, hκ.smul_add _ hu _ (-r) (neg_pos.2 hr0) _ _ _ fun h => by simp [hc h]]
      push_cast
      rw [neg_mul, h1]
      linarith
    · have h2 := hκ.neg _ hu 0
      have h3 := hκ.smul_add _ hu 0 1 one_pos a b c hc
      rw [neg_zero] at h2
      rw [smul_zero, ← zero_smul ℝ (arcVelocity γ 0), ← hV, zero_smul] at h3
      omega
    · rw [hV, hκ.smul_add _ hu _ _ hr0 _ _ _ hc, h1, one_mul]
      exact hr0
  refine (eventually_lt_of_hasStrictDerivAt (hr.const_mul _) hpos).mono fun p hp hlt => ?_
  simpa only [mul_assoc] using hp hlt

/-- The times on an arc as a chart of the classes. -/
theorem HasSlices.exists_chart (hS : S = ⊥ ∨ S = Units.posSubgroup ℝ) (hA : HasSlices S A)
    (hu : u ∈ A) : ∃ (γ : ℝ → HalfMap) (Φ : OpenPartialHomeomorph ℝ (MapModuli S A)), γ 0 = u ∧
      IsCrossing S u (arcVelocity γ 0) ∧ 0 ∈ Φ.source ∧
        ∀ t ∈ Φ.source, IsSmoothArcAt γ t ∧ ∃ h : γ t ∈ A, Φ t = MapModuli.mk S ⟨γ t, h⟩ := by
  obtain ⟨γ, T, rfl, hγA, hγ, hcross, hTγ, hT, hmov, hmm, -⟩ := hA.exists_coordinate hS hu
  obtain ⟨N, hN, hNo, huN⟩ := eventually_nhds_iff.1 (hT.and (eventually_nhdsWithin_iff.1 hmov))
  have hγ' : Tendsto γ (𝓝 0) (𝓝[A] (γ 0)) := tendsto_nhdsWithin_iff.2 ⟨hγ.continuousAt, hγA⟩
  obtain ⟨I₁, hI₁, hinj⟩ := eventually_prod_self_iff'.1 ((hγ'.prodMap hγ').eventually hmm)
  obtain ⟨I, hI, hIo, h0⟩ := eventually_nhds_iff.1 (hγA.and (hγ.eventually.and (hTγ.and
    ((hγ.continuousAt.eventually_mem (hNo.mem_nhds huN)).and hI₁))))
  classical
  let e (t : ℝ) : MapModuli S A :=
    if h : γ t ∈ A then MapModuli.mk S ⟨γ t, h⟩ else MapModuli.mk S ⟨γ 0, hu⟩
  have he (t : ℝ) (ht : t ∈ I) : ∃ h : γ t ∈ A, e t = MapModuli.mk S ⟨γ t, h⟩ :=
    ⟨(hI t ht).1, dif_pos (hI t ht).1⟩
  have h1 : InjOn e I := fun t ht s hs hts => by
    obtain ⟨h2, h3⟩ := he t ht
    obtain ⟨h4, h5⟩ := he s hs
    rw [h3, h5] at hts
    have h6 := hinj t (hI t ht).2.2.2.2 s (hI s hs).2.2.2.2 (MapModuli.mk_eq_mk.1 hts)
    exact (hI t ht).2.2.1.symm.trans (h6.trans (hI s hs).2.2.1)
  have h2 : ContinuousOn e I := fun t ht => (continuousAt_of_eventually_mk
    (hI t ht).2.1.continuousAt (eventually_of_mem (hIo.mem_nhds ht) he)).continuousWithinAt
  have h3 (J : Set ℝ) (hJ : IsOpen J) (hJI : J ⊆ I) : IsOpen (e '' J) := by
    have h4 : e '' J = MapModuli.mk S '' ((↑) ⁻¹' (N ∩ T ⁻¹' J) : Set A) := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨h5, h6⟩ := he t (hJI ht)
        exact ⟨⟨γ t, h5⟩, ⟨(hI t (hJI ht)).2.2.2.1, by
          rw [mem_preimage, (hI t (hJI ht)).2.2.1]
          exact ht⟩, h6.symm⟩
      · rintro ⟨v, ⟨hv, hvJ⟩, rfl⟩
        obtain ⟨h5, h6⟩ := he _ (hJI hvJ)
        exact ⟨_, hvJ, h6.trans (MapModuli.mk_eq_mk.2 ((hN v hv).2 v.2))⟩
    rw [h4]
    refine hA.isOpenQuotientMap_mk.isOpenMap _ (IsOpen.preimage continuous_subtype_val ?_)
    exact ContinuousOn.isOpen_inter_preimage (fun v hv => (hN v hv).1.continuousWithinAt) hNo hJ
  have h4 : IsOpenMap (I.domRestrict e) := fun J hJ => by
    have h5 := h3 _ (hIo.isOpenMap_subtype_val J hJ) (Subtype.coe_image_subset I J)
    rwa [image_image] at h5
  exact ⟨γ, .ofContinuousOpenRestrict (h1.toPartialEquiv e I) h2 h4 hIo, rfl, hcross, h0,
    fun t ht => ⟨(hI t ht).2.1, he t ht⟩⟩

/-- The coordinates on classes that increase along arcs with positive direction. -/
def directedCharts (S : Subgroup ℝˣ) (A : Set HalfMap) (κ : HalfMap → (ℍ → Phase) → ℤ) :
    Set (Set (MapModuli S A) × (MapModuli S A → ℝ)) :=
  {c | IsOpen c.1 ∧ ContinuousOn c.2 c.1 ∧ InjOn c.2 c.1 ∧
    ∀ (v : ℝ → HalfMap) (e : ℝ → MapModuli S A) (t₀ : ℝ), IsSmoothArcAt v t₀ →
      (∀ᶠ t in 𝓝 t₀, ∃ h : v t ∈ A, e t = MapModuli.mk S ⟨v t, h⟩) →
        IsCrossing S (v t₀) (arcVelocity v t₀) → e t₀ ∈ c.1 →
          ∃ δ > 0, StrictMonoOn (fun s => (κ (v t₀) (arcVelocity v t₀) : ℝ) * c.2 (e s))
            (Ioo (t₀ - δ) (t₀ + δ))}

/-- The coordinates that increase along arcs with positive direction cover. -/
theorem HasSlices.exists_mem_directedCharts (hS : S = ⊥ ∨ S = Units.posSubgroup ℝ)
    (hA : HasSlices S A) (hκ : IsDirection S A κ) (p : MapModuli S A) :
    ∃ c ∈ directedCharts S A κ, p ∈ c.1 := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := hA.isOpenQuotientMap_mk.surjective p
  obtain ⟨γ, Φ, rfl, hcross, h0, hΦ⟩ := hA.exists_chart hS hu
  have hγA (s : ℝ) (hs : s ∈ Φ.source) : ∀ᶠ t in 𝓝 s, γ t ∈ A :=
    eventually_of_mem (Φ.open_source.mem_nhds hs) fun t ht => (hΦ t ht).2.1
  obtain ⟨hk, hconst⟩ := hκ.eq_one_or γ 0 (hΦ 0 h0).1 (hγA 0 h0) hcross
  obtain ⟨O, hO, hOo, h0O⟩ := eventually_nhds_iff.1 hconst
  have hΦ0 : MapModuli.mk S ⟨γ 0, hu⟩ = Φ 0 := (hΦ 0 h0).2.2.symm
  refine ⟨(Φ.target ∩ Φ.symm ⁻¹' O, fun y => κ (γ 0) (arcVelocity γ 0) * Φ.symm y),
    ⟨Φ.symm.isOpen_inter_preimage hOo,
      continuousOn_const.mul (Φ.continuousOn_symm.mono inter_subset_left), ?_,
      fun v e t₀ hv he hcr ht₀ => ?_⟩, ?_⟩
  · exact fun x hx y hy h => Φ.symm.injOn hx.1 hy.1 (mul_left_cancel₀ (by
      rcases hk with h | h <;> simp [h]) h)
  · have hmk (t : ℝ) (ht : e t ∈ Φ.target) (h : ∃ h : v t ∈ A, e t = MapModuli.mk S ⟨v t, h⟩) :
        HalfMap.IsMoved S (v t) (γ (Φ.symm (e t))) := by
      obtain ⟨_, h1⟩ := h
      obtain ⟨_, h2⟩ := (hΦ _ (Φ.map_target ht)).2
      exact MapModuli.mk_eq_mk.1 (h1.symm.trans ((Φ.right_inv ht).symm.trans h2))
    have hs₀ := Φ.map_target ht₀.1
    obtain ⟨hγs, hγs', -⟩ := hΦ _ hs₀
    obtain ⟨g, c, hc, hgc⟩ := hmk _ ht₀.1 he.self_of_nhds
    have hv₀ := he.self_of_nhds.1
    have hg := hA.apply_eq_zero g c hc _ hv₀ (hgc ▸ hγs')
    have hε := (hκ.eq_one_or v t₀ hv (he.mono fun t ht => ht.1) hcr).1
    have hmove := hκ.move _ hv₀ (arcVelocity v t₀) g c hc (hgc ▸ hγs')
    rw [← arcVelocity_move hv, hgc] at hmove
    have hks := hO _ ht₀.2
    have hvA : ∀ᶠ t in 𝓝 t₀, HalfMap.move g c (v t) ∈ A :=
      he.mono fun t ht => hA.move_mem g c hc hg _ ht.1
    -- a common height of the two arcs
    obtain ⟨T, hT, hTarc⟩ := hA.exists_height hS hκ hγs'
    have h1 := hTarc _ t₀ hgc (hv.move hg c) hvA (by rw [hmove]; omega)
    have h2 := hTarc γ _ rfl hγs (hγA _ hs₀) (by rw [hks]; omega)
    rw [hmove] at h1
    rw [hks] at h2
    have hec := continuousAt_of_eventually_mk hv.continuousAt he
    have hs : Tendsto (fun t => Φ.symm (e t)) (𝓝 t₀) (𝓝 (Φ.symm (e t₀))) :=
      (Φ.continuousAt_symm ht₀.1).tendsto.comp hec
    have h3 : ∀ᶠ t in 𝓝 t₀, T (HalfMap.move g c (v t)) = T (γ (Φ.symm (e t))) := by
      have h4 : Tendsto (fun t => HalfMap.move g c (v t)) (𝓝 t₀) (𝓝[A] (γ (Φ.symm (e t₀)))) :=
        tendsto_nhdsWithin_iff.2 ⟨hgc ▸ (hv.move hg c).continuousAt, hvA⟩
      have h5 : Tendsto (fun t => γ (Φ.symm (e t))) (𝓝 t₀) (𝓝[A] (γ (Φ.symm (e t₀)))) :=
        tendsto_nhdsWithin_iff.2 ⟨hγs.continuousAt.tendsto.comp hs, hs.eventually (hγA _ hs₀)⟩
      filter_upwards [(h4.prodMk h5).eventually hT, he,
        hec.eventually_mem (Φ.open_target.mem_nhds ht₀.1)] with t h6 h7 h8
      exact h6 ((HalfMap.isMoved_equivalence S).trans
        ((HalfMap.isMoved_equivalence S).symm ⟨g, c, hc, rfl⟩) (hmk t h8 h7))
    obtain ⟨N, hN, h4⟩ := eventually_prod_self_iff'.1 (h1.and
      (((hs.prodMap hs).eventually h2).and ((((hs.comp tendsto_snd).prodMk
        (hs.comp tendsto_fst)).eventually h2).and ((h3.prod_inl _).and (h3.prod_inr _)))))
    obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1 hN
    rw [Real.ball_eq_Ioo] at hδN
    refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
    obtain ⟨h5, h6, h7, h8, h9⟩ := h4 x (hδN hx) y (hδN hy)
    have h10 := h5 hxy
    simp only [Prod.map_apply, Function.comp_apply] at h6 h7 h8 h9 h10
    rw [h8, h9] at h10
    rcases lt_trichotomy (Φ.symm (e x)) (Φ.symm (e y)) with h | h | h
    · have h11 := h6 h
      rcases hk with hk | hk <;> rcases hε with hε | hε <;> simp only [hk, hε] at h10 h11 ⊢ <;>
        push_cast at h10 h11 ⊢ <;> linarith
    · rw [h] at h10
      exact absurd h10 (lt_irrefl _)
    · have h11 := h7 h
      rcases hk with hk | hk <;> rcases hε with hε | hε <;> simp only [hk, hε] at h10 h11 ⊢ <;>
        push_cast at h10 h11 ⊢ <;> linarith
  · rw [hΦ0]
    exact ⟨Φ.map_source h0, by rwa [mem_preimage, Φ.left_inv h0]⟩

/-- **Orientation of the classes.** If the maps in `A` have slices, their classes form a
one-manifold; a rule for the directions of velocities orients it, and a smooth arc that crosses the
symmetries is directed as the rule says. -/
theorem exists_isOrientingFamily (hS : S = ⊥ ∨ S = Units.posSubgroup ℝ) (hA : HasSlices S A)
    {κ : HalfMap → (ℍ → Phase) → ℤ} (hκ : IsDirection S A κ) :
    (∀ m : MapModuli S A, ∃ Φ : OpenPartialHomeomorph (MapModuli S A) ℝ, m ∈ Φ.source) ∧
      ∃ C : Set (Set (MapModuli S A) × (MapModuli S A → ℝ)), IsOrientingFamily C ∧
        ∀ (γ : ℝ → HalfMap) (e : ℝ → MapModuli S A) (t₀ : ℝ), IsSmoothArcAt γ t₀ →
          (∀ᶠ t in 𝓝 t₀, ∃ h : γ t ∈ A, e t = MapModuli.mk S ⟨γ t, h⟩) →
            IsCrossing S (γ t₀) (arcVelocity γ t₀) →
              IsDirectedAt C e (κ (γ t₀) (arcVelocity γ t₀)) t₀ := by
  refine ⟨fun m => ?_, directedCharts S A κ, ⟨fun c hc => hc.1, fun c hc => hc.2.1,
    fun c hc => hc.2.2.1, hA.exists_mem_directedCharts hS hκ, fun c hc c' hc' p hp => ?_⟩,
    fun γ e t₀ hγ he hcr c hc ht₀ => hc.2.2.2 γ e t₀ hγ he hcr ht₀⟩
  · obtain ⟨⟨u, hu⟩, rfl⟩ := hA.isOpenQuotientMap_mk.surjective m
    obtain ⟨γ, Φ, rfl, -, h0, hΦ⟩ := hA.exists_chart hS hu
    exact ⟨Φ.symm, (hΦ 0 h0).2.2 ▸ Φ.map_source h0⟩
  · obtain ⟨⟨u, hu⟩, rfl⟩ := hA.isOpenQuotientMap_mk.surjective p
    obtain ⟨γ, Φ, rfl, hcross, h0, hΦ⟩ := hA.exists_chart hS hu
    obtain ⟨hγ, h1, h2⟩ := hΦ 0 h0
    have h3 : ∀ᶠ t in 𝓝 0, ∃ h : γ t ∈ A, Φ t = MapModuli.mk S ⟨γ t, h⟩ :=
      eventually_of_mem (Φ.open_source.mem_nhds h0) fun t ht => (hΦ t ht).2
    rw [← h2] at hp ⊢
    obtain ⟨δ, hδ, hm⟩ := hc.2.2.2 γ Φ 0 hγ h3 hcross hp.1
    obtain ⟨δ', hδ', hm'⟩ := hc'.2.2.2 γ Φ 0 hγ h3 hcross hp.2
    refine ⟨_, Φ.image_mem_nhds h0 (inter_mem (Ioo_mem_nhds (a := 0 - δ) (b := 0 + δ) (by simpa)
      (by simpa)) (Ioo_mem_nhds (a := 0 - δ') (b := 0 + δ') (by simpa) (by simpa))), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have h4 := (hm.lt_iff_lt hs.1 ht.1).trans (hm'.lt_iff_lt hs.2 ht.2).symm
    have h5 := (hm.lt_iff_lt ht.1 hs.1).trans (hm'.lt_iff_lt ht.2 hs.2).symm
    rcases (hκ.eq_one_or γ 0 hγ (h3.mono fun t ht => ht.1) hcross).1 with h | h
    · simpa [h] using h4
    · simpa [h] using h5

end KnotContact

end
