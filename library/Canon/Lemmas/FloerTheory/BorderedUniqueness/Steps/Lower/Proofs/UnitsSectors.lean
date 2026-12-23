/-
Lemmas only: the coefficients of a lift at a crossing of a graph with a core.
-/
import Canon.Lemmas.FloerAnalysis.ISO.LocalLift
import Canon.Lemmas.FloerAnalysis.ISO.Witness

/-!
# The four sectors at a crossing of a graph and a core

In coordinates about a crossing of a graph with a core the values of a periodic lift in two
opposite sectors have the sum of the values in the other two.  So if these values vanish above and
below and are non-negative between the graph and the core on both sides, the coefficients of the
graph and of the core are zero.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.coeff_eq_zero_of_sectors`: the coefficients.
-/

open Set Filter Topology Metric FloerAnalysis.Isotopy

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {S : Type*} [TopologicalSpace S] {ι : Type*} [Fintype ι] {g : ℝ × ℝ → S}

/-- A combination on a preconnected set off the cuts near a point of one of them is a continuous
function less an integer. -/
private theorem exists_sides_combo (F : CutFamily S ι) (n : ι → ℤ) {i : ι} {q : S}
    (hq : q ∈ F.curve i) :
    ∃ (U : Set S) (P : S → ℝ), IsOpen U ∧ q ∈ U ∧ ContinuousOn P U ∧
      ∀ T ⊆ U \ F.curve i, IsPreconnected T →
        ∃ k : ℤ, ∀ x ∈ T, F.combo n x = P x + k := by
  classical
  obtain ⟨U, Up, Um, f, hU, hqU, hUN, hUp, hUm, -, -, hd, hun, -, -, hf, hfp, hfm⟩ :=
    (F.isCut i).sides q hq _ (((Set.toFinite ({i}ᶜ : Set ι)).isClosed_biUnion
      fun j _ => (F.isCut j).isClosed).isOpen_compl.mem_nhds fun h => by
        obtain ⟨j, hj, hqj⟩ := mem_iUnion₂.1 h
        exact hj (F.eq_of_mem hqj hq))
  refine ⟨U, fun x => n i * f x + F.combo (Function.update n i 0) x, hU, hqU,
    (hf.const_mul _).add ?_, fun T hT hTc => ?_⟩
  · intro x hx
    refine (F.continuousAt_combo _ fun j hj => ?_).continuousWithinAt
    rcases eq_or_ne j i with rfl | hne
    · simp
    · exact absurd (mem_iUnion₂.2 ⟨j, hne, hj⟩) (hUN hx)
  · rcases hTc.subset_or_subset hUp hUm hd (hun ▸ hT) with h | h
    · exact ⟨-n i, fun x hx => by
        simp only [F.combo_eq_add n i x, hfp x (h hx)]; push_cast; ring⟩
    · exact ⟨0, fun x hx => by
        simp only [F.combo_eq_add n i x, hfm x ⟨(hT hx).1, fun h' => disjoint_left.1 hd h' (h hx)⟩]
        push_cast; ring⟩

/-- A strip between the bottom and a graph over an interval is preconnected. -/
private theorem isPreconnected_regionBetween {a b : ℝ} {lo hi : ℝ → ℝ}
    (hlo : ContinuousOn lo (Ioo a b)) (hhi : ContinuousOn hi (Ioo a b))
    (hlt : ∀ t ∈ Ioo a b, lo t < hi t) :
    IsPreconnected {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ lo p.1 < p.2 ∧ p.2 < hi p.1} := by
  have h : {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ lo p.1 < p.2 ∧ p.2 < hi p.1} =
      (fun p : ℝ × ℝ => (p.1, lo p.1 + p.2 * (hi p.1 - lo p.1))) ''
        (Ioo a b ×ˢ Ioo (0 : ℝ) 1) := by
    ext ⟨t, z⟩
    refine ⟨fun ⟨ht, h1, h2⟩ => ⟨(t, (z - lo t) / (hi t - lo t)), ⟨ht, ?_, ?_⟩, ?_⟩, ?_⟩
    · exact div_pos (sub_pos.2 h1) (sub_pos.2 (hlt t ht))
    · rw [div_lt_one (sub_pos.2 (hlt t ht))]
      linarith
    · simp [div_mul_cancel₀ _ (sub_pos.2 (hlt t ht)).ne']
    · rintro ⟨⟨t', u⟩, ⟨ht, hu⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      have h3 := mul_pos hu.1 (sub_pos.2 (hlt t' ht))
      have h4 := mul_lt_mul_of_pos_right hu.2 (sub_pos.2 (hlt t' ht))
      exact ⟨ht, by linarith, by linarith⟩
  rw [h]
  refine (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (continuousOn_fst.prodMk ?_)
  exact (hlo.comp continuousOn_fst fun p hp => hp.1).add (continuousOn_snd.mul
    ((hhi.comp continuousOn_fst fun p hp => hp.1).sub
      (hlo.comp continuousOn_fst fun p hp => hp.1)))

variable {W C : CutFamily S ι} {b : Set S} {n m : ι → ℤ} {L : C(S, ℝ)}

/-- **The coefficients at a crossing.**  Near a crossing of the graph of `h` in `W` with the core
in `C`, where `h` takes both signs arbitrarily near, let the value of a lift be zero above and
below both and non-negative between them.  Then both coefficients are zero. -/
theorem coeff_eq_zero_of_sectors (hL : IsPeriodicLift W C b n m L) {θ : ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : Ω ∈ 𝓝 (θ, 0)) (hg : Continuous g)
    (hopen : ∀ O, IsOpen O → O ⊆ Ω → IsOpen (g '' O)) {h : ℝ → ℝ}
    (hh : Continuous h) (h0 : h θ = 0) (hpos : θ ∈ closure {t | 0 < h t})
    (hneg : θ ∈ closure {t | h t < 0})
    (hC : ∀ p ∈ Ω, g p ∈ C.union ↔ p.2 = 0) (hW : ∀ p ∈ Ω, g p ∈ W.union ↔ p.2 = h p.1)
    (hout : ∀ p ∈ Ω, p.2 < min 0 (h p.1) ∨ max 0 (h p.1) < p.2 → liftValue W C n m L (g p) = 0)
    (hin : ∀ p ∈ Ω, min 0 (h p.1) < p.2 → p.2 < max 0 (h p.1) → 0 ≤ liftValue W C n m L (g p))
    {i k : ι} (hi : g (θ, 0) ∈ W.curve i) (hk : g (θ, 0) ∈ C.curve k) :
    n i = 0 ∧ m k = 0 := by
  obtain ⟨U, P, hU, hqU, hP, hWs⟩ := exists_sides_combo W n hi
  obtain ⟨V, R, hV, hqV, hR, hCs⟩ := exists_sides_combo C m hk
  -- a box in both neighbourhoods with the graph inside
  obtain ⟨r, hr, hbox⟩ := Metric.mem_nhds_iff.1 (inter_mem hΩ
    (hg.continuousAt.preimage_mem_nhds ((hU.inter hV).mem_nhds ⟨hqU, hqV⟩)))
  obtain ⟨ρ, hρ, hρr, hhρ⟩ : ∃ ρ > 0, ρ ≤ r ∧ ∀ t ∈ Ioo (θ - ρ) (θ + ρ), |h t| < r / 2 := by
    obtain ⟨ρ, hρ, hρ'⟩ := Metric.continuousAt_iff.1 hh.continuousAt (r / 2) (half_pos hr)
    refine ⟨min ρ r, lt_min hρ hr, min_le_right _ _, fun t ht => ?_⟩
    have h1 : dist t θ < ρ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, min_le_left ρ r]
    simpa [h0, Real.dist_eq] using hρ' h1
  set I := Ioo (θ - ρ) (θ + ρ)
  set B : Set (ℝ × ℝ) := I ×ˢ Ioo (-r) r
  have hBball : B ⊆ ball (θ, 0) r := fun p hp => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hBΩ : B ⊆ Ω := fun p hp => (hbox (hBball hp)).1
  have hBUV : MapsTo g B (U ∩ V) := fun p hp => (hbox (hBball hp)).2
  have hBo : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have hqB : ((θ, 0) : ℝ × ℝ) ∈ B := ⟨⟨by linarith, by linarith⟩, by linarith, hr⟩
  have hoffC : ∀ p ∈ B, p.2 ≠ 0 → g p ∉ C.curve k := fun p hp hne hm =>
    hne ((hC p (hBΩ hp)).1 (C.mem_union.2 ⟨k, hm⟩))
  have hoffW : ∀ p ∈ B, p.2 ≠ h p.1 → g p ∉ W.curve i := fun p hp hne hm =>
    hne ((hW p (hBΩ hp)).1 (W.mem_union.2 ⟨i, hm⟩))
  -- the two halves of each
  have hside : ∀ {F : CutFamily S ι} {c : ι} {N : Set S} {Q : S → ℝ} {e : ι → ℤ},
      (∀ T ⊆ N \ F.curve c, IsPreconnected T → ∃ z : ℤ, ∀ x ∈ T, F.combo e x = Q x + z) →
      MapsTo g B N → ∀ {lo hi : ℝ → ℝ}, ContinuousOn lo I → ContinuousOn hi I →
      (∀ t ∈ I, -r ≤ lo t ∧ lo t < hi t ∧ hi t ≤ r) →
      (∀ p ∈ B, lo p.1 < p.2 → p.2 < hi p.1 → g p ∉ F.curve c) →
      ∃ z : ℤ, ∀ p ∈ B, lo p.1 < p.2 → p.2 < hi p.1 → F.combo e (g p) = Q (g p) + z := by
    intro F c N Q e hs hN lo hi hlo hhi hlt hoff
    obtain ⟨z, hz⟩ := hs (g '' {p | p.1 ∈ I ∧ lo p.1 < p.2 ∧ p.2 < hi p.1})
      (image_subset_iff.2 fun p hp =>
        have hpB : p ∈ B := ⟨hp.1, by linarith [(hlt _ hp.1).1, hp.2.1],
          by linarith [(hlt _ hp.1).2.2, hp.2.2]⟩
        ⟨hN hpB, hoff p hpB hp.2.1 hp.2.2⟩)
      ((isPreconnected_regionBetween hlo hhi fun t ht => (hlt t ht).2.1).image _ hg.continuousOn)
    exact ⟨z, fun p hp h1 h2 => hz _ ⟨p, ⟨hp.1, h1, h2⟩, rfl⟩⟩
  have habs : ∀ t ∈ I, -r < h t ∧ h t < r := fun t ht =>
    ⟨by linarith [(abs_lt.1 (hhρ t ht)).1], by linarith [(abs_lt.1 (hhρ t ht)).2]⟩
  obtain ⟨a₁, ha₁⟩ := hside hWs (fun p hp => (hBUV hp).1) (lo := h) (hi := fun _ => r)
    hh.continuousOn continuousOn_const (fun t ht => ⟨(habs t ht).1.le, (habs t ht).2, le_rfl⟩)
    fun p hp h1 _ => hoffW p hp h1.ne'
  obtain ⟨a₀, ha₀⟩ := hside hWs (fun p hp => (hBUV hp).1) (lo := fun _ => -r) (hi := h)
    continuousOn_const hh.continuousOn (fun t ht => ⟨le_rfl, (habs t ht).1, (habs t ht).2.le⟩)
    fun p hp _ h2 => hoffW p hp h2.ne
  obtain ⟨b₁, hb₁⟩ := hside hCs (fun p hp => (hBUV hp).2) (lo := fun _ => 0) (hi := fun _ => r)
    continuousOn_const continuousOn_const (fun _ _ => ⟨by linarith, hr, le_rfl⟩)
    fun p hp h1 _ => hoffC p hp h1.ne'
  obtain ⟨b₀, hb₀⟩ := hside hCs (fun p hp => (hBUV hp).2) (lo := fun _ => -r) (hi := fun _ => 0)
    continuousOn_const continuousOn_const (fun _ _ => ⟨le_rfl, by linarith, by linarith⟩)
    fun p hp _ h2 => hoffC p hp h2.ne
  set M : ℝ × ℝ → ℝ := fun p => L (g p) - P (g p) - R (g p)
  have hM : ContinuousOn M B :=
    ((L.continuous.comp hg).continuousOn.sub (hP.comp hg.continuousOn fun p hp => (hBUV hp).1)).sub
      (hR.comp hg.continuousOn fun p hp => (hBUV hp).2)
  have hval : ∀ p ∈ B, p.2 ≠ 0 → p.2 ≠ h p.1 → liftValue W C n m L (g p) =
      M p - (if h p.1 < p.2 then (a₁ : ℝ) else a₀) - (if 0 < p.2 then (b₁ : ℝ) else b₀) := by
    intro p hp h1 h2
    rw [liftValue]
    split_ifs with h3 h4 h4
    · rw [ha₁ p hp h3 hp.2.2, hb₁ p hp h4 hp.2.2]; ring
    · rw [ha₁ p hp h3 hp.2.2, hb₀ p hp hp.2.1 (lt_of_le_of_ne (not_lt.1 h4) h1)]; ring
    · rw [ha₀ p hp hp.2.1 (lt_of_le_of_ne (not_lt.1 h3) h2), hb₁ p hp h4 hp.2.2]; ring
    · rw [ha₀ p hp hp.2.1 (lt_of_le_of_ne (not_lt.1 h3) h2),
        hb₀ p hp hp.2.1 (lt_of_le_of_ne (not_lt.1 h4) h1)]
      ring
  -- the continuous part is one constant
  have hrange : ∀ p ∈ B, M p ∈ range ((↑) : ℤ → ℝ) := by
    intro p hp
    set O : Set (ℝ × ℝ) := B ∩ {p | p.2 ≠ 0 ∧ p.2 ≠ h p.1}
    have hcl : p ∈ closure O := by
      refine mem_closure_iff_nhds.2 fun N hN => ?_
      have hev : ∀ᶠ z in 𝓝[≠] p.2, ((p.1, z) : ℝ × ℝ) ∈ N ∩ B := nhdsWithin_le_nhds
        ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
          (inter_mem hN (hBo.mem_nhds hp)))
      have hz0 : ∀ c : ℝ, ∀ᶠ z in 𝓝[≠] p.2, z ≠ c := fun c => by
        rcases eq_or_ne c p.2 with rfl | hne
        · exact self_mem_nhdsWithin
        · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne.symm)
      obtain ⟨z, hz, hz1, hz2⟩ := (hev.and ((hz0 0).and (hz0 (h p.1)))).exists
      exact ⟨(p.1, z), hz.1, hz.2, hz1, hz2⟩
    refine Int.isClosedEmbedding_coe_real.isClosed_range.closure_subset (closure_mono ?_
      ((hM.continuousAt (hBo.mem_nhds hp)).continuousWithinAt.mem_closure_image hcl))
    rintro _ ⟨x, ⟨hxB, hx1, hx2⟩, rfl⟩
    obtain ⟨z, hz⟩ := hL.exists_int (g x)
    rw [hval x hxB hx1 hx2] at hz
    refine ⟨z + (if h x.1 < x.2 then a₁ else a₀) + (if 0 < x.2 then b₁ else b₀), ?_⟩
    push_cast [apply_ite ((↑) : ℤ → ℝ)]
    linarith
  have : PreconnectedSpace B :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Ioo.prod isPreconnected_Ioo)
  have hconst : ∀ p ∈ B, M p = M (θ, 0) := fun p hp =>
    eq_of_forall_exists_int hM.domRestrict
      (fun a => (hrange a.1 a.2).imp fun _ e => e.symm) ⟨p, hp⟩ ⟨_, hqB⟩
  -- the four sectors
  have hI : I ∈ 𝓝 θ := Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨s, hs, hsI⟩ : ∃ s, 0 < h s ∧ s ∈ I := by
    obtain ⟨s, hsI, hs⟩ := mem_closure_iff_nhds.1 hpos I hI
    exact ⟨s, hs, hsI⟩
  obtain ⟨t, ht, htI⟩ : ∃ t, h t < 0 ∧ t ∈ I := by
    obtain ⟨t, htI, ht⟩ := mem_closure_iff_nhds.1 hneg I hI
    exact ⟨t, ht, htI⟩
  have hs' := habs s hsI
  have ht' := habs t htI
  have hmem : ∀ z ∈ Ioo (-r) r, ((s, z) : ℝ × ℝ) ∈ B ∧ ((t, z) : ℝ × ℝ) ∈ B := fun z hz =>
    ⟨⟨hsI, hz⟩, htI, hz⟩
  have ebelow : M (θ, 0) - a₀ - b₀ = 0 := by
    have hz := (hmem (-r / 2) ⟨by linarith, by linarith⟩).1
    have e := hval _ hz (by simp [hr.ne']) (by dsimp only; linarith)
    rw [hout _ (hBΩ hz) (Or.inl (lt_min (by linarith) (by dsimp only; linarith))), hconst _ hz,
      if_neg (by dsimp only; linarith), if_neg (by dsimp only; linarith)] at e
    linarith
  have eabove : M (θ, 0) - a₁ - b₁ = 0 := by
    have hsr := (abs_lt.1 (hhρ s hsI)).2
    have hz := (hmem ((r / 2 + r) / 2) ⟨by linarith, by linarith⟩).1
    have e := hval _ hz (by dsimp only; linarith) (by dsimp only; linarith)
    rw [hout _ (hBΩ hz) (Or.inr (max_lt (by linarith) (by dsimp only; linarith))), hconst _ hz,
      if_pos (by dsimp only; linarith), if_pos (by dsimp only; linarith)] at e
    linarith
  have eplus : 0 ≤ M (θ, 0) - a₀ - b₁ := by
    have hz := (hmem (h s / 2) ⟨by linarith, by linarith⟩).1
    have e := hval _ hz (by dsimp only; linarith) (by dsimp only; linarith)
    have hle := hin _ (hBΩ hz) (by dsimp only; rw [min_eq_left hs.le]; linarith)
      (by dsimp only; rw [max_eq_right hs.le]; linarith)
    rw [e, hconst _ hz, if_neg (by dsimp only; linarith), if_pos (by dsimp only; linarith)] at hle
    exact hle
  have eminus : 0 ≤ M (θ, 0) - a₁ - b₀ := by
    have hz := (hmem (h t / 2) ⟨by linarith, by linarith⟩).2
    have e := hval _ hz (by dsimp only; linarith) (by dsimp only; linarith)
    have hle := hin _ (hBΩ hz) (by dsimp only; rw [min_eq_right ht.le]; linarith)
      (by dsimp only; rw [max_eq_left ht.le]; linarith)
    rw [e, hconst _ hz, if_pos (by dsimp only; linarith), if_neg (by dsimp only; linarith)] at hle
    exact hle
  -- so all four values vanish
  have hzero : ∀ x ∈ g '' B, x ∉ W.union ∪ C.union → W.combo n x + C.combo m x = L x := by
    rintro _ ⟨p, hp, rfl⟩ hx
    have h1 : p.2 ≠ 0 := fun e => hx (Or.inr ((hC p (hBΩ hp)).2 e))
    have h2 : p.2 ≠ h p.1 := fun e => hx (Or.inl ((hW p (hBΩ hp)).2 e))
    have e := hval p hp h1 h2
    rw [hconst p hp, liftValue] at e
    split_ifs at e <;> linarith
  have key : ∀ {F K : CutFamily S ι} {c : ι} {e e' : ι → ℤ} (f : ℝ → ℝ), Continuous f → f θ = 0 →
      g (θ, 0) ∈ F.curve c →
      (∀ p ∈ B, p.2 = f p.1 → g p ∈ F.union ∧ (h p.1 ≠ 0 → g p ∉ K.union)) →
      (∀ x ∈ g '' B, x ∉ F.union ∪ K.union → F.combo e x + K.combo e' x = L x) → e c = 0 := by
    intro F K c e e' f hf hf0 hc hmem' hsum
    have hN' : B ∩ g ⁻¹' (⋃ j ∈ ({c}ᶜ : Set ι), F.curve j)ᶜ ∈ 𝓝 ((θ, f θ) : ℝ × ℝ) := by
      rw [hf0]
      exact inter_mem (hBo.mem_nhds hqB)
        (hg.continuousAt.preimage_mem_nhds (F.others_compl_mem_nhds hc))
    have hN := inter_mem ((continuous_id.prodMk hf).continuousAt.preimage_mem_nhds (x := θ) hN') hI
    obtain ⟨u, ⟨⟨huB, huF⟩, -⟩, hu⟩ := mem_closure_iff_nhds.1 hpos _ hN
    obtain ⟨hmF, hmK⟩ := hmem' _ huB rfl
    have hK := hmK (ne_of_gt hu)
    obtain ⟨l, hl⟩ := F.mem_union.1 hmF
    obtain rfl : l = c := by
      by_contra hne
      exact huF (mem_iUnion₂.2 ⟨l, hne, hl⟩)
    refine F.eq_zero_of_tendsto_combo e hl K.isClosed_union hK
      (((L.continuous.continuousAt.sub (K.continuousAt_combo_of_notMem e' hK)).tendsto.mono_left
        nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((hopen B hBo hBΩ).mem_nhds ⟨_, huB, rfl⟩)] with x hx hxB
    simp only [Pi.sub_apply]
    linarith [hsum x hxB hx]
  exact ⟨key h hh h0 hi (fun p hp e => ⟨(hW p (hBΩ hp)).2 e,
      fun hne hm => hne (e.symm.trans ((hC p (hBΩ hp)).1 hm))⟩) hzero,
    key (fun _ => 0) continuous_const rfl hk (fun p hp e => ⟨(hC p (hBΩ hp)).2 e,
      fun hne hm => hne (((hW p (hBΩ hp)).1 hm).symm.trans e)⟩)
      fun x hx h' => (add_comm _ _).trans (hzero x hx (by rwa [union_comm]))⟩

end FloerTheory.BorderedUniqueness.Lower

end
