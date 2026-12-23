import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.ChainsArc

/-!
# Rigidity of chain neighbourhoods

In the coordinate of the fourth strip the two boundary circles of a chain neighbourhood cross the
fourth curve on either side of its crossing with the third, within the neighbouring gaps; the
half turn of all strips exchanges the gaps.  So two configurations of Wajnryb's presentation are
carried to one another, the chain exactly and the two circles up to isotopy.

## Main results

* `FurtherProofs.DInvariant.Surface.IsWajnrybNeighbourhood.disjoint_other`: the circle `d` misses
  the curves other than `c 4`.
* `FurtherProofs.DInvariant.Surface.IsWajnrybNeighbourhood.exists_crossings`: where the circles
  cross the fourth curve.
* `FurtherProofs.DInvariant.Surface.ClosedOriented.exists_homeoGroup_chainNeighbourhood`: the
  rigidity. -/

noncomputable section

open Set Filter Topology Function Manifold

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open FurtherProofs.DInvariant

variable {X : Type*} [TopologicalSpace X] {g : ℕ} {c : ℕ → Set X} {d N : Set X}

/-- The second boundary circle of a chain neighbourhood misses every curve of the chain other
than `c 4`. -/
theorem IsWajnrybNeighbourhood.disjoint_other [T2Space X] (h : IsWajnrybNeighbourhood g c d N) {i : ℕ}
    (h1 : 1 ≤ i) (h4 : i ≠ 4) (hi : i ≤ 2 * g) : Disjoint d (c i) := by
  have hd : d ⊆ frontier N := h.frontier_eq ▸ subset_union_right
  by_cases h5 : 5 ≤ i
  · exact (h.disjoint_later i h5 hi).mono_left
      (hd.trans h.isRegularNeighbourhood.1.isClosed.frontier_subset)
  · exact (disjoint_interior_frontier.symm.mono hd
      (h.subset_interior (i := i) (by simp only [mem_insert_iff, mem_singleton_iff]; omega)))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S}

/-- **Where the circles cross.**  For suitable plumbed strips the circle `c 0` crosses the fourth
curve in the gap to the right of the third curve and `d` in the gap to its left. -/
theorem IsWajnrybNeighbourhood.exists_crossings {c : ℕ → Set S} {d N : Set S}
    (P : ChainPlumbing o c (2 * g)) (hg : 2 ≤ g) (h : IsWajnrybNeighbourhood g c d N) :
    ∃ (Q : ChainPlumbing o c (2 * g)) (x y : ℝ),
      x ∈ Ioo (0 : ℝ) (if 5 ≤ 2 * g then 1 / 2 else 1) ∧
      y ∈ Ioo (-(if 5 ≤ 2 * g then 1 / 2 else 1 : ℝ)) 0 ∧
      Q.strip 4 x ∈ c 0 ∧ Q.strip 4 y ∈ d := by
  have hn : 4 ≤ 2 * g := by omega
  have hNc : IsClosed N := h.isRegularNeighbourhood.1.isClosed
  have hzero : P.strip 4 ((0 : ℝ) : ℂ) ∈ interior N := h.subset_interior (i := 3) (by simp)
    ((P.strip_four_mem_three hn (by simpa using P.width_pos) (by simpa using P.width_pos)).2
      (by simp))
  have hfr : ∀ {y}, y ∈ c 0 ∪ d → y ∉ interior N := fun hy hi =>
    disjoint_left.1 disjoint_interior_frontier hi (h.frontier_eq ▸ hy)
  have hint : ∀ k : ℤ, P.strip 4 ((k : ℝ) : ℂ) ∈ interior N := fun k => by
    have := P.periodic 4 ((0 : ℝ) : ℂ) k
    rw [show ((0 : ℝ) : ℂ) + (k : ℂ) = ((k : ℝ) : ℂ) by push_cast; ring] at this
    rwa [this]
  -- the single points on the fourth curve
  have hone : ∀ {C : Set S}, CrossOnce C (c 4) → ∀ {y z}, y ∈ C → y ∈ c 4 → z ∈ C → z ∈ c 4 →
      y = z := fun {C} hC {y z} hy hy4 hz hz4 => by
    obtain ⟨φ, -, hφ, -⟩ := hC
    exact (mem_singleton_iff.1 (hφ.subset ⟨hy, hy4⟩)).trans
      (mem_singleton_iff.1 (hφ.subset ⟨hz, hz4⟩)).symm
  rcases lt_or_ge (2 * g) 5 with hlt | hge
  · -- genus two: there is one gap
    simp only [if_neg (not_le.2 hlt)]
    have key : ∀ C : Set S, C ⊆ c 0 ∪ d → CrossOnce C (c 4) →
        ∃ t ∈ Ioo (0 : ℝ) 1, P.strip 4 (t : ℂ) ∈ C := by
      rintro C hsub ⟨φ, -, hφ, -⟩
      obtain ⟨hp, hp4⟩ := hφ.symm.subset (mem_singleton (φ (0, 0)))
      rw [← P.range_core 4 (by norm_num) hn] at hp4
      obtain ⟨s, hs⟩ := hp4
      have hper : P.strip 4 (Int.fract s : ℝ) = P.strip 4 (s : ℂ) := by
        rw [← P.periodic 4 ((Int.fract s : ℝ) : ℂ) ⌊s⌋]
        congr 1
        rw [Int.fract]; push_cast; ring
      refine ⟨Int.fract s, ⟨(Int.fract_nonneg s).lt_of_ne fun e => hfr (hsub hp) ?_,
        Int.fract_lt_one s⟩, by rw [hper, show P.strip 4 (s : ℂ) = φ (0, 0) from hs]; exact hp⟩
      rw [← hs]
      show P.strip 4 (s : ℂ) ∈ interior N
      rw [← hper, ← e]
      exact hzero
    obtain ⟨x, hx, hxc⟩ := key _ subset_union_left h.crossOnce_zero
    obtain ⟨y, hy, hyd⟩ := key _ subset_union_right h.crossOnce_other
    refine ⟨P, x, y - 1, hx, ⟨by linarith [hy.1], by linarith [hy.2]⟩, hxc, ?_⟩
    rw [← P.periodic 4 ((y - 1 : ℝ) : ℂ) 1]
    convert hyd using 2
    push_cast; ring
  · -- the arc lies between two crossings with the fifth curve
    simp only [if_pos hge]
    have hhalf : ∀ t : ℝ, t = 1 / 2 ∨ t = -(1 / 2) → P.strip 4 (t : ℂ) ∉ N := fun t ht hN => by
      have h5 : P.strip 4 (1 / 2 : ℂ) ∈ c 5 := by
        rw [← P.range_core 5 (by norm_num) (by omega)]
        refine ⟨0, ?_⟩
        show P.strip 5 _ = _
        rw [P.cross 4 (by norm_num) (by omega) ((0 : ℝ) : ℂ) (by simpa using P.width_pos)
          (by simpa using P.width_pos)]
        simp
      refine disjoint_left.1 (h.disjoint_later 5 le_rfl (by omega)) hN ?_
      rcases ht with rfl | rfl
      · simpa using h5
      · rw [← P.periodic 4 (((-(1 / 2) : ℝ)) : ℂ) 1]
        convert h5 using 2
        push_cast; ring
    set T : Set ℝ := {t | t ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ∧ P.strip 4 (t : ℂ) ∈ N}
    set f : ℝ → S := fun t => P.strip 4 (t : ℂ)
    have hf : Continuous f := (P.continuous 4).comp Complex.continuous_ofReal
    have hTopen : ∀ t ∈ T, t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := fun t ht =>
      ⟨lt_of_le_of_ne ht.1.1 fun e => hhalf t (.inr e.symm) ht.2,
        lt_of_le_of_ne ht.1.2 fun e => hhalf t (.inl e) ht.2⟩
    have hTc : IsCompact T := isCompact_Icc.inter_right (hNc.preimage hf)
    have hinj : InjOn f T := fun s hs t ht hst => by
      obtain ⟨k, hk⟩ := P.injective_mod 4 (s : ℂ) t (by simp) (by simp) hst
      have hk' : t = s + k := by simpa using congrArg Complex.re hk
      have hb : |(k : ℝ)| < 1 := abs_lt.2
        ⟨by linarith [(hTopen s hs).2, (hTopen t ht).1],
          by linarith [(hTopen s hs).1, (hTopen t ht).2]⟩
      obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hb)
      simpa using hk'.symm
    have himage : f '' T = N ∩ c 4 := by
      rw [← P.range_core 4 (by norm_num) hn]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨ht.2, t, rfl⟩
      · rintro _ ⟨hN, s, rfl⟩
        have e : f (s - round s) = f s := by
          simp only [f]
          rw [← P.periodic 4 ((s - round s : ℝ) : ℂ) (round s)]
          push_cast; ring_nf
        exact ⟨s - round s, ⟨abs_le.1 (abs_sub_round s), (show f (s - round s) ∈ N by rw [e]; exact hN)⟩, e⟩
    have hconn : IsConnected T := by
      have h1 : IsConnected (N ∩ c 4) := by
        obtain ⟨e⟩ := h.arc
        have := isConnected_range (f := fun t => ((e.symm t : (N ∩ c 4 : Set S)) : S))
          (continuous_subtype_val.comp e.symm.continuous)
        rwa [show (fun t => ((e.symm t : (N ∩ c 4 : Set S)) : S)) = Subtype.val ∘ e.symm from rfl,
          range_comp, e.symm.surjective.range_eq, image_univ, Subtype.range_coe] at this
      have : CompactSpace T := isCompact_iff_compactSpace.1 hTc
      have hemb : IsEmbedding (T.domRestrict f) :=
        ((hf.comp continuous_subtype_val).isClosedEmbedding
          (injOn_iff_injective.1 hinj)).isEmbedding
      refine ⟨⟨0, ⟨by norm_num, by norm_num⟩, interior_subset hzero⟩, ?_⟩
      have h2 : IsPreconnected (T.domRestrict f '' univ) := by
        rw [image_univ, range_domRestrict, himage]
        exact h1.isPreconnected
      rw [hemb.isInducing.isPreconnected_image] at h2
      simpa using h2.image Subtype.val continuous_subtype_val.continuousOn
    obtain ⟨a, b, hTab⟩ : ∃ a b, T = Icc a b :=
      ⟨sInf T, sSup T, eq_Icc_of_connected_compact hconn hTc⟩
    -- the crossing with the third curve is inside
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (hf.continuousAt.preimage_mem_nhds (x := (0 : ℝ)) (mem_interior_iff_mem_nhds.1 hzero))
    have hεT : ∀ t, |t| < min ε (1 / 4) → t ∈ Icc a b := fun t ht => hTab ▸
      ⟨abs_le.1 ((ht.le.trans (min_le_right _ _)).trans (by norm_num)),
        hball (show t ∈ Metric.ball (0 : ℝ) ε by simpa using ht.trans_le (min_le_left _ _))⟩
    have hε' : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
    have ha0 : a < 0 := by
      linarith [(hεT (-(min ε (1 / 4) / 2)) (by rw [abs_neg, abs_of_pos] <;> linarith)).1]
    have hb0 : 0 < b := by
      linarith [(hεT (min ε (1 / 4) / 2) (by rw [abs_of_pos] <;> linarith)).2]
    have hab : a ≤ b := by linarith
    have haT : a ∈ T := hTab ▸ left_mem_Icc.2 hab
    have hbT : b ∈ T := hTab ▸ right_mem_Icc.2 hab
    obtain ⟨hal, -⟩ := hTopen a haT
    obtain ⟨-, hbu⟩ := hTopen b hbT
    have hfront : ∀ (t : ℝ), t ∈ T → ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 t) →
        (∀ᶠ k in atTop, u k ∉ T ∧ u k ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) → f t ∈ c 0 ∪ d := by
      intro t ht u hu hout
      rw [← h.frontier_eq, hNc.frontier_eq]
      refine ⟨ht.2, fun hi => ?_⟩
      obtain ⟨k, ⟨hk, hk'⟩, hki⟩ := (hout.and
        (((hf.tendsto t).comp hu).eventually (isOpen_interior.mem_nhds hi))).exists
      exact hk ⟨hk', interior_subset (s := N) hki⟩
    have hbF : f b ∈ c 0 ∪ d := hfront b hbT (fun k => b + (1 / 2 - b) / (k + 2))
      (by
        have h0 : Tendsto (fun k : ℕ => (1 / 2 - b) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using h0.const_add b)
      (Eventually.of_forall fun k => by
        have h1 : 0 < (1 / 2 - b) / ((k : ℝ) + 2) := div_pos (by linarith) (by positivity)
        have h2 : (1 / 2 - b) / ((k : ℝ) + 2) ≤ 1 / 2 - b := div_le_self (by linarith) (by linarith)
        exact ⟨fun hk => by rw [hTab] at hk; linarith [hk.2], by linarith, by linarith⟩)
    have haF : f a ∈ c 0 ∪ d := hfront a haT (fun k => a - (a + 1 / 2) / (k + 2))
      (by
        have h0 : Tendsto (fun k : ℕ => (a + 1 / 2) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using h0.const_sub a)
      (Eventually.of_forall fun k => by
        have h1 : 0 < (a + 1 / 2) / ((k : ℝ) + 2) := div_pos (by linarith) (by positivity)
        have h2 : (a + 1 / 2) / ((k : ℝ) + 2) ≤ a + 1 / 2 := div_le_self (by linarith) (by linarith)
        exact ⟨fun hk => by rw [hTab] at hk; linarith [hk.1], by linarith, by linarith⟩)
    have hne : f a ≠ f b := fun e => by linarith [hinj haT hbT e]
    have ha4 : f a ∈ c 4 := (himage.subset ⟨a, haT, rfl⟩).2
    have hb4 : f b ∈ c 4 := (himage.subset ⟨b, hbT, rfl⟩).2
    rcases hbF with hb | hb
    · exact ⟨P, b, a, ⟨hb0, hbu⟩, ⟨hal, ha0⟩, hb,
        haF.resolve_left fun ha => hne (hone h.crossOnce_zero ha ha4 hb hb4)⟩
    · refine ⟨P.flip, -a, -b, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [P.flip_strip, show -((-a : ℝ) : ℂ) = (a : ℂ) by push_cast; ring]
        exact haF.resolve_right fun ha => hne (hone h.crossOnce_other ha ha4 hb hb4)
      · rw [P.flip_strip, show -((-b : ℝ) : ℂ) = (b : ℂ) by push_cast; ring]
        exact hb

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S]

/-- **Rigidity of chain neighbourhoods.**  Two configurations of a chain of `2 g` curves with a
chain neighbourhood are carried to one another by an orientation-preserving homeomorphism: the
chain exactly, the two boundary circles up to isotopy. -/
theorem ClosedOriented.exists_homeoGroup_chainNeighbourhood (Sg : ClosedOriented S g) (hg : 2 ≤ g)
    {c c' : ℕ → Set S} {d N d' N' : Set S}
    (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1))
    (hc' : IsCurveChain fun i : Fin (2 * g) => c' (i + 1))
    (hN : IsWajnrybNeighbourhood g c d N) (hN' : IsWajnrybNeighbourhood g c' d' N') :
    ∃ h : homeoGroup Sg.orientation (∅ : Set S),
      (∀ i, 1 ≤ i → i ≤ 2 * g → (h : S ≃ₜ S) '' c i = c' i) ∧
      IsotopicWithCompactSupport ((h : S ≃ₜ S) '' c 0) (c' 0) ∧
      IsotopicWithCompactSupport ((h : S ≃ₜ S) '' d) d' := by
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.connectedSpace
  obtain ⟨P⟩ := hc.exists_chainPlumbing Sg.orientation (by omega)
  obtain ⟨P'⟩ := hc'.exists_chainPlumbing Sg.orientation (by omega)
  obtain ⟨Q, x, y, hx, hy, hxc, hyd⟩ := hN.exists_crossings P hg
  obtain ⟨Q', x', y', hx', hy', hxc', hyd'⟩ := hN'.exists_crossings P' hg
  obtain ⟨h, hh, hcore⟩ := Q.exists_homeomorph Q' (by omega) hasPlaneCharts_surface
    (hc.nonempty_homeomorph_compl Sg (by omega)) (hc'.nonempty_homeomorph_compl Sg (by omega))
  have him : ∀ i, 1 ≤ i → i ≤ 2 * g → h '' c i = c' i := fun i h1 hin => by
    rw [← Q.range_core i h1 hin, ← Q'.range_core i h1 hin, ← range_comp]
    exact congrArg range (funext fun t => hcore i h1 hin t)
  set r : ℝ := if 5 ≤ 2 * g then 1 / 2 else 1
  have hgap : ∀ lo : ℝ, lo = 0 ∨ lo = -r → Q'.IsGap lo (lo + r) := by
    intro lo hlo t ht k
    have hr : r ≤ 1 := by simp only [r]; split_ifs <;> norm_num
    refine ⟨fun e => ?_, fun h5 e => ?_⟩
    · rcases hlo with rfl | rfl
      · have h1 : (0 : ℝ) < k := by linarith [ht.1]
        have h2 : (k : ℝ) < 1 := by linarith [ht.2]
        norm_cast at h1 h2
        omega
      · have h1 : (-1 : ℝ) < k := by linarith [ht.1]
        have h2 : (k : ℝ) < 0 := by linarith [ht.2]
        norm_cast at h1 h2
        omega
    · have hr' : r = 1 / 2 := if_pos h5
      have h1 : (-1 : ℝ) < k := by rcases hlo with rfl | rfl <;> linarith [ht.1]
      have h2 : (k : ℝ) < 0 := by rcases hlo with rfl | rfl <;> linarith [ht.2]
      norm_cast at h1 h2
      omega
  have h4 : h '' c 4 = c' 4 := him 4 (by norm_num) (by omega)
  refine ⟨⟨h, mem_homeoGroup_empty hh⟩, him, ?_, ?_⟩
  · refine Q'.isotopicWithCompactSupport_of_gap Sg hg hc' (hgap 0 (.inl rfl))
      (hN.isSimpleClosedCurve_fst.image h.isEmbedding) hN'.isSimpleClosedCurve_fst
      (fun i h1 hin hi4 => ?_) (fun i h1 hin hi4 => hN'.disjoint_zero (by omega) hi4 hin)
      (h4 ▸ (crossOnce_image_homeomorph h).2 hN.crossOnce_zero) hN'.crossOnce_zero
      (x := x) (by rwa [zero_add]) (by rwa [zero_add]) ?_ hxc'
    · rw [← him i h1 hin]
      exact (disjoint_image_iff h.injective).2 (hN.disjoint_zero (by omega) hi4 hin)
    · exact ⟨_, hxc, hcore 4 (by norm_num) (by omega) x⟩
  · refine Q'.isotopicWithCompactSupport_of_gap Sg hg hc' (hgap (-r) (.inr rfl))
      (hN.isSimpleClosedCurve_snd.image h.isEmbedding) hN'.isSimpleClosedCurve_snd
      (fun i h1 hin hi4 => ?_) (fun i h1 hin hi4 => hN'.disjoint_other h1 hi4 hin)
      (h4 ▸ (crossOnce_image_homeomorph h).2 hN.crossOnce_other) hN'.crossOnce_other
      (x := y) (by rwa [neg_add_cancel]) (by rwa [neg_add_cancel]) ?_ hyd'
    · rw [← him i h1 hin]
      exact (disjoint_image_iff h.injective).2 (hN.disjoint_other h1 hi4 hin)
    · exact ⟨_, hyd, hcore 4 (by norm_num) (by omega) y⟩

end FurtherProofs.DInvariant.Surface
