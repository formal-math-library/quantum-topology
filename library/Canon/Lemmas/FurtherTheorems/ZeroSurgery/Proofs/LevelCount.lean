/-
The Euler characteristics of the levels of a turned pair of sheets.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.TurnedRim

/-!
# The count of the levels

Two opposite sheets that climb `k` and `l` times in the bands of a taut piece have Euler
characteristics that add up to those of `k + l` copies of `R₊` and the number of points of the rim
on the sutures. Each of the `k + l` levels between can be capped along the edge to a competitor of
`R₊`, so it has at most the Euler characteristic of `R₊`; the two levels at the ends have at most
one disc each; all other levels are closed. So the bounds are attained at every level.

## Main results

* `FurtherTheorems.ZeroSurgery.IsCountPair.level_mem_Icc`
* `FurtherTheorems.ZeroSurgery.IsCountPair.exists_hasEulerChar_levelSlice`
-/

noncomputable section

open Set Metric Function Topology Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ ψ : N → ℂ}

/-- Two sheets that do not meet on a compact part of the piece are a distance apart in the turns
there. -/
theorem exists_turn_of_disjoint (hφ : P.IsSheet φ) (hψ : P.IsSheet ψ) {K : Set N} (hK : IsCompact K)
    (hKP : K ⊆ P.side) (h : ∀ x ∈ K, φ x = 1 → ψ x ≠ 1) :
    ∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀, ∀ x ∈ K, |turn (φ x)| < w → ¬ |turn (ψ x)| < w := by
  set m : N → ℝ := fun x => max ‖φ x - 1‖ ‖ψ x - 1‖
  have hm : Continuous m := (hφ.contMDiff.continuous.sub continuous_const).norm.max
    (hψ.contMDiff.continuous.sub continuous_const).norm
  rcases K.eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun w _ x hx => absurd hx (he ▸ notMem_empty x)⟩
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne hm.continuousOn
  have hpos : 0 < m z := by
    refine (le_max_of_le_left (norm_nonneg _)).lt_of_ne fun h0 => h z hz ?_ ?_
    · exact sub_eq_zero.1 (norm_le_zero_iff.1 ((le_max_left _ _).trans_eq h0.symm))
    · exact sub_eq_zero.1 (norm_le_zero_iff.1 ((le_max_right _ _).trans_eq h0.symm))
  refine ⟨m z / (2 * π), div_pos hpos Real.two_pi_pos, fun w hw x hx h1 h2 => ?_⟩
  have key {a : ℝ} (ha : a < w) : 2 * π * a < m z := by
    rw [mul_comm]
    exact (lt_div_iff₀ Real.two_pi_pos).1 (ha.trans hw.2)
  exact (hmin hx : m z ≤ m x).not_gt (max_lt
    ((norm_sub_one_le_turn (hφ.norm_eq_one x (hKP hx))).trans_lt (key h1))
    ((norm_sub_one_le_turn (hψ.norm_eq_one x (hKP hx))).trans_lt (key h2)))

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {δ : ℝ} {o : N → ℝ} {e : N × ℝ → N} {k l : ℕ}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- On the edge there are only the levels between and the two at the ends. -/
theorem IsCountPair.level_mem_Icc (h : IsCountPair P δ o e k l φ ψ) {φ' ψ' : N → ℂ} {v : N → ℝ}
    {V : Set N} (hd : P.IsLiftedPair φ' ψ' v V) {ζ η w : ℝ} (hζ : ζ ∈ Ioo 0 (1 / 4))
    (hη : η ∈ Ioo 0 (ζ * bandStep 1 (1 / 32))) (hT : IsTurnedEdge P δ o k l ζ η φ ψ φ' ψ' v)
    (hw : w ∈ Ioc 0 (1 / 4)) {x : N} (hx : x ∈ P.edge) {i : ℤ}
    (hi : levelFun w v φ' ψ' x = i + 1 / 2) : i ∈ Icc (-1 : ℤ) (k + l) := by
  have hv : v x ∈ Ioo (-1 : ℝ) (k + l + 1) :=
    hT.lift x hx ▸ edgeLift_mem_Ioo h.left.isBanded.pos hζ hη k l (h.isSideChoice.mem_Icc x) _
  have ha := le_levelFun hd hw (hd.side_subset hx.ge) (m := -1) (by push_cast; exact hv.1.le)
  have hb := levelFun_le hd hw (hd.side_subset hx.ge) (m := k + l + 1)
    (by push_cast; exact hv.2.le)
  rw [hi] at ha hb
  have a : ((-2 : ℤ) : ℝ) < i := by push_cast at ha ⊢; linarith
  have b : (i : ℝ) < ((k + l + 1 : ℤ) : ℝ) := by push_cast at hb ⊢; linarith
  have a' := Int.cast_lt.1 a
  have b' := Int.cast_lt.1 b
  exact ⟨by omega, by omega⟩

/-- **The count of the levels.** Of a slightly turned pair of opposite sheets whose Euler
characteristics have not fallen, the levels between have the Euler characteristic of `R₊`, the two
at the ends that of a disc if the rim meets the sutures, and all others zero. -/
theorem IsCountPair.exists_hasEulerChar_levelSlice (h : IsCountPair P δ o e k l φ ψ)
    (hN : IsOrientableManifold 3 N) (hP : P.IsTaut) (hne : P.sutures.Nonempty) :
    ∃ η₀ > (0 : ℝ), ∀ ζ ∈ Ioo 0 η₀, ∀ η ∈ Ioo 0 (ζ * bandStep 1 (1 / 32)), ∀ φ' ψ' v V,
      P.IsLiftedPair φ' ψ' v V → P.IsTransversePair φ' ψ' →
      IsTurnedEdge P δ o k l ζ η φ ψ φ' ψ' v →
      eulerCharacteristic ↥(P.sheet φ) + eulerCharacteristic ↥(P.sheet ψ) ≤
        eulerCharacteristic ↥(P.sheet φ') + eulerCharacteristic ↥(P.sheet ψ') →
      (∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀, ∀ i, SphereFree (P.levelSlice (levelFun w v φ' ψ') i)) →
      ∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀,
        (∀ i ∈ Ico (0 : ℤ) (k + l),
          HasEulerChar ↥(P.levelSlice (levelFun w v φ' ψ') i) (eulerCharacteristic P.rPlus)) ∧
        (∀ i : ℤ, i = -1 ∨ i = k + l → HasEulerChar ↥(P.levelSlice (levelFun w v φ' ψ') i)
          (min 1 (P.rim φ ∩ P.sutures).ncard : ℕ)) ∧
        ∀ i ∉ Icc (-1 : ℤ) (k + l), HasEulerChar ↥(P.levelSlice (levelFun w v φ' ψ') i) 0 := by
  obtain ⟨η₁, hη₁, hdisc⟩ := h.exists_boundsNoDisc hN hP hne
  refine ⟨min η₁ (1 / 4), by positivity,
    fun ζ ⟨hζ, hζlt⟩ η hη φ' ψ' v V hd hp hT hχ ⟨w₀, hw₀, hsf⟩ => ?_⟩
  obtain ⟨hζ1, hζ4⟩ := lt_min_iff.1 hζlt
  obtain ⟨hdb, hda⟩ := hdisc ζ ⟨hζ, hζ1⟩ η hη φ' ψ' v hT
  have hδ := h.left.isBanded.pos
  have ho := h.isSideChoice.mem_Icc
  obtain ⟨w₁, hw₁, hw₁4, hend⟩ := exists_hasEulerChar_levelSlice_end hN hd hp
  obtain ⟨w₂, hw₂, -, hwidth⟩ := hd.exists_width hp
  obtain ⟨w₃, hw₃, -, hsum⟩ := hd.hasEulerChar_doubleSum hp
  obtain ⟨w₄, hw₄, hbelow⟩ := h.isPreconnected_below ⟨hζ, by linarith⟩ hη hT
  obtain ⟨w₅, hw₅, habove⟩ := h.isPreconnected_above ⟨hζ, by linarith⟩ hη hT
  have hrim : P.rim φ' = P.rim φ := Set.ext fun x => and_congr_right fun hx => by rw [hT.left hx]
  -- a width off the crossings, if there are none
  obtain ⟨w₆, hw₆, hoff⟩ : ∃ w₆ > (0 : ℝ), ¬ (P.rim φ' ∩ P.rim ψ').Nonempty → ∀ w ∈ Ioo 0 w₆,
      ∀ x ∈ P.edge, |turn (φ' x)| < w → ¬ |turn (ψ' x)| < w := by
    by_cases h : (P.rim φ' ∩ P.rim ψ').Nonempty
    · exact ⟨1, one_pos, fun h' => absurd h h'⟩
    · obtain ⟨a, ha, h'⟩ := exists_turn_of_disjoint hp.isSheet_left hp.isSheet_right
        P.isCompact_edge edge_subset_side fun x hx h1 h2 => h ⟨x, ⟨hx, h1⟩, hx, h2⟩
      exact ⟨a, ha, fun _ => h'⟩
  -- a width off the values of the lift
  have hmem (x : N) (hx : x ∈ P.edge) : v x ∈ Ioo (-1 : ℝ) (k + l + 1) :=
    hT.lift x hx ▸ edgeLift_mem_Ioo hδ ⟨hζ, hζ4⟩ hη k l (ho x) _
  obtain ⟨w₇, hw₇, hv⟩ : ∃ w₇ > (0 : ℝ), ∀ x ∈ P.edge, -1 + w₇ ≤ v x ∧ v x ≤ k + l + 1 - w₇ := by
    rcases P.edge.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => absurd hx (he ▸ notMem_empty x)⟩
    obtain ⟨a, ha, hmin⟩ := P.isCompact_edge.exists_isMinOn hne hd.contMDiff.continuous.continuousOn
    obtain ⟨b, hb, hmax⟩ := P.isCompact_edge.exists_isMaxOn hne hd.contMDiff.continuous.continuousOn
    have h1 := (hmem a ha).1
    have h2 := (hmem b hb).2
    refine ⟨min (v a + 1) (k + l + 1 - v b), lt_min (by linarith) (by linarith), fun x hx => ?_⟩
    have h3 : v a ≤ v x := hmin hx
    have h4 : v x ≤ v b := hmax hx
    constructor <;>
      linarith [min_le_left (v a + 1) (k + l + 1 - v b), min_le_right (v a + 1) (k + l + 1 - v b)]
  refine ⟨min (min (min w₀ w₁) (min w₂ w₃)) (min (min w₄ w₅) (min w₆ w₇)), by positivity,
    fun w ⟨hw, hlt⟩ => ?_⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨⟨h0, h1⟩, h2, h3⟩, ⟨h4, h5⟩, h6, h7⟩ := hlt
  have hw4 : w ≤ 1 / 4 := h1.le.trans hw₁4
  set U := levelFun w v φ' ψ'
  have hUs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U := hd.contMDiff_levelFun hw hw4
  have ht : P.AreLevelsTransversal U := hwidth w ⟨hw, h2⟩
  have hsf (i : ℤ) : SphereFree (P.levelSlice U i) := hsf w ⟨hw, h0⟩ i
  set R := eulerCharacteristic P.rPlus
  set c : ℕ := min 1 (P.rim φ ∩ P.sutures).ncard
  -- the levels between
  have hmid (i : ℤ) (hi : i ∈ Ico (0 : ℤ) (k + l)) {χ : ℤ}
      (hχ : HasEulerChar ↥(P.levelSlice U i) χ) : χ ≤ R := by
    have hi0 : (0 : ℝ) ≤ i := by exact_mod_cast hi.1
    have hin : (i : ℝ) + 1 ≤ k + l := by exact_mod_cast hi.2
    obtain ⟨g, hg, ⟨a⟩⟩ := exists_isCompetitor_levelSlice hUs ht i (show 0 < δ / 4 by linarith)
      (fun x hx hxs => by
        have := levelFun_le hd ⟨hw, hw4⟩ (hd.side_subset hx.ge) (m := 0) (by
          have := edgeLift_le_neg hδ hζ.le k l (η := η) (ho x) hxs
          rw [hT.lift x hx, Int.cast_zero]
          linarith [hη.2])
        rw [Int.cast_zero] at this
        linarith)
      (fun x hx hxs => by
        have := le_levelFun hd ⟨hw, hw4⟩ (hd.side_subset hx.ge) (m := k + l) (by
          have := add_le_edgeLift hδ hζ.le k l (η := η) (ho x) hxs
          rw [hT.lift x hx]
          push_cast
          linarith [hη.1])
        push_cast at this
        linarith)
      (fun x hx hxs => by
        obtain ⟨z, hz1, hz2, -, hz3⟩ := h.exists_rising_vector hd hζ hT hx hxs
        exact ⟨z, hz1, hz2, hz3 w ⟨hw, hw4⟩⟩) (hsf i)
    rw [← (hχ.of_homeomorph a).eulerCharacteristic_eq]
    exact hP.chi_le g hg
  -- the levels at the ends
  have hext (i : ℤ) (hi : i = -1 ∨ i = k + l) {χ : ℤ} (hχ : HasEulerChar ↥(P.levelSlice U i) χ) :
      χ ≤ c := by
    have hleft : P.rim φ' ∩ P.levelSlice U i = {x ∈ P.rim φ' | v x ∈ Icc (i + w) (i + 1 - w)} :=
      Set.ext fun x => and_congr_right fun hx => (and_iff_right hx.1.ge).trans
        (levelFun_eq_iff_left hd hw hw4 hx.1.ge hx.2 i)
    have hright : P.rim ψ' ∩ P.levelSlice U i = {x ∈ P.rim ψ' | v x ∈ Icc (i + w) (i + 1 - w)} :=
      Set.ext fun x => and_congr_right fun hx => (and_iff_right hx.1.ge).trans
        (levelFun_eq_iff_right hd hw hw4 hx.1.ge hx.2 i)
    obtain ⟨a, ha, ha1, ha0⟩ := hend w ⟨hw, h1⟩ i (hsf i) fun f hf hfs hfi hfr => by
      rw [hright] at hfr
      rcases hi with rfl | rfl
      · refine hdb f hf hfs hfi fun z hz => ⟨(hfr hz).1, ?_⟩
        have := (hfr hz).2.2
        push_cast at this
        linarith
      · refine hda f hf hfs hfi fun z hz => ⟨(hfr hz).1, ?_⟩
        have := (hfr hz).2.1
        push_cast at this
        linarith
    rw [hχ.unique ha]
    rcases h.two_le_or hN hP hne hd ⟨hζ, hζ4⟩ hη hT with h' | ⟨h', h''⟩
    · rw [hrim] at h'
      refine (ha1 ?_).trans (by simp only [c]; omega)
      rw [hleft]
      rcases hi with rfl | rfl
      · convert hbelow w ⟨hw, h4⟩ using 3 with x
        refine and_congr_right fun hx => ?_
        have := (hv x hx.1).1
        push_cast
        exact ⟨fun h' => by linarith [h'.2], fun h' => ⟨by linarith, by linarith⟩⟩
      · convert habove w ⟨hw, h5⟩ using 3 with x
        refine and_congr_right fun hx => ?_
        have := (hv x hx.1).2
        push_cast
        exact ⟨fun h' => h'.1, fun h' => ⟨h', by linarith⟩⟩
    · exact (ha0 (fun f hf hfs hfi hfr => h'' f hf hfs hfi fun z hz => (hfr hz).1)
        (hoff h' w ⟨hw, h6⟩)).trans c.cast_nonneg
  -- the other levels
  have hout (i : ℤ) (hi : i ∉ Icc (-1 : ℤ) (k + l)) {χ : ℤ}
      (hχ : HasEulerChar ↥(P.levelSlice U i) χ) : χ ≤ 0 := by
    have hemp : IsEmpty {x | x ∈ P.edge ∧ U x = i + 1 / 2} := (isEmpty_subtype _).2 fun x hx =>
      hi (h.level_mem_Icc hd ⟨hζ, hζ4⟩ hη hT ⟨hw, hw4⟩ hx.1 hx.2)
    obtain ⟨a, ha, hal⟩ := exists_hasEulerChar_levelSlice_le hN hUs ht i (hsf i) (Set.toFinite _)
    rw [hχ.unique ha]
    simpa [range_eq_empty] using hal
  -- the bounds add up to the sum, so they are attained
  let B : ℤ → ℤ := fun i => (if i ∈ Finset.Ico (0 : ℤ) (k + l) then R else 0) +
    ((if i = -1 then (c : ℤ) else 0) + if i = k + l then (c : ℤ) else 0)
  have hB (i : ℤ) {χ : ℤ} (hχ : HasEulerChar ↥(P.levelSlice U i) χ) : χ ≤ B i := by
    simp only [B, Finset.mem_Ico]
    by_cases h1 : i = -1 ∨ i = k + l
    · have := hext i h1 hχ
      split_ifs <;> omega
    · rw [not_or] at h1
      rw [if_neg h1.1, if_neg h1.2, add_zero, add_zero]
      split_ifs with h
      · exact hmid i h hχ
      · exact hout i (fun h' => h ⟨by have := h'.1; omega, by have := h'.2; omega⟩) hχ
  obtain ⟨M, -, hM⟩ := exists_sum_levelSlice hN hUs ht
  have key (i : ℤ) : HasEulerChar ↥(P.levelSlice U i) (B i) := by
    set s := insert i (Finset.Icc (-M : ℤ) M ∪ Finset.Icc (-1 : ℤ) (k + l))
    obtain ⟨χ, hχi, hL⟩ := hM s (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    obtain ⟨a, ha⟩ := hp.isSheet_left.exists_hasEulerChar hN
    obtain ⟨b, hb⟩ := hp.isSheet_right.exists_hasEulerChar hN
    have htot := hL.unique (hsum w ⟨hw, h3⟩ a b ha hb)
    have hs : Finset.Icc (-1 : ℤ) (k + l) ⊆ s :=
      Finset.subset_union_right.trans (Finset.subset_insert _ _)
    have hBs : ∑ i ∈ s, B i = (k + l) * R + 2 * c := by
      simp only [B, Finset.sum_add_distrib]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 ((Finset.Ico_subset_Icc_self.trans
        (Finset.Icc_subset_Icc_left (by norm_num))).trans hs), Finset.sum_const, Int.card_Ico,
        Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (hs (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)),
        if_pos (hs (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)), nsmul_eq_mul,
        show (((k + l : ℤ) - 0).toNat : ℤ) = k + l by omega]
      ring
    have hc : 2 * c ≤ (P.rim φ ∩ P.sutures).ncard := by
      obtain ⟨m, hm⟩ := h.even_ncard
      simp only [c]
      omega
    have hcount := h.count.trans hχ
    rw [ha.eulerCharacteristic_eq, hb.eulerCharacteristic_eq, ← htot] at hcount
    rw [← (Finset.sum_eq_sum_iff_of_le fun i _ => hB i (hχi i)).1
      ((Finset.sum_le_sum fun i _ => hB i (hχi i)).antisymm (by rw [hBs]; linarith))
      i (Finset.mem_insert_self _ _)]
    exact hχi i
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · convert key i
    simp only [B]
    rw [if_pos (Finset.mem_Ico.2 hi), if_neg (by have := hi.1; omega),
      if_neg (by have := hi.2; omega), add_zero, add_zero]
  · convert key i
    simp only [B, Finset.mem_Ico]
    split_ifs <;> omega
  · convert key i
    simp only [B, Finset.mem_Ico]
    rw [mem_Icc] at hi
    split_ifs <;> omega

end FurtherTheorems.ZeroSurgery

end
