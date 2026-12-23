import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.SlabComplement

/-!
# Extending a band by collars of its two sides

A band is a product neighbourhood `F × [-1, 1]` of a compact space `F`. If its two sides have
collars in what is left off the band, the band extends to an open product neighbourhood `F × ℝ`.

## Main results

* `Published2.Links.Manifold3.exists_isOpenEmbedding_extend`
-/

open Set Topology

namespace Published2.Links.Manifold3

open Canon (faceLevel)

/-- The half line, squeezed into an interval. -/
noncomputable def squeeze (u : ℝ) : Ico (0 : ℝ) (1 / 4) :=
  ⟨max u 0 / (4 * (1 + max u 0)), by positivity, by
    have h : 0 ≤ max u 0 := le_max_right _ _
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith⟩

theorem continuous_squeeze : Continuous squeeze := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.div (by fun_prop) (by fun_prop) fun u ↦ ?_
  have h : 0 ≤ max u 0 := le_max_right _ _
  positivity

theorem squeeze_zero : squeeze 0 = ⟨0, by norm_num⟩ := by
  simp [squeeze]

theorem squeeze_lt_squeeze {u v : ℝ} (hu : 0 ≤ u) (h : u < v) : squeeze u < squeeze v := by
  have hv : 0 ≤ v := hu.trans h.le
  rw [← Subtype.coe_lt_coe]
  simp only [squeeze, max_eq_left hu, max_eq_left hv]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem exists_squeeze_eq (a : Ico (0 : ℝ) (1 / 4)) : ∃ u, 0 ≤ u ∧ squeeze u = a := by
  obtain ⟨a, h0, h1⟩ := a
  have h : 0 < 1 - 4 * a := by linarith
  refine ⟨4 * a / (1 - 4 * a), by positivity, Subtype.ext ?_⟩
  simp only [squeeze, max_eq_left (by positivity : 0 ≤ 4 * a / (1 - 4 * a))]
  field_simp
  ring

/-- A band whose two sides have collars extends to an open product neighbourhood. -/
theorem exists_isOpenEmbedding_extend {F W : Type*} [TopologicalSpace F] [CompactSpace F]
    [TopologicalSpace W] [T2Space W] {band : F × Icc (-1 : ℝ) 1 → W} (hb : IsEmbedding band)
    (hB : IsClosed (band '' {q | |(q.2 : ℝ)| < 1})ᶜ)
    {H : (F × Bool) × Ico (0 : ℝ) (1 / 4) → ↥(band '' {q | |(q.2 : ℝ)| < 1})ᶜ}
    (hH : IsOpenEmbedding H)
    (hH0 : ∀ x b, (H ((x, b), ⟨0, by norm_num⟩) : W) = band (x, faceLevel b)) :
    ∃ c : F × ℝ → W, IsOpenEmbedding c ∧
      ∀ q : F × Icc (-1 : ℝ) 1, c (q.1, q.2) = band q := by
  classical
  have h11 : (-1 : ℝ) ≤ 1 := by norm_num
  let c : F × ℝ → W := fun p ↦ if p.2 ≤ 1 then
      (if -1 ≤ p.2 then band (p.1, projIcc (-1) 1 h11 p.2)
        else H ((p.1, false), squeeze (-1 - p.2)))
    else H ((p.1, true), squeeze (p.2 - 1))
  have hmid : ∀ q : F × Icc (-1 : ℝ) 1, c (q.1, q.2) = band q := fun q ↦ by
    simp only [c, q.2.2.1, q.2.2.2, if_true, projIcc_val]
  have hout : ∀ x t, 1 ≤ |t| → c (x, t) = H ((x, decide (0 < t)), squeeze (|t| - 1)) := by
    intro x t ht
    rcases le_abs.1 ht with h | h
    · rcases h.eq_or_lt with rfl | h
      · have := hmid (x, ⟨1, by norm_num⟩)
        simp only at this
        rw [this, show |(1 : ℝ)| - 1 = 0 by simp, squeeze_zero]
        simpa [faceLevel] using (hH0 x true).symm
      · have h0 : 0 < t := by linarith
        simp [c, h.not_ge, h0, abs_of_pos h0]
    · have h0 : t < 0 := by linarith
      rcases h.eq_or_lt with h | h
      · obtain rfl : t = -1 := by linarith
        have := hmid (x, ⟨-1, by norm_num⟩)
        simp only at this
        rw [this, show |(-1 : ℝ)| - 1 = 0 by simp, squeeze_zero,
          decide_eq_false (by norm_num : ¬(0 : ℝ) < -1)]
        simpa [faceLevel] using (hH0 x false).symm
      · have h1 : ¬ -1 ≤ t := by linarith
        have h2 : t ≤ 1 := by linarith
        simp only [c, h1, h2, if_true, if_false, abs_of_neg h0, not_lt.2 h0.le, decide_false]
        rw [show -1 - t = -t - 1 by ring]
  have hc : Continuous c := by
    refine Continuous.if_le (Continuous.if_le ?_ ?_ continuous_const continuous_snd ?_) ?_
      continuous_snd continuous_const ?_
    · exact hb.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
    · exact continuous_subtype_val.comp (hH.continuous.comp
        ((continuous_fst.prodMk continuous_const).prodMk (continuous_squeeze.comp (by fun_prop))))
    · rintro ⟨x, t⟩ h
      obtain rfl : -1 = t := h
      rw [projIcc_left, sub_self, squeeze_zero, hH0]
      rfl
    · exact continuous_subtype_val.comp (hH.continuous.comp
        ((continuous_fst.prodMk continuous_const).prodMk (continuous_squeeze.comp (by fun_prop))))
    · rintro ⟨x, t⟩ h
      obtain rfl : t = 1 := h
      simp only [h11, if_true]
      rw [projIcc_right, sub_self, squeeze_zero, hH0]
      rfl
  have hin : ∀ x t, |t| < 1 → c (x, t) ∈ band '' {q | |(q.2 : ℝ)| < 1} := fun x t ht ↦
    ⟨(x, ⟨t, abs_le.1 ht.le⟩), ht, (hmid _).symm⟩
  have hinj : Function.Injective c := by
    rintro ⟨x, t⟩ ⟨x', t'⟩ h
    rcases lt_or_ge |t| 1 with ht | ht <;> rcases lt_or_ge |t'| 1 with ht' | ht'
    · have h' := hb.injective ((hmid (x, ⟨t, abs_le.1 ht.le⟩)).symm.trans
        (h.trans (hmid (x', ⟨t', abs_le.1 ht'.le⟩))))
      exact Prod.ext (congrArg Prod.fst h' :) (congrArg (fun q ↦ (q.2 : ℝ)) h' :)
    · have := hin x t ht
      rw [h, hout x' t' ht'] at this
      exact absurd this (H _).2
    · have := hin x' t' ht'
      rw [← h, hout x t ht] at this
      exact absurd this (H _).2
    · rw [hout x t ht, hout x' t' ht'] at h
      have h' := hH.injective (Subtype.ext h)
      simp only [Prod.mk.injEq, decide_eq_decide] at h'
      obtain ⟨⟨rfl, hs⟩, ha⟩ := h'
      have habs : |t| = |t'| := by
        rcases lt_trichotomy |t| |t'| with hlt | heq | hlt
        · exact absurd ha (squeeze_lt_squeeze (by linarith) (by linarith)).ne
        · exact heq
        · exact absurd ha (squeeze_lt_squeeze (by linarith) (by linarith)).ne'
      rcases abs_eq_abs.1 habs with rfl | rfl
      · rfl
      · rcases lt_trichotomy t' 0 with h0 | rfl | h0
        · exact absurd (hs.1 (by linarith)) h0.not_gt
        · simp
        · exact absurd (hs.2 h0) (by linarith)
  have hopen : ∀ r, 1 < r → IsOpen (c '' {p | |p.2| < r}) := by
    intro r hr
    rw [← isClosed_compl_iff]
    convert hB.isClosedEmbedding_subtypeVal.isClosedMap _
      (hH.isOpenMap _ (isOpen_lt continuous_snd continuous_const :
        IsOpen {q : (F × Bool) × Ico (0 : ℝ) (1 / 4) |
          q.2 < squeeze (r - 1)})).isClosed_compl using 1
    ext y
    constructor
    · intro hy
      refine ⟨⟨y, ?_⟩, ?_, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact hy ⟨(q.1, q.2), hq.trans hr, hmid q⟩
      · rintro ⟨⟨⟨x, b⟩, a⟩, (ha : a < squeeze (r - 1)), hya⟩
        obtain ⟨u, hu, rfl⟩ := exists_squeeze_eq a
        have hu' : u < r - 1 := by
          by_contra hle
          rcases (not_lt.1 hle).eq_or_lt with rfl | hlt
          · exact lt_irrefl _ ha
          · exact lt_asymm ha (squeeze_lt_squeeze (by linarith) hlt)
        refine hy ⟨(x, if b then 1 + u else -(1 + u)), ?_, ?_⟩
        · cases b
          · simp only [Bool.false_eq_true, if_false, mem_ofPred_eq, abs_neg]
            rw [abs_of_nonneg (by linarith)]
            linarith
          · simp only [if_true, mem_ofPred_eq]
            rw [abs_of_nonneg (by linarith)]
            linarith
        · have hy' : y = H ((x, b), squeeze u) := (congrArg Subtype.val hya).symm
          rw [hy']
          cases b
          · rw [if_neg (by simp), hout _ _ (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith),
              abs_neg, abs_of_nonneg (by linarith), add_sub_cancel_left,
              decide_eq_false (by linarith)]
          · rw [if_pos rfl, hout _ _ (by rw [abs_of_nonneg (by linarith)]; linarith),
              abs_of_nonneg (by linarith), add_sub_cancel_left, decide_eq_true (by linarith)]
    · rintro ⟨z, hz, rfl⟩ ⟨⟨x, t⟩, ht, hxt⟩
      rcases lt_or_ge |t| 1 with h | h
      · exact z.2 (hxt ▸ hin x t h)
      · rw [hout x t h] at hxt
        exact hz ⟨_, squeeze_lt_squeeze (by linarith) (by linarith [show |t| < r from ht]),
          Subtype.ext hxt⟩
  refine ⟨c, .of_continuous_injective_isOpenMap hc hinj fun O hO ↦ ?_, hmid⟩
  have hO' : c '' O = ⋃ r ∈ Ioi (1 : ℝ),
      (c '' {p | |p.2| < r} \ c '' ({p | |p.2| ≤ r} \ O)) := by
    ext y
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨|p.2| + 2, by simp; linarith [abs_nonneg p.2], ⟨p, by simp, rfl⟩, ?_⟩
      rintro ⟨q, hq, h⟩
      exact hq.2 (hinj h ▸ hp)
    · rintro ⟨r, -, ⟨p, hp, rfl⟩, h⟩
      exact ⟨p, by_contra fun hpO ↦ h ⟨p, ⟨(show |p.2| < r from hp).le, hpO⟩, rfl⟩, rfl⟩
  rw [hO']
  refine isOpen_biUnion fun r hr ↦ (hopen r hr).sdiff (IsCompact.isClosed ?_)
  have hcpt : IsCompact {p : F × ℝ | |p.2| ≤ r} := by
    have : {p : F × ℝ | |p.2| ≤ r} = univ ×ˢ Icc (-r) r := by
      ext p
      simp [abs_le]
    rw [this]
    exact isCompact_univ.prod isCompact_Icc
  exact (hcpt.diff hO).image hc

end Published2.Links.Manifold3
