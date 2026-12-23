/-
Systems of germs of bands along closed curves and arcs are germs of relative framed links.
-/
import Canon.Lemmas.Skein.RelFibred.Collared
import Canon.Lemmas.Skein.RelFibred.Curves
import Canon.Lemmas.Skein.RelFibred.Span.ThinBand
import Canon.Lemmas.Skein.Relative.GermTube

/-!
# Systems of germs and relative framed links

A system of germs, `Skein.RelFibred.IsGermSystem`, consists of maps of the strip near some closed
curves and arcs, the centre lines.  It is what a relative framed link, `Skein.IsRelLink`, with
closed bands `b` and rectangles `a` looks like near its centre lines.

## Main results

* `Published2.Links.GermSystem.isGermSystem_iff`: the conditions on the centre lines.
* `Published2.Links.GermSystem.exists_isGermSystem`: every relative framed link gives a system of
  germs.
* `Published2.Links.GermSystem.isGermSystem_iff_isRelLinkParam`: smooth bands that are immersed
  along their centre lines and end on framed points form a system of germs exactly when they form
  a relative framed link after they are made narrower.
-/

open Set Skein Skein.KRel Skein.RelFibred
open scoped Manifold ContDiff Topology

namespace Published2.Links.GermSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k n m n₀ : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

omit [T2Space W] [IsManifold I ∞ W] in
/-- Smooth closed bands and smooth rectangles form a system of germs exactly when the closed bands
have period `1`, the centre lines are embedded and pairwise disjoint, and they lie in the interior
except for the ends of the arcs. -/
theorem isGermSystem_iff (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i))
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (a j) (Icc 0 1 ×ˢ Icc (-1) 1)) :
    IsGermSystem I (relGerm b a) (relPer n m) ↔
      (∀ i s t, b i (s + 1, t) = b i (s, t)) ∧
      (∀ i i' s s', b i (s, 0) = b i' (s', 0) → i = i' ∧ ∃ z : ℤ, s' = s + z) ∧
      (∀ i s, I.IsInteriorPoint (b i (s, 0))) ∧
      (∀ j j', ∀ σ ∈ Icc (0 : ℝ) 1, ∀ σ' ∈ Icc (0 : ℝ) 1, a j (σ, 0) = a j' (σ', 0) →
        j = j' ∧ σ = σ') ∧
      (∀ j, ∀ σ ∈ Ioo (0 : ℝ) 1, I.IsInteriorPoint (a j (σ, 0))) ∧
      ∀ i j s, ∀ σ ∈ Icc (0 : ℝ) 1, b i (s, 0) ≠ a j (σ, 0) := by
  have hwb : ∀ i, window (relPer n m) (Fin.castAdd m i) = univ := fun i =>
    window_eq_univ (relPer_castAdd i)
  have hwa : ∀ j, window (relPer n m) (Fin.natAdd n j) = Icc 0 1 := fun j =>
    window_eq_Icc (relPer_natAdd j)
  constructor
  · intro h
    refine ⟨fun i s t => ?_, fun i i' s s' e => ?_, fun i s => ?_, fun j j' σ hσ σ' hσ' e => ?_,
      fun j σ hσ => ?_, fun i j s σ hσ e => ?_⟩
    · simpa using h.periodic (Fin.castAdd m i) (relPer_castAdd i) s t
    · obtain ⟨hi, hs⟩ := h.sameParam (Fin.castAdd m i) (Fin.castAdd m i') s (hwb i ▸ mem_univ _) s'
        (hwb i' ▸ mem_univ _) (by simpa using e)
      exact ⟨by simpa using hi, hs.elim (fun hs => ⟨0, by simpa using hs⟩) And.right⟩
    · simpa using h.isInteriorPoint (Fin.castAdd m i) s (hwb i ▸ mem_univ _) (.inl (by simp))
    · obtain ⟨hj, hs⟩ := h.sameParam (Fin.natAdd n j) (Fin.natAdd n j') σ (hwa j ▸ hσ) σ'
        (hwa j' ▸ hσ') (by simpa using e)
      exact ⟨by simpa using hj, hs.elim Eq.symm fun hs => by simp at hs⟩
    · simpa using h.isInteriorPoint (Fin.natAdd n j) σ (hwa j ▸ Ioo_subset_Icc_self hσ) (.inr hσ)
    · have := (h.sameParam (Fin.castAdd m i) (Fin.natAdd n j) s (hwb i ▸ mem_univ _) σ (hwa j ▸ hσ)
        (by simpa using e)).1
      simp [Fin.ext_iff] at this
      omega
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨fun x hx s t => ?_, fun x σ hσ hx => ?_, fun x y σ hσ σ' hσ' e => ?_,
      fun x σ hσ hx => ?_⟩
    · induction x using Fin.addCases with
      | left i => simpa using h1 i s t
      | right j => simp at hx
    · induction x using Fin.addCases with
      | left i => simpa using (hb i).contMDiffAt
      | right j =>
        rw [relGerm_natAdd]
        exact (ha j).contMDiffAt (prod_mem_nhds (Icc_mem_nhds_iff.2 (by simpa using hx))
          (Icc_mem_nhds (by norm_num) one_pos))
    · induction x using Fin.addCases with
      | left i =>
        induction y using Fin.addCases with
        | left i' =>
          obtain ⟨rfl, hz⟩ := h2 i i' σ σ' (by simpa using e)
          exact ⟨rfl, .inr ⟨relPer_castAdd i, hz⟩⟩
        | right j => exact (h6 i j σ σ' (hwa j ▸ hσ') (by simpa using e)).elim
      | right j =>
        induction y using Fin.addCases with
        | left i => exact (h6 i j σ' σ (hwa j ▸ hσ) (by simpa using e.symm)).elim
        | right j' =>
          obtain ⟨rfl, rfl⟩ := h4 j j' σ (hwa j ▸ hσ) σ' (hwa j' ▸ hσ') (by simpa using e)
          exact sameParam_self _ _ _
    · induction x using Fin.addCases with
      | left i => simpa using h3 i σ
      | right j => simpa using h5 j σ (by simpa using hx)

/-- **Systems of germs are the germs of relative framed links.**  Let closed bands `b` and
rectangles `a` be smooth and immersed along their centre lines, and let the rectangles near their
two ends be those of some relative framed link.  They form a system of germs exactly when they
parametrise a relative framed link after they are made narrower between the ends. -/
theorem isGermSystem_iff_isRelLinkParam {b₀ : Fin n₀ → ℝ × ℝ → W} {a₀ : Fin m → ℝ × ℝ → W}
    (h₀ : IsRelLinkParam I univ ξ b₀ a₀) {δ : ℝ} (hδ : 0 < δ)
    (he : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, p.1 ≤ δ ∨ 1 - δ ≤ p.1 → a j p = a₀ j p)
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i))
    (hb' : ∀ i s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0)))
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (a j) (Icc 0 1 ×ˢ Icc (-1) 1))
    (ha' : ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j) (Icc 0 1 ×ˢ Icc (-1) 1) (σ, 0))) :
    IsGermSystem I (relGerm b a) (relPer n m) ↔ ∃ c w, IsTaper c w ∧
      IsRelLinkParam I univ ξ (thinBand c b) (narrowArc (fun _ => w) a) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, one_pos.le⟩
  rw [isGermSystem_iff hb ha]
  have g₀ := h₀.isRelLinkParamOn δ
  have hD : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, p ∈ rectNear δ 1 := fun p hp =>
    ⟨hp, .inl (abs_le.2 hp.2)⟩
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    -- the centre lines away from the ends of the arcs lie in the interior
    let K : Set W := (⋃ i, b i '' (Icc 0 1 ×ˢ {0})) ∪ ⋃ j, a j '' (Icc δ (1 - δ) ×ˢ {0})
    have hKb : ∀ i s, b i (s, 0) ∈ K := fun i s => by
      obtain ⟨s', hs', e⟩ := Function.Periodic.exists_mem_Ico₀
        (f := fun s => b i (s, 0)) (fun s => h1 i s 0) one_pos s
      exact .inl (mem_iUnion.2 ⟨i, (s', 0), ⟨Ico_subset_Icc_self hs', rfl⟩, e.symm⟩)
    have hKa : ∀ j, ∀ σ ∈ Icc δ (1 - δ), a j (σ, 0) ∈ K := fun j σ hσ =>
      .inr (mem_iUnion.2 ⟨j, (σ, 0), ⟨hσ, rfl⟩, rfl⟩)
    have hK : IsCompact K := (isCompact_iUnion fun i =>
      (isCompact_Icc.prod isCompact_singleton).image (hb i).continuous).union
        (isCompact_iUnion fun j => (isCompact_Icc.prod isCompact_singleton).image_of_continuousOn
          ((ha j).continuousOn.mono (prod_mono (Icc_subset_Icc hδ.le (by linarith))
            (singleton_subset_iff.2 h0))))
    have hKI : ∀ x ∈ K, I.IsInteriorPoint x := by
      rintro x (hx | hx)
      · obtain ⟨i, ⟨s, t⟩, ⟨-, rfl⟩, rfl⟩ := mem_iUnion.1 hx
        exact h3 i s
      · obtain ⟨j, ⟨σ, t⟩, ⟨hσ, rfl⟩, rfl⟩ := mem_iUnion.1 hx
        exact h5 j σ ⟨hδ.trans_le hσ.1, hσ.2.trans_lt (by linarith)⟩
    -- smaller collars miss them
    have hcol : ∃ ε > 0, ε < δ ∧ ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        p.1 ≤ ε ∨ 1 - ε ≤ p.1 → a₀ j p ∉ K := by
      have hsub : ({0, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
        prod_mono (by simp [insert_subset_iff]) subset_rfl
      have hη := fun j => exists_pos_forall_rect_mem (g := fun _ => a₀ j)
        ((g₀.contMDiffOn j).continuousOn.comp continuous_snd.continuousOn fun q hq => hq.2)
        hK.isClosed.isOpen_compl (((toFinite {0, 1}).isCompact).prod isCompact_Icc) hsub
        fun _ _ p hp hx => (mem_diff_regionBoundary_iff.2 ⟨by simp, hKI _ hx⟩).2
          ((g₀.arc_mem j p (hD p (hsub hp))).2.2 hp.1)
      choose η hη hηK using hη
      obtain ⟨η', hη', hle⟩ := NormalBand.exists_pos_forall_le η hη
      refine ⟨min (δ / 2) (η' / 2), by positivity, (min_le_left _ _).trans_lt (half_lt_self hδ),
        fun j p hp hc => ?_⟩
      have hmin := min_le_right (δ / 2) (η' / 2)
      have hlt := half_lt_self hη'
      rcases hc with hc | hc
      · refine hηK j 0 ⟨le_rfl, zero_le_one⟩ p hp (0, p.2) ⟨.inl rfl, hp.2⟩ ?_
        rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hp.1.1,
          max_eq_left hp.1.1]
        linarith [hle j]
      · refine hηK j 0 ⟨le_rfl, zero_le_one⟩ p hp (1, p.2) ⟨.inr rfl, hp.2⟩ ?_
        have h1 := sub_nonneg.2 hp.1.2
        rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_sub_comm, abs_of_nonneg h1, max_eq_left h1]
        linarith [hle j]
    obtain ⟨ε, hε, hεδ, hεK⟩ := hcol
    have ht0 : ∀ t : ℝ, |t| ≤ 0 → t = 0 := fun t => abs_nonpos_iff.1
    have hea : ∀ j, ∀ p ∈ rectNear ε 0, p.1 ≤ ε ∨ 1 - ε ≤ p.1 → a j p = a₀ j p := fun j p hp h =>
      he j p hp.1 (h.imp (·.trans hεδ.le) fun h => by linarith)
    have hline : ∀ j j', ∀ p ∈ rectNear ε 0, ∀ p' ∈ rectNear ε 0, p'.2 = 0 → a j p = a j' p' →
        j = j' ∧ p = p' := by
      rintro j j' ⟨σ, t⟩ hp ⟨σ', _⟩ hp' rfl e
      rcases hp.2 with ht | hc
      · obtain rfl := ht0 t ht
        obtain ⟨hj, rfl⟩ := h4 j j' σ hp.1.1 σ' hp'.1.1 e
        exact ⟨hj, rfl⟩
      by_cases hσ : σ' ∈ Icc δ (1 - δ)
      · exact (hεK j _ hp.1 hc (hea j _ hp hc ▸ e ▸ hKa j' σ' hσ)).elim
      · have hσ' : σ' ≤ δ ∨ 1 - δ ≤ σ' := by
          by_contra h
          exact hσ ⟨(not_le.1 fun h' => h (.inl h')).le, (not_le.1 fun h' => h (.inr h')).le⟩
        rw [hea j _ hp hc, he j' _ hp'.1 hσ'] at e
        exact g₀.arc_injective j j' _ (hD _ hp.1) _ (hD _ hp'.1) e
    have hg : IsRelLinkParamOn I univ ξ ε 0 b a := by
      refine ⟨hb, h1, fun i s t ht => ht0 t ht ▸ hb' i s, fun i i' s t s' t' ht ht' e => ?_,
        fun i s t ht => ⟨by simp, ht0 t ht ▸ h3 i s⟩, ha, fun j p hp => ?_,
        fun j j' p hp p' hp' e => ?_, fun i j s t ht p hp e => ?_, fun j p hp => ?_, fun j => ?_,
        fun i => ?_⟩
      · obtain rfl := ht0 t ht
        obtain rfl := ht0 t' ht'
        obtain ⟨hi, hz⟩ := h2 i i' s s' e
        exact ⟨hi, rfl, hz⟩
      · rcases hp.2 with ht | hc
        · obtain ⟨σ, t⟩ := p
          obtain rfl := ht0 t ht
          exact ha' j σ hp.1.1
        · have hev : a j =ᶠ[𝓝[Icc 0 1 ×ˢ Icc (-1) 1] p] a₀ j := by
            have hU : IsOpen ({q : ℝ × ℝ | q.1 < δ} ∪ {q | 1 - δ < q.1}) :=
              (isOpen_lt continuous_fst continuous_const).union
                (isOpen_lt continuous_const continuous_fst)
            filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds
              (hc.imp (·.trans_lt hεδ) fun h => (by linarith : 1 - δ < p.1)))] with q hq hq'
            exact he j q hq (hq'.imp le_of_lt le_of_lt)
          rw [hev.mfderivWithin_eq (hea j p hp hc)]
          exact g₀.injective_mfderivWithin j p (hD p hp.1)
      · rcases hp.2 with ht | hc
        · exact (hline j' j p' hp' p hp (ht0 _ ht) e.symm).imp Eq.symm Eq.symm
        rcases hp'.2 with ht | hc'
        · exact hline j j' p hp p' hp' (ht0 _ ht) e
        · rw [hea j _ hp hc, hea j' _ hp' hc'] at e
          exact g₀.arc_injective j j' _ (hD _ hp.1) _ (hD _ hp'.1) e
      · obtain rfl := ht0 t ht
        rcases hp.2 with ht | hc
        · obtain ⟨σ, t⟩ := p
          obtain rfl := ht0 t ht
          exact h6 i j s σ hp.1.1 e
        · exact hεK j p hp.1 hc (hea j p hp hc ▸ e ▸ hKb i s)
      · rcases hp.2 with ht | hc
        · obtain ⟨σ, t⟩ := p
          obtain rfl := ht0 t ht
          by_cases hσ : σ ∈ Ioo (0 : ℝ) 1
          · exact ⟨mem_univ _, fun h => ((mem_diff_regionBoundary_iff.2 ⟨by simp, h5 j σ hσ⟩).2
              h).elim, fun h => h.elim (fun h => (hσ.1.ne' h).elim) fun h => (hσ.2.ne h).elim⟩
          · have hc : σ ≤ ε ∨ 1 - ε ≤ σ := by
              by_contra h
              exact hσ ⟨hε.trans (not_le.1 fun h' => h (.inl h')),
                (not_le.1 fun h' => h (.inr h')).trans (by linarith)⟩
            exact hea j _ hp hc ▸ g₀.arc_mem j _ (hD _ hp.1)
        · exact hea j p hp hc ▸ g₀.arc_mem j p (hD p hp.1)
      · obtain ⟨i, i', h⟩ := g₀.ends j
        refine ⟨i, i', fun t ht => ?_⟩
        rw [he j (0, t) ⟨⟨le_rfl, zero_le_one⟩, ht⟩ (.inl hδ.le),
          he j (1, t) ⟨⟨zero_le_one, le_rfl⟩, ht⟩ (.inr (by linarith))]
        exact h t ht
      · obtain ⟨j, h⟩ := g₀.surjective i
        refine ⟨j, ?_⟩
        rwa [he j (0, 0) ⟨⟨le_rfl, zero_le_one⟩, h0⟩ (.inl hδ.le),
          he j (1, 0) ⟨⟨zero_le_one, le_rfl⟩, h0⟩ (.inr (by linarith))]
    obtain ⟨w, hw, hgw⟩ := exists_pos_forall_isRelLinkParamOn (I := I) (b := fun _ => b)
      (a := fun _ => a) (fun i => (hb i).comp contDiff_snd.contMDiff) (fun j => (ha j).comp
        contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2) hε fun _ _ => hg
    have hc := isTaper_collarTaper hε (lt_min hw one_pos) (min_le_right w 1)
    exact ⟨_, _, hc, (hgw 0 ⟨le_rfl, zero_le_one⟩).isRelLinkParam_narrow hc (min_le_left _ _)
      fun σ _ h h' => (collarTaper_eq hε h.le h'.le).trans_le (min_le_left _ _)⟩
  · rintro ⟨c, w, hw, h⟩
    have g := h.isRelLinkParamOn 0
    have hD' : ∀ σ ∈ Icc (0 : ℝ) 1, ((σ, 0) : ℝ × ℝ) ∈ rectNear 0 1 := fun σ hσ =>
      ⟨⟨hσ, h0⟩, .inl (by simp)⟩
    have h1 : |(0 : ℝ)| ≤ 1 := by simp
    have hbc : ∀ i s, b i (s, 0) = thinBand c b i (s, 0) := fun i s => by simp [thinBand_apply]
    have hac : ∀ j σ, a j (σ, 0) = narrowArc (fun _ => w) a j (σ, 0) := fun j σ => by
      simp [narrowArc_apply]
    refine ⟨fun i s t => ?_, fun i i' s s' e => ?_, fun i s => ?_, fun j j' σ hσ σ' hσ' e => ?_,
      fun j σ hσ => ?_, fun i j s σ hσ e => ?_⟩
    · simpa [thinBand_apply, mul_div_cancel₀ _ hw.pos.ne'] using g.periodic i s (t / c)
    · rw [hbc, hbc] at e
      obtain ⟨hi, -, hz⟩ := g.band_injective i i' s 0 s' 0 h1 h1 e
      exact ⟨hi, hz⟩
    · exact hbc i s ▸ (g.band_mem i s 0 h1).2
    · rw [hac, hac] at e
      exact (g.arc_injective j j' _ (hD' σ hσ) _ (hD' σ' hσ') e).imp_right (congrArg Prod.fst)
    · have hm := g.arc_mem j _ (hD' σ (Ioo_subset_Icc_self hσ))
      rw [← hac] at hm
      exact (mem_diff_regionBoundary_iff.1 ⟨hm.1, fun h => (hm.2.1 h).elim hσ.1.ne' hσ.2.ne⟩).2
    · rw [hbc, hac] at e
      exact g.band_ne_arc i j s 0 h1 _ (hD' σ hσ) e

/-- Every relative framed link is the union of bands that form a system of germs. -/
theorem exists_isGermSystem {L : Set W} (h : IsRelLink I univ ξ L) :
    ∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W), L = bandSet b ∪ arcSet a ∧
      IsGermSystem I (relGerm b a) (relPer n m) := by
  obtain ⟨n, m, b, a, ⟨⟨_, -, h⟩, -⟩, rfl⟩ := h
  have g := h.isRelLinkParamOn 0
  have h1 : |(0 : ℝ)| ≤ 1 := by simp
  refine ⟨n, m, b, a, rfl, (isGermSystem_iff_isRelLinkParam h one_pos (fun _ _ _ _ => rfl)
    g.contMDiff (fun i s => g.injective_mfderiv i s 0 h1) g.contMDiffOn
    fun j σ hσ => g.injective_mfderivWithin j _ ⟨⟨hσ, by simp⟩, .inl h1⟩).2
      ⟨1, fun _ => 1, isTaper_one, ?_⟩⟩
  convert h
  · exact thinBand_one b
  · exact funext fun j => funext fun q => by simp [narrowArc]

end Published2.Links.GermSystem
