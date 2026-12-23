/-
Every orbit of the field of a presentation crosses one of the cuts or stays at a centre.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Field
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Shell

/-!
# The middle of a presentation

The closing set is kept forwards and taken into the second hollow ball, the shells of the two
hollow balls are crossed to their cuts, and in a handle only the centre is never left; so every
point is below the lower cut, above the upper one, a centre, or on an orbit crossing a cut.

## Main results

* `HandleCalculus.Presentation.Data.Model.mapsTo_C`;
* `HandleCalculus.Presentation.Data.Model.cases`.
-/

noncomputable section

open Set Metric Filter Function Canon
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Kirby (secondCoord hollowBall)
open HandleCalculus.HollowModel (hollowFun mem_hollowBall_iff openHollow barrier
  contDiff_hollowFun)
open HandleCalculus.HollowCut (cutFun IsCutData contDiff_cutFun)

namespace HandleCalculus.Presentation

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M] {o : Manifold.Orientation (𝓡 4) M} {m k : ℕ}
  {t : Fin m → Circle × closedBall (0 : ℂ) 1 → S3} {c : Fin k → ℂ} {ε : ℝ}
  {D : Data M o t c ε}

namespace Data.Model

variable (Φ : D.Model)

omit [T2Space M] [CompactSpace M] in
theorem continuous_orbit (x : M) : Continuous fun s => Φ.φ s x :=
  Φ.isFlow.continuous.comp (continuous_id.prodMk continuous_const)

omit [T2Space M] [CompactSpace M] in
/-- Below the lower cut or on it one is in the open hollow ball. -/
theorem low_le_subset : {x | Φ.low x ≤ 0} ⊆ D.g '' openHollow c ε := by
  rw [Φ.low_set]
  refine image_mono fun q hq a => ?_
  have h := Φ.isCutData.setOf_le_subset hq
  rcases a with _ | i
  · exact sub_neg.2 ((sq_lt_one_iff₀ (norm_nonneg _)).2 h.1)
  · exact sub_neg.2 (pow_lt_pow_left₀ (h.2 i) D.config.2.1.le two_ne_zero)

omit [T2Space M] [CompactSpace M] in
/-- Above the upper cut or on it one is in the second open hollow ball. -/
theorem high_ge_subset : {x | 0 ≤ Φ.high x} ⊆ D.k '' openHollow D.c' D.ε' := by
  rw [Φ.high_set]
  refine image_mono fun q hq a => ?_
  have h := Φ.isCutData'.setOf_le_subset hq
  rcases a with _ | i
  · exact sub_neg.2 ((sq_lt_one_iff₀ (norm_nonneg _)).2 h.1)
  · exact sub_neg.2 (pow_lt_pow_left₀ (h.2 i) D.config'.2.1.le two_ne_zero)

/-- The orbit of a point crosses one of the cuts. -/
def Crosses (x : M) : Prop := ∃ s, Φ.low (Φ.φ s x) = 0 ∨ Φ.high (Φ.φ s x) = 0

omit [T2Space M] [CompactSpace M] in
/-- A point whose orbit gets below the lower cut is below it or crosses. -/
theorem neg_or_crosses {x : M} {s : ℝ} (hs : Φ.low (Φ.φ s x) ≤ 0) :
    Φ.low x < 0 ∨ Φ.Crosses x := by
  refine (lt_or_ge (Φ.low x) 0).imp_right fun h => ?_
  obtain ⟨r, -, hr⟩ := intermediate_value_uIcc (a := s) (b := 0)
    (Φ.isFlowCut_low.contMDiff.continuous.comp (Φ.continuous_orbit x)).continuousOn
    (show (0 : ℝ) ∈ uIcc (Φ.low (Φ.φ s x)) (Φ.low (Φ.φ 0 x)) from
      Icc_subset_uIcc ⟨hs, by rwa [Φ.isFlow.map_zero]⟩)
  exact ⟨r, Or.inl hr⟩

omit [T2Space M] [CompactSpace M] in
/-- A point whose orbit gets above the upper cut is above it or crosses. -/
theorem pos_or_crosses {x : M} {s : ℝ} (hs : 0 ≤ Φ.high (Φ.φ s x)) :
    0 < Φ.high x ∨ Φ.Crosses x := by
  refine (lt_or_ge 0 (Φ.high x)).imp_right fun h => ?_
  obtain ⟨r, -, hr⟩ := intermediate_value_uIcc (a := 0) (b := s)
    (Φ.isFlowCut_high.contMDiff.continuous.comp (Φ.continuous_orbit x)).continuousOn
    (show (0 : ℝ) ∈ uIcc (Φ.high (Φ.φ 0 x)) (Φ.high (Φ.φ s x)) from
      Icc_subset_uIcc ⟨by rwa [Φ.isFlow.map_zero], hs⟩)
  exact ⟨r, Or.inr hr⟩

omit [CompactSpace M] in
/-- From the hollow ball the orbit gets below the lower cut. -/
theorem exists_low_le {q : E4} (hq : q ∈ hollowBall (range c) ε) :
    ∃ s, Φ.low (Φ.φ s (D.g q)) ≤ 0 := by
  by_cases h0 : cutFun c Φ.μ Φ.ν Φ.ρ q ≤ 0
  · exact ⟨0, by rw [Φ.isFlow.map_zero]; exact Φ.low_set.ge (mem_image_of_mem D.g h0)⟩
  obtain ⟨s, -, hs⟩ := exists_nonpos_crossing (ℓ := Φ.ℓ) D.config D.ginv_spec Φ.contMDiff_X
    Φ.isFlow Φ.isFlowCut_low.contMDiff.continuous Φ.low_set Φ.low_level
    (fun q' hq' a => by
      have h := Φ.isCutData.setOf_le_subset hq'
      rcases a with _ | i
      · exact sub_neg.2 ((sq_lt_one_iff₀ (norm_nonneg _)).2 h.1)
      · exact sub_neg.2 (pow_lt_pow_left₀ (h.2 i) D.config.2.1.le two_ne_zero))
    contDiff_cutFun.continuous Φ.ball_pos Φ.barrier_pos hq (not_le.1 h0).le
  exact ⟨s, hs.le⟩

omit [CompactSpace M] in
/-- From the second hollow ball the orbit gets above the upper cut. -/
theorem exists_high_ge {q : E4} (hq : q ∈ hollowBall (range D.c') D.ε') :
    ∃ s, 0 ≤ Φ.high (Φ.φ s (D.k q)) := by
  by_cases h0 : cutFun D.c' Φ.μ' Φ.ν' Φ.ρ' q ≤ 0
  · exact ⟨0, by rw [Φ.isFlow.map_zero]; exact Φ.high_set.ge (mem_image_of_mem D.k h0)⟩
  obtain ⟨s, -, hs⟩ := exists_nonpos_crossing (ℓ := Φ.ℓ') (h := fun x => -Φ.high x)
    (cut := cutFun D.c' Φ.μ' Φ.ν' Φ.ρ') D.config' D.kinv_spec Φ.contMDiff_X.neg_section
    Φ.isFlow.reverse Φ.isFlowCut_high.contMDiff.continuous.neg
    (by simpa using Φ.high_set) (by simpa using Φ.high_level)
    (fun q' hq' a => by
      have h := Φ.isCutData'.setOf_le_subset hq'
      rcases a with _ | i
      · exact sub_neg.2 ((sq_lt_one_iff₀ (norm_nonneg _)).2 h.1)
      · exact sub_neg.2 (pow_lt_pow_left₀ (h.2 i) D.config'.2.1.le two_ne_zero))
    contDiff_cutFun.continuous
    (fun p hp a ha => (neg_pos.2 (Φ.top_neg p hp a ha)).trans_eq (map_neg _ _).symm)
    (fun p hp hp0 => (neg_pos.2 (Φ.barrier_neg p hp hp0)).trans_eq (map_neg _ _).symm) hq
    (not_le.1 h0).le
  exact ⟨-s, le_of_eq (neg_eq_zero.1 hs).symm⟩

omit [CompactSpace M] in
/-- The closing set is kept forwards. -/
theorem mapsTo_C {s : ℝ} (hs : 0 ≤ s) : MapsTo (Φ.φ s) D.C D.C := by
  intro x hx
  by_contra hout
  obtain ⟨T, hT0, -, hT, hfr⟩ := exists_exit Φ.isFlow D.isClosed_C hx hs hout
  have hy : Φ.φ T x ∈ D.C := hT T ⟨hT0, le_rfl⟩
  have hev : ∀ᶠ r in 𝓝[>] T, Φ.φ r x ∉ range D.φ := by
    rw [D.copy.range_eq]
    have hball : ∀ᶠ r in 𝓝[>] T, Φ.φ r x ∉ D.g '' hollowBall (range c) ε := by
      by_cases h : Φ.φ T x ∈ D.g '' hollowBall (range c) ε
      · obtain ⟨p, hp, hpe⟩ := h
        obtain ⟨a, ha⟩ : ∃ a, hollowFun c ε a p = 0 := by
          by_contra hne
          push Not at hne
          exact D.notMem_C (fun a => ((mem_hollowBall_iff D.config.2.1).1 hp a).lt_of_ne (hne a))
            (hpe ▸ hy)
        have hmem := mem_image_of_mem D.g (D.ginv_spec.subset hp)
        have hev := (eventually_lt_of_rate_pos (x := x) Φ.isFlow (T := T) (f := D.ballFun a)
          (by rw [← hpe]
              exact ((D.contMDiffOn_ballFun a _ hmem).contMDiffAt
                (D.ginv_spec.isOpen_image.mem_nhds hmem)).mdifferentiableAt one_ne_zero)
          (by rw [← hpe]; exact Φ.ball_pos p hp a ha)).1
        filter_upwards [hev] with r hr
        rintro ⟨q, hq, hqe⟩
        rw [← hqe, ← hpe, ballFun, ballFun, D.ginv_spec.leftInvOn (D.ginv_spec.subset hq),
          D.ginv_spec.leftInvOn (D.ginv_spec.subset hp), ha] at hr
        exact hr.not_ge ((mem_hollowBall_iff D.config.2.1).1 hq a)
      · exact ((Φ.continuous_orbit x).continuousAt.eventually_mem
          (((Kirby.isCompact_hollowBall _ _).image_of_continuousOn
            D.copy.continuousOn_ball).isClosed.isOpen_compl.mem_nhds h)).filter_mono
          nhdsWithin_le_nhds
    have hhandle : ∀ j, ∀ᶠ r in 𝓝[>] T, Φ.φ r x ∉ D.η j '' bidisc := fun j => by
      by_cases h : Φ.φ T x ∈ D.η j '' bidisc
      · obtain ⟨q, hq, hqe⟩ := h
        have hq1 : ‖q.2‖ = 1 := (D.handle_mem_C_iff hq).1 (hqe ▸ hy)
        have hmem := mem_image_of_mem (D.η j) ((D.ηinv_spec j).subset hq)
        have hev := (eventually_lt_of_rate_pos (x := x) Φ.isFlow (T := T) (f := D.sideFun j)
          (by rw [← hqe]
              exact ((D.contMDiffOn_sideFun j _ hmem).contMDiffAt
                ((D.ηinv_spec j).isOpen_image.mem_nhds hmem)).mdifferentiableAt one_ne_zero)
          (by rw [← hqe]; exact Φ.side_pos j q hq (by rw [hq1]; norm_num))).1
        filter_upwards [hev] with r hr
        rintro ⟨q', hq', hqe'⟩
        rw [← hqe', ← hqe, sideFun, sideFun,
          (D.ηinv_spec j).leftInvOn ((D.ηinv_spec j).subset hq'),
          (D.ηinv_spec j).leftInvOn ((D.ηinv_spec j).subset hq), hq1] at hr
        nlinarith [norm_nonneg q'.2, mem_closedBall_zero_iff.1 hq'.2]
      · exact ((Φ.continuous_orbit x).continuousAt.eventually_mem
          ((((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall _ _)
            ).image_of_continuousOn (D.copy.continuousOn_handle j)).isClosed.isOpen_compl.mem_nhds
              h)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hball, eventually_all.2 hhandle] with r h1 h2
    rintro (h | h)
    · exact h1 h
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact h2 j hj
  obtain ⟨r, hr, hr'⟩ := (hfr.and_eventually hev).exists
  exact hr ((D.union.ge (mem_univ _)).resolve_left hr')

/-- From the closing set the orbit gets above the upper cut. -/
theorem exists_high_ge_of_mem_C {x : M} (hx : x ∈ D.C) : ∃ s, 0 ≤ Φ.high (Φ.φ s x) := by
  obtain ⟨s, hs, hout⟩ := (exists_notMem_of_rate_pos Φ.contMDiff_X Φ.isFlow D.isCompact_middle
    Φ.isOpen_timeNhds Φ.middle_subset Φ.contMDiffOn_time Φ.time_pos x).1
  have hK : Φ.φ s x ∈ interior (D.k '' hollowBall (range D.c') D.ε') :=
    not_not.1 fun h => hout ⟨Φ.mapsTo_C hs hx, h⟩
  obtain ⟨q, hq, hqe⟩ := interior_subset hK
  obtain ⟨r, hr⟩ := Φ.exists_high_ge hq
  exact ⟨r + s, by rwa [Φ.isFlow.map_add, ← hqe]⟩

omit [CompactSpace M] in
/-- An orbit that stays in one handle is constant at its centre. -/
theorem eq_centre_of_forall_mem {x : M} {j : Fin m}
    (hmem : ∀ s, Φ.φ s x ∈ D.η j '' bidisc) : x = D.η j 0 := by
  choose q hq hqe using hmem
  set B : Set (ℂ × ℂ) := bidisc
  have hB : IsCompact B := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall _ _)
  have hη := D.ηinv_spec j
  have hinv : ∀ s, D.ηinv j (Φ.φ s x) = q s := fun s => by
    rw [← hqe s]; exact hη.leftInvOn (hη.subset (hq s))
  have hside : ∀ s, D.sideFun j (Φ.φ s x) = ‖(q s).2‖ ^ 2 - 1 := fun s => by
    rw [sideFun, hinv]
  have hcore : ∀ s, D.coreFun j (Φ.φ s x) = ‖(q s).1‖ ^ 2 - 1 := fun s => by
    rw [coreFun, hinv]
  have hmd : ∀ (f : M → ℝ), ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) 1 f (D.η j '' D.handleNhds j) →
      ∀ s, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) f (Φ.φ s x) := fun f hf s => by
    have hmem : Φ.φ s x ∈ D.η j '' D.handleNhds j := ⟨q s, hη.subset (hq s), hqe s⟩
    exact ((hf _ hmem).contMDiffAt (hη.isOpen_image.mem_nhds hmem)).mdifferentiableAt one_ne_zero
  -- the second radius stays small
  have hb : ∀ s, ‖(q s).2‖ < 1 / 4 := by
    by_contra hex
    push Not at hex
    obtain ⟨s₀, hs₀⟩ := hex
    set S := D.η j '' (B ∩ {p | 1 / 4 ≤ ‖p.2‖})
    have hS : IsCompact S := (hB.inter_right (isClosed_le continuous_const continuous_snd.norm)
      ).image_of_continuousOn ((D.copy.continuousOn_handle j).mono inter_subset_left)
    have hpos : ∀ y ∈ S, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (D.sideFun j) y (Φ.X y) := by
      rintro _ ⟨p, hp, rfl⟩
      exact Φ.side_pos j p hp.1 hp.2
    have hsub : S ⊆ D.η j '' D.handleNhds j := image_mono (inter_subset_left.trans hη.subset)
    obtain ⟨r, hr, hout⟩ := (exists_notMem_of_rate_pos Φ.contMDiff_X Φ.isFlow hS
      hη.isOpen_image hsub (D.contMDiffOn_sideFun j) hpos (Φ.φ s₀ x)).1
    obtain ⟨T, hT0, -, hT, hfr⟩ := exists_exit Φ.isFlow hS.isClosed
      ⟨q s₀, ⟨hq s₀, hs₀⟩, hqe s₀⟩ hr hout
    obtain ⟨p, hp, hpe⟩ := hT T ⟨hT0, le_rfl⟩
    have hev := (eventually_lt_of_rate_pos (x := Φ.φ s₀ x) Φ.isFlow (T := T)
      (f := D.sideFun j) (by rw [← Φ.isFlow.map_add]; exact hmd _ (D.contMDiffOn_sideFun j) _)
      (by rw [← hpe]; exact hpos _ (mem_image_of_mem _ hp))).1
    obtain ⟨r', hr', hr''⟩ := (hfr.and_eventually hev).exists
    rw [← Φ.isFlow.map_add] at hr'
    refine hr' ⟨q (r' + s₀), ⟨hq _, ?_⟩, hqe _⟩
    have h1 : (1 / 4 : ℝ) ≤ ‖p.2‖ := hp.2
    rw [← hpe, ← Φ.isFlow.map_add, hside, sideFun, hη.leftInvOn (hη.subset hp.1)] at hr''
    show (1 / 4 : ℝ) ≤ ‖(q (r' + s₀)).2‖
    nlinarith [norm_nonneg (q (r' + s₀)).2]
  -- so does the first
  have ha : ∀ s, ‖(q s).1‖ < 1 / 2 := by
    by_contra hex
    push Not at hex
    obtain ⟨s₀, hs₀⟩ := hex
    set S := D.η j '' (B ∩ {p | 1 / 2 ≤ ‖p.1‖ ∧ ‖p.2‖ ≤ 1 / 2})
    have hS : IsCompact S := (hB.inter_right ((isClosed_le continuous_const continuous_fst.norm
      ).inter (isClosed_le continuous_snd.norm continuous_const))
      ).image_of_continuousOn ((D.copy.continuousOn_handle j).mono inter_subset_left)
    have hneg : ∀ y ∈ S, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (D.coreFun j) y (-Φ.X y) := by
      rintro _ ⟨p, hp, rfl⟩
      rw [map_neg, neg_pos]
      exact Φ.core_neg j p hp.1 hp.2.1 hp.2.2
    have hsub : S ⊆ D.η j '' D.handleNhds j := image_mono (inter_subset_left.trans hη.subset)
    obtain ⟨r, hr, hout⟩ := (exists_notMem_of_rate_pos Φ.contMDiff_X.neg_section
      Φ.isFlow.reverse hS hη.isOpen_image hsub (D.contMDiffOn_coreFun j) hneg (Φ.φ s₀ x)).1
    obtain ⟨T, hT0, -, hT, hfr⟩ := exists_exit Φ.isFlow.reverse hS.isClosed
      ⟨q s₀, ⟨hq s₀, hs₀, by linarith [hb s₀]⟩, hqe s₀⟩ hr hout
    obtain ⟨p, hp, hpe⟩ := hT T ⟨hT0, le_rfl⟩
    have hev := (eventually_lt_of_rate_pos (x := Φ.φ s₀ x) Φ.isFlow.reverse (T := T)
      (f := D.coreFun j) (by rw [← Φ.isFlow.map_add]; exact hmd _ (D.contMDiffOn_coreFun j) _)
      (by rw [← hpe]; exact hneg _ (mem_image_of_mem _ hp))).1
    obtain ⟨r', hr', hr''⟩ := (hfr.and_eventually hev).exists
    rw [← Φ.isFlow.map_add] at hr'
    refine hr' ⟨q (-r' + s₀), ⟨hq _, ?_, by linarith [hb (-r' + s₀)]⟩, hqe _⟩
    have h1 : (1 / 2 : ℝ) ≤ ‖p.1‖ := hp.2.1
    rw [← hpe, ← Φ.isFlow.map_add, hcore, coreFun, hη.leftInvOn (hη.subset hp.1)] at hr''
    nlinarith [norm_nonneg (q (-r' + s₀)).1]
  -- there the field is linear
  have hpure : ∀ s, q s ∈ pureBox := fun s =>
    ⟨mem_closedBall_zero_iff.2 (by linarith [ha s]), mem_closedBall_zero_iff.2 (by linarith [hb s])⟩
  have hd₁ : ∀ s, HasDerivAt (fun s => D.coreFun j (Φ.φ s x)) (-(2 * ‖(q s).1‖ ^ 2)) s :=
    fun s => by
      have h := hasDerivAt_comp_flow Φ.isFlow x s (hmd _ (D.contMDiffOn_coreFun j) s)
      rwa [← hqe s, Φ.eq_pure j _ (hpure s), (D.differential_linPush (hq s)).1] at h
  have hd₂ : ∀ s, HasDerivAt (fun s => D.sideFun j (Φ.φ s x)) (2 * ‖(q s).2‖ ^ 2) s :=
    fun s => by
      have h := hasDerivAt_comp_flow Φ.isFlow x s (hmd _ (D.contMDiffOn_sideFun j) s)
      rwa [← hqe s, Φ.eq_pure j _ (hpure s), (D.differential_linPush (hq s)).2] at h
  have hanti : Antitone fun s => D.coreFun j (Φ.φ s x) :=
    antitone_of_hasDerivAt_nonpos hd₁ fun s => neg_nonpos.2 (by positivity)
  have hmono : Monotone fun s => D.sideFun j (Φ.φ s x) :=
    monotone_of_hasDerivAt_nonneg hd₂ fun s => by positivity
  have h0 : x = Φ.φ 0 x := (Φ.isFlow.map_zero x).symm
  have hz₂ : (q 0).2 = 0 := by
    by_contra hne
    set S := D.η j '' (pureBox ∩ {p | ‖(q 0).2‖ ≤ ‖p.2‖})
    have hS : IsCompact S := (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
      ).inter_right (isClosed_le continuous_const continuous_snd.norm)).image_of_continuousOn
        ((D.copy.continuousOn_handle j).mono (inter_subset_left.trans pureBox_subset))
    obtain ⟨r, hr, hout⟩ := (exists_notMem_of_rate_pos Φ.contMDiff_X Φ.isFlow hS
      hη.isOpen_image (image_mono (inter_subset_left.trans (pureBox_subset.trans hη.subset)))
      (D.contMDiffOn_sideFun j) (by
        rintro _ ⟨p, hp, rfl⟩
        rw [Φ.eq_pure j p hp.1, (D.differential_linPush (pureBox_subset hp.1)).2]
        have : ‖(q 0).2‖ ≤ ‖p.2‖ := hp.2
        have := norm_pos_iff.2 hne
        nlinarith) x).1
    have h := hmono hr
    simp only [hside] at h
    exact hout ⟨q r, ⟨hpure r, show ‖(q 0).2‖ ≤ ‖(q r).2‖ by
      nlinarith [norm_nonneg (q r).2, norm_nonneg (q 0).2]⟩, hqe r⟩
  have hz₁ : (q 0).1 = 0 := by
    by_contra hne
    set S := D.η j '' (pureBox ∩ {p | ‖(q 0).1‖ ≤ ‖p.1‖})
    have hS : IsCompact S := (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
      ).inter_right (isClosed_le continuous_const continuous_fst.norm)).image_of_continuousOn
        ((D.copy.continuousOn_handle j).mono (inter_subset_left.trans pureBox_subset))
    obtain ⟨r, hr, hout⟩ := (exists_notMem_of_rate_pos Φ.contMDiff_X Φ.isFlow hS
      hη.isOpen_image (image_mono (inter_subset_left.trans (pureBox_subset.trans hη.subset)))
      (D.contMDiffOn_coreFun j).neg (by
        rintro _ ⟨p, hp, rfl⟩
        rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) (fun x => -D.coreFun j x) (D.η j p) (Φ.X (D.η j p)) =
          -differential (𝓡 4) 𝓘(ℝ, ℝ) (D.coreFun j) (D.η j p) (Φ.X (D.η j p)) from
          DFunLike.congr_fun mfderiv_neg _,
          Φ.eq_pure j p hp.1, (D.differential_linPush (pureBox_subset hp.1)).1, neg_neg]
        have : ‖(q 0).1‖ ≤ ‖p.1‖ := hp.2
        have := norm_pos_iff.2 hne
        nlinarith) x).2
    have h := hanti hr
    simp only [hcore] at h
    exact hout ⟨q r, ⟨hpure r, show ‖(q 0).1‖ ≤ ‖(q r).1‖ by
      nlinarith [norm_nonneg (q r).1, norm_nonneg (q 0).1]⟩, hqe r⟩
  rw [h0, ← hqe 0, show q 0 = 0 from Prod.ext hz₁ hz₂]

/-- Every point is below the lower cut, above the upper one, a centre of a handle, or its orbit
crosses one of the cuts. -/
theorem cases (x : M) :
    Φ.low x < 0 ∨ 0 < Φ.high x ∨ (∃ j, x = D.η j 0) ∨ Φ.Crosses x := by
  by_cases hball : ∃ s, Φ.φ s x ∈ D.g '' hollowBall (range c) ε
  · obtain ⟨s, q, hq, hqe⟩ := hball
    obtain ⟨r, hr⟩ := Φ.exists_low_le hq
    rw [hqe, ← Φ.isFlow.map_add] at hr
    exact (Φ.neg_or_crosses hr).imp_right fun h => Or.inr (Or.inr h)
  by_cases hC : ∃ s, Φ.φ s x ∈ D.C
  · obtain ⟨s, hs⟩ := hC
    obtain ⟨r, hr⟩ := Φ.exists_high_ge_of_mem_C hs
    rw [← Φ.isFlow.map_add] at hr
    exact Or.inr ((Φ.pos_or_crosses hr).imp_right Or.inr)
  push Not at hball hC
  have hh : ∀ s, ∃ j, Φ.φ s x ∈ D.η j '' bidisc := fun s =>
    ((D.mem_ball_or_handle_or_C _).resolve_left (hball s)).resolve_right (hC s)
  obtain ⟨j, hj⟩ := hh 0
  set A : Fin m → Set ℝ := fun i => {s | Φ.φ s x ∈ D.η i '' bidisc}
  have hA : ∀ i, IsClosed (A i) := fun i =>
    ((((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall _ _)).image_of_continuousOn
      (D.copy.continuousOn_handle i)).isClosed).preimage (Φ.continuous_orbit x)
  have hcompl : (A j)ᶜ = ⋃ i ∈ {i | i ≠ j}, A i := by
    ext s
    simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
    refine ⟨fun h => ?_, fun ⟨i, hij, hi⟩ hs => ?_⟩
    · obtain ⟨i, hi⟩ := hh s
      exact ⟨i, fun e => h (e ▸ hi), hi⟩
    · obtain ⟨p, hp, hpe⟩ := hi
      obtain ⟨p', hp', hpe'⟩ := hs
      exact hij (D.copy.handle_eq hp hp' (hpe.trans hpe'.symm)).1
  have hopen : IsOpen (A j) := by
    rw [← isClosed_compl_iff, hcompl]
    exact (toFinite _).isClosed_biUnion fun i _ => hA i
  have hall : A j = univ := IsClopen.eq_univ ⟨hA j, hopen⟩ ⟨0, hj⟩
  exact Or.inr (Or.inr (Or.inl ⟨j, Φ.eq_centre_of_forall_mem fun s =>
    hall.ge (mem_univ s)⟩))

end Data.Model

end HandleCalculus.Presentation

end
