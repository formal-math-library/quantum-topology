/-
The ends of the map of a cell to the strip.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.EndCharts
import Canon.Lemmas.FloerTheory.BorderedNice.ClassificationMap

/-!
# Decay at the corners of a cell

The points of the open disc of a cell at which the map to the strip is high or low lie near a
corner, exponentially close to it in a flat chart.  The map takes every value at most twice.

## Main results

* `FurtherProofs.BorderedCells.exists_corner_decay`: the decay.
* `FurtherProofs.BorderedCells.encard_fibre_le`: the fibres.
-/

open Set Filter Metric HeegaardFloer BorderedFloer BorderedFloer.Strips FloerTheory.BorderedNice
open scoped Topology Manifold ContDiff

namespace FurtherProofs.BorderedCells

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ} (C : Cell H x y ρs n)
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [BorderedRiemannSurface X] {J : H.StructureFamily} {V : Set H.Surface} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ} {f : H.Surface → ℂ} (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
  (hn : H.IsDomain u n)
  (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
  (hf : ∀ q, u q ∈ C.param '' ball 0 1 → f (u q) = v q)
include h hn hJ hf

/-- **Every value is taken at most twice.** -/
theorem encard_fibre_le (ζ : ℂ) : {a ∈ C.param '' ball 0 1 | f a = ζ}.encard ≤ 2 := by
  have hv := CurveProjection.isStripMap h
  obtain ⟨B, -, hB⟩ := C.ncard_fibre h hn hJ
  have hsub : {a ∈ C.param '' ball 0 1 | f a = ζ} ⊆
      u '' {q | q ∉ Pm ∪ Pp ∧ v q = ζ ∧ u q ∈ C.param '' closedBall 0 1} := by
    rintro a ⟨ha, hfa⟩
    obtain ⟨q, hq, rfl⟩ := (C.bijOn_interior h hn hJ).surjOn ha
    obtain ⟨hqD, hqb⟩ := (C.mem_disc_iff h hn hJ).1 hq
    exact ⟨q, ⟨fun hP => hqb (hv.subset_boundary hP), (hf q hq).symm.trans hfa, hqD⟩, rfl⟩
  refine (encard_le_encard hsub).trans ((encard_image_le u _).trans ?_)
  by_cases hζ : ζ.re ∈ Icc (0 : ℝ) 1
  · obtain ⟨hfin, hle, -⟩ := hB ζ hζ
    rw [← hfin.cast_ncard_eq]
    exact_mod_cast hle.trans (by rcases C.sides_eq with e | e <;> omega)
  · refine le_of_eq_of_le (encard_eq_zero.2 (eq_empty_of_forall_notMem ?_)) zero_le_two
    rintro q ⟨hq, rfl, -⟩
    exact hζ (hv.strip q hq)

/-- **Decay at the corners.**  Where the map of the open disc to the strip is high or low, the point
is near a corner, and in a flat chart there exponentially close to it. -/
theorem exists_corner_decay {b : H.Surface → OpenPartialHomeomorph H.Surface ℂ}
    (hb : ∀ a ∈ x.1 \ y.1 ∪ y.1 \ x.1, IsFlatChart H (b a) ∧ a ∈ (b a).source) :
    ∃ δ > 0, ∃ D R : ℝ, ∀ a ∈ C.param '' ball 0 1, R < |(f a).im| →
      ∃ a₁ ∈ x.1 \ y.1 ∪ y.1 \ x.1, a ∈ (b a₁).source ∧
        ‖b a₁ a‖ ≤ D * Real.exp (-δ * |(f a).im|) := by
  have hv := CurveProjection.isStripMap h
  have hs := isSimpleCurve_of_isCurve h
  set X₁ := u ⁻¹' (C.param '' closedBall 0 1)
  have hX₁ : IsClopen X₁ := C.isClopen_preimage h hn hJ
  let Q (N : Set X) (T : ℝ) : Prop := 0 < T ∧ ∀ q ∈ N, u q ∈ C.param '' ball 0 1 →
    T < |(v q).im| → ∃ a₁ ∈ x.1 \ y.1 ∪ y.1 \ x.1, u q ∈ (b a₁).source ∧
      ‖b a₁ (u q)‖ ≤ T * Real.exp (-T⁻¹ * |(v q).im|)
  have hmono {N : Set X} {T T' : ℝ} (hTT' : T ≤ T') (hT : Q N T) : Q N T' := by
    refine ⟨hT.1.trans_le hTT', fun q hq hqD hqT => ?_⟩
    obtain ⟨a₁, ha₁, hs₁, hle⟩ := hT.2 q hq hqD (hTT'.trans_lt hqT)
    refine ⟨a₁, ha₁, hs₁, hle.trans (mul_le_mul hTT' (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (hT.1.trans_le hTT').le)⟩
    exact mul_le_mul_of_nonneg_right (neg_le_neg (inv_anti₀ hT.1 hTT')) (abs_nonneg _)
  suffices hloc : ∀ p : X, ∃ N ∈ 𝓝 p, ∃ T, Q N T by
    obtain ⟨T, hT⟩ : ∃ T, Q univ T := by
      refine isCompact_univ.induction_on (p := fun N => ∃ T, Q N T) ⟨1, one_pos, by simp⟩
        (fun N N' hNN' ⟨T, hT⟩ => ⟨T, hT.1, fun q hq => hT.2 q (hNN' hq)⟩)
        (fun N N' ⟨T, hT⟩ ⟨T', hT'⟩ => ⟨max T T', lt_max_of_lt_left hT.1, fun q hq => ?_⟩)
        fun p _ => ?_
      · exact hq.elim (fun hq => (hmono (le_max_left T T') hT).2 q hq)
          fun hq => (hmono (le_max_right T T') hT').2 q hq
      · obtain ⟨N, hN, hT⟩ := hloc p
        exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, hT⟩
    refine ⟨T⁻¹, inv_pos.2 hT.1, T, T, fun a ha haT => ?_⟩
    obtain ⟨q, hq, rfl⟩ := (C.bijOn_interior h hn hJ).surjOn ha
    rw [hf q hq] at haT ⊢
    exact hT.2 q (mem_univ q) hq haT
  intro p
  by_cases hp : p ∈ Pm ∪ Pp
  swap
  · -- the map is bounded near a point that is not a puncture
    have hc := hv.continuousOn.continuousAt (hv.finite.isClosed.isOpen_compl.mem_nhds hp)
    exact ⟨_, (Complex.continuous_im.continuousAt.comp hc).abs.eventually_lt_const (lt_add_one _),
      |(v p).im| + 1, by positivity, fun q hq _ hqT => absurd hqT (lt_asymm hq)⟩
  by_cases hpX : p ∈ X₁
  swap
  · exact ⟨X₁ᶜ, hX₁.compl.isOpen.mem_nhds hpX, 1, one_pos, fun q hq hqD =>
      absurd (image_mono ball_subset_closedBall hqD) hq⟩
  have hcorner : u p ∈ x.1 \ y.1 ∪ y.1 \ x.1 := hp.imp
    (fun hp => (C.bijOn_punctures h).1.mapsTo ⟨hp, hpX⟩)
    fun hp => (C.bijOn_punctures h).2.mapsTo ⟨hp, hpX⟩
  -- the half strip at a puncture
  obtain ⟨c, ε, hcn, hc, hcv, hε, hhigh, hpos⟩ : ∃ (c : StripCover.StripChart v) (ε : ℝ),
      insert p c.source ∈ 𝓝 p ∧ Disjoint c.source (Pm ∪ Pp) ∧ EqOn c.toFun v c.source ∧
      (ε = 1 ∨ ε = -1) ∧ (∀ N ∈ 𝓝 p, ∃ R : ℝ, ∀ w ∈ StripCover.closedStrip, R < ε * w.im →
        w ∈ c.target ∧ c.invFun w ∈ N) ∧ ∀ q ∈ c.source, 0 < ε * (v q).im := by
    rcases hp with hp | hp
    · obtain ⟨c, -, ho, hs, hd, he, -⟩ := hv.exists_chart_bot hp
        (eventually_nhdsWithin_iff.1 ((hv.tendsto_bot p hp).eventually_lt_atBot 0))
      have hcn := ho.mem_nhds (mem_insert _ _)
      refine ⟨c, -1, hcn, hd, he, .inr rfl, fun N hN => ?_, fun q hq => ?_⟩
      · obtain ⟨R, hR⟩ := exists_high_bot hv hp c hcn he hN
        exact ⟨-R, fun w hw hwR => hR w hw (by linarith)⟩
      · have := (hs hq).1 (hs hq).2
        linarith
    · obtain ⟨c, -, ho, hs, hd, he, -⟩ := hv.exists_chart_top hp
        (eventually_nhdsWithin_iff.1 ((hv.tendsto_top p hp).eventually_gt_atTop 0))
      have hcn := ho.mem_nhds (mem_insert _ _)
      refine ⟨c, 1, hcn, hd, he, .inl rfl, fun N hN => ?_, fun q hq => ?_⟩
      · obtain ⟨R, hR⟩ := exists_high_top hv hp c hcn he hN
        exact ⟨R, fun w hw hwR => hR w hw (by linarith)⟩
      · have := (hs hq).1 (hs hq).2
        linarith
  obtain ⟨-, ⟨R, δ, hδ, D, hdec⟩, -⟩ :=
    hs.exists_reading_bounds hJ hp c hc hcv hε hhigh (hb _ hcorner).1 (hb _ hcorner).2
  set T := max (max 1 R) (max D δ⁻¹)
  have hT : 0 < T := lt_max_of_lt_left (lt_max_of_lt_left one_pos)
  refine ⟨_, hcn, T, hT, fun q hq hqD hqT => ⟨u p, hcorner, ?_⟩⟩
  have hqc : q ∈ c.source := hq.resolve_left fun e =>
    ((C.mem_disc_iff h hn hJ).1 hqD).2 (hv.subset_boundary (e ▸ hp))
  have hqP : q ∉ Pm ∪ Pp := disjoint_left.1 hc hqc
  have habs : |(v q).im| = ε * (v q).im := by
    have h0 := hpos q hqc
    rcases hε with rfl | rfl
    · rw [one_mul] at h0 ⊢
      exact abs_of_pos h0
    · rw [abs_of_neg (by linarith), neg_one_mul]
  have hinv : c.invFun (v q) = q := (congrArg c.invFun (hcv hqc)).symm.trans (c.left_inv' hqc)
  obtain ⟨-, hsrc, hle, -⟩ := hdec ((v q).re, (v q).im) ⟨hv.strip q hqP, mem_univ _⟩
    (habs ▸ ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hqT)
  have he : Complex.equivRealProdCLM.symm ((v q).re, (v q).im) = v q :=
    Complex.equivRealProdCLM.symm_apply_apply (v q)
  simp only [he, hinv] at hsrc hle
  refine ⟨hsrc, hle.trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
    (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hT.le)⟩
  refine mul_le_mul_of_nonneg_right (neg_le_neg ?_) (abs_nonneg _)
  exact inv_le_of_inv_le₀ hδ ((le_max_right _ _).trans (le_max_right _ _))

end FurtherProofs.BorderedCells
