/-
A smooth closed curve through the two common points of two compact subsets of the plane.
-/
import Canon.Lemmas.FurtherNotions.PrimeDiagram.ChangeSides
import Canon.Lemmas.FurtherNotions.PrimeDiagram.LevelCurve

/-!
# A smooth closed curve through two common points

Two compact subsets of the plane have two points in common.  Near each of them the sets lie on the
two sides of a line.  Each set contains a connected set with both points.  Then a smooth simple
closed curve passes through the two points, in the directions of the two lines, and does not meet
the sets elsewhere.

## Main result

* `FurtherNotions.TwistCurve.exists_curve_through`
-/

open Set Filter Metric FurtherNotions.PrimeDiagram
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.TwistCurve

/-- A connected set meets a closed set in one of its points `p` only, and near `p` it lies in a
connected set off the closed set.  Then all its other points lie on the side of the latter. -/
theorem mem_inside_iff_of_touching {J K H : Set ℂ} (hJ : IsClosed J) (hK : IsPreconnected K)
    {p q : ℂ} (hp : p ∈ K) (hq : q ∈ K) (hpJ : p ∈ J) (hqJ : q ∉ J) (hKJ : ∀ z ∈ K, z ∈ J → z = p)
    (hH : IsPreconnected H) (hHJ : Disjoint H J) (hKH : ∀ᶠ z in 𝓝 p, z ∈ K → z ≠ p → z ∈ H) {h : ℂ}
    (hh : h ∈ H) : q ∈ Jordan.inside J ↔ h ∈ Jordan.inside J := by
  obtain ⟨U, hU, hUo, hpU⟩ := _root_.eventually_nhds_iff.1 hKH
  have key : ∀ V W : Set ℂ, IsOpen V → IsOpen W → Disjoint V W → Disjoint V J →
      (∀ z ∉ J, z ∈ V ∨ z ∈ W) → (∀ a ∈ H, ∀ b ∈ H, a ∈ V → b ∈ V) → q ∈ V → h ∈ V := by
    intro V W hV hW hVW hVJ hcov hHV hqV
    by_contra hhV
    obtain ⟨z, hzK, hzV, hz⟩ := hK V (W ∪ U) hV (hW.union hUo) (fun z hz => by
      by_cases hzJ : z ∈ J
      · exact .inr (.inr (hKJ z hz hzJ ▸ hpU))
      · exact (hcov z hzJ).imp id .inl) ⟨q, hq, hqV⟩ ⟨p, hp, .inr hpU⟩
    have hzU := hz.resolve_left fun h => hVW.le_bot ⟨hzV, h⟩
    exact hhV (hHV z (hU z hzU hzK fun e => hVJ.le_bot ⟨hzV, e ▸ hpJ⟩) h hh hzV)
  have hin := fun a ha b hb => mem_inside_iff (J := J) hH hHJ (a := a) (b := b) ha hb
  have hio := Jordan.isOpen_inside hJ
  have hoo := Jordan.isOpen_outside hJ
  have hdis := Jordan.disjoint_inside_outside J
  refine ⟨fun hqi => key _ _ hio hoo hdis (Jordan.disjoint_inside J)
    (fun z => Jordan.mem_inside_or_mem_outside) (fun a ha b hb => (hin a ha b hb).1) hqi,
    fun hhi => by_contra fun hqi => ?_⟩
  refine hdis.le_bot ⟨hhi, key _ _ hoo hio hdis.symm (Jordan.disjoint_outside J)
    (fun z hz => (Jordan.mem_inside_or_mem_outside hz).symm) (fun a ha b hb hao => ?_)
    ((Jordan.mem_inside_or_mem_outside hqJ).resolve_left hqi)⟩
  exact (Jordan.mem_inside_or_mem_outside fun hbJ => hHJ.le_bot ⟨hb, hbJ⟩).resolve_left fun hbi =>
    hdis.le_bot ⟨(hin a ha b hb).2 hbi, hao⟩

/-- Two compact sets have at most two common points, and near each of these points they lie on the
two sides of a line.  Then a smooth function with the regular value zero is negative on the first
set and positive on the second one, off the common points, and is linear near these. -/
theorem exists_regular_of_sides {F G : Set ℂ} (hF : IsCompact F) (hG : IsCompact G) {p : Fin 2 → ℂ}
    (hp : p 0 ≠ p 1) (hFG : F ∩ G ⊆ range p) {L : Fin 2 → ℂ →L[ℝ] ℝ} (hL : ∀ j, L j ≠ 0)
    (hLF : ∀ j, ∀ᶠ z in 𝓝 (p j), z ∈ F → z ≠ p j → L j (z - p j) < 0)
    (hLG : ∀ j, ∀ᶠ z in 𝓝 (p j), z ∈ G → z ≠ p j → 0 < L j (z - p j)) :
    ∃ (f : ℂ → ℝ) (R : ℝ), ContDiff ℝ ∞ f ∧ (∀ j, f =ᶠ[𝓝 (p j)] fun z => L j (z - p j)) ∧
      (∀ z ∈ F, z ∉ range p → f z < 0) ∧ (∀ z ∈ G, z ∉ range p → 0 < f z) ∧
      (∀ z, f z = 0 → fderiv ℝ f z ≠ 0) ∧ ∀ z, R ≤ ‖z‖ → 0 < f z := by
  have hl : ∀ j, ContDiff ℝ ∞ fun z => L j (z - p j) := fun j =>
    (L j).contDiff.comp (contDiff_id.sub contDiff_const)
  obtain ⟨f, R, hf, hfl, hfF, hfG, hfR⟩ := exists_contDiff_of_sides hF hG hp hFG hl
    (fun j => (hLF j).mono fun z h hz => by
      by_cases e : z = p j
      · simp [e]
      · exact (h hz e).le) hLG
  -- discs about the two points
  obtain ⟨r, hr, hrl⟩ : ∃ r > 0, ∀ j, ∀ z ∈ ball (p j) r, f =ᶠ[𝓝 z] (fun z => L j (z - p j)) ∧
      (z ∈ F → z ≠ p j → L j (z - p j) < 0) := by
    have h1 : ∀ j, ∃ r > 0, ∀ z ∈ ball (p j) r, f =ᶠ[𝓝 z] (fun z => L j (z - p j)) ∧
        (z ∈ F → z ≠ p j → L j (z - p j) < 0) := fun j =>
      Metric.eventually_nhds_iff_ball.1 ((hfl j).eventually_nhds.and (hLF j))
    choose ρ hρ h using h1
    refine ⟨min (ρ 0) (ρ 1), lt_min (hρ 0) (hρ 1), fun j z hz => h j z (ball_subset_ball ?_ hz)⟩
    fin_cases j
    exacts [min_le_left _ _, min_le_right _ _]
  let b : ∀ j, ContDiffBump (p j) := fun j => ⟨r / 3, r / 2, by positivity, by linarith⟩
  let ψ : ℂ → ℝ := fun z => (1 - b 0 z) * (1 - b 1 z)
  have hψ : ContDiff ℝ ∞ ψ :=
    (contDiff_const.sub (b 0).contDiff).mul (contDiff_const.sub (b 1).contDiff)
  have hψ0 : ∀ z, 0 ≤ ψ z := fun z =>
    mul_nonneg (sub_nonneg.2 (b 0).le_one) (sub_nonneg.2 (b 1).le_one)
  have hψ1 : ∀ z, ψ z ≤ 1 := fun z => by
    have h0 := (b 0).nonneg' z
    have h1 := (b 1).nonneg' z
    exact mul_le_one₀ (by linarith) (sub_nonneg.2 (b 1).le_one) (by linarith)
  have hψin : ∀ j, ∀ z ∈ ball (p j) (r / 3), ψ z = 0 := Fin.forall_fin_two.2
    ⟨fun z hz => by simp [ψ, (b 0).one_of_mem_closedBall (ball_subset_closedBall hz)],
      fun z hz => by simp [ψ, (b 1).one_of_mem_closedBall (ball_subset_closedBall hz)]⟩
  have hψout : ∀ z, (∀ j, z ∉ ball (p j) r) → ψ =ᶠ[𝓝 z] fun _ => 1 := fun z hz => by
    have h1 : ∀ j, ∀ᶠ y in 𝓝 z, b j y = 0 := fun j => by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds fun h : z ∈ closedBall (p j) (r / 2)
        => hz j (closedBall_subset_ball (by linarith) h)] with y hy
      exact (b j).zero_of_le_dist (not_le.1 fun h => hy h).le
    filter_upwards [h1 0, h1 1] with y h0 h1
    simp [ψ, h0, h1]
  -- the size of the correction
  obtain ⟨B, hB⟩ : ∃ B, ∀ j, ∀ z ∈ closedBall (p j) r, ‖fderiv ℝ ψ z‖ ≤ B := by
    have h1 := fun j => (isCompact_closedBall (p j) r).exists_bound_of_continuousOn
      (hψ.continuous_fderiv (by simp)).continuousOn
    choose C hC using h1
    refine ⟨max (C 0) (C 1), fun j z hz => (hC j z hz).trans ?_⟩
    fin_cases j
    exacts [le_max_left _ _, le_max_right _ _]
  obtain ⟨δ, hδ, hδG⟩ : ∃ δ > 0, ∀ z ∈ G, (∀ j, z ∉ ball (p j) (r / 3)) → δ ≤ f z := by
    have hK : IsCompact (G \ ⋃ j, ball (p j) (r / 3)) :=
      hG.diff (isOpen_iUnion fun _ => isOpen_ball)
    rcases (G \ ⋃ j, ball (p j) (r / 3)).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun z hz hj => ?_⟩
      have : z ∈ G \ ⋃ j, ball (p j) (r / 3) := ⟨hz, by simpa using hj⟩
      rw [he] at this
      exact this.elim
    obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne hf.continuous.continuousOn
    refine ⟨f z₀, hfG z₀ hz₀.1 ?_, fun z hz hj => hmin ⟨hz, by simpa using hj⟩⟩
    rintro ⟨j, rfl⟩
    exact hz₀.2 (mem_iUnion.2 ⟨j, mem_ball_self (by positivity)⟩)
  have hLn : ∀ j, 0 < ‖L j‖ := fun j => norm_pos_iff.2 (hL j)
  set M := min (min δ 1) (min ‖L 0‖ ‖L 1‖ / (|B| + 1))
  have hM : 0 < M := lt_min (lt_min hδ one_pos) (div_pos (lt_min (hLn 0) (hLn 1)) (by positivity))
  obtain ⟨ε, ⟨hε0, hεM⟩, hεr⟩ :
      (Ioo 0 M \ f '' {x | x ∈ univ ∧ fderiv ℝ f x = 0}).Nonempty := by
    refine MeasureTheory.nonempty_of_measure_ne_zero (μ := MeasureTheory.volume) ?_
    rw [MeasureTheory.measure_sdiff_null
      (Sard.volume_image_setOf_fderiv_eq_zero isOpen_univ hf.contDiffOn), Real.volume_Ioo]
    simpa using hM
  have hεδ : ε < δ := hεM.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε1 : ε < 1 := hεM.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hεL : ∀ j, ε * B < ‖L j‖ := fun j => by
    have h1 : ε * (|B| + 1) < min ‖L 0‖ ‖L 1‖ :=
      (lt_div_iff₀ (by positivity)).1 (hεM.trans_le (min_le_right _ _))
    have h2 : min ‖L 0‖ ‖L 1‖ ≤ ‖L j‖ := by
      fin_cases j
      exacts [min_le_left _ _, min_le_right _ _]
    nlinarith [le_abs_self B]
  refine ⟨fun z => f z - ε * ψ z, R, hf.sub (contDiff_const.mul hψ), fun j => ?_,
    fun z hz hzp => ?_, fun z hz hzp => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · filter_upwards [hfl j, ball_mem_nhds (p j) (by positivity : 0 < r / 3)] with z h1 h2
    rw [h1, hψin j z h2, mul_zero, sub_zero]
  · by_cases hj : ∃ j, z ∈ ball (p j) r
    · obtain ⟨j, hj⟩ := hj
      have h1 := (hrl j z hj).2 hz fun e => hzp ⟨j, e.symm⟩
      have h2 := (hrl j z hj).1.self_of_nhds
      have h3 := mul_nonneg hε0.le (hψ0 z)
      simp only at h2 ⊢
      linarith
    · push Not at hj
      have h1 := (hψout z hj).self_of_nhds
      have h2 := hfF z hz
      simp only at h1 ⊢
      rw [h1]
      linarith
  · by_cases hj : ∃ j, z ∈ ball (p j) (r / 3)
    · obtain ⟨j, hj⟩ := hj
      simp only [hψin j z hj, mul_zero, sub_zero]
      exact hfG z hz hzp
    · push Not at hj
      have h1 := hδG z hz hj
      have h2 := mul_le_mul_of_nonneg_left (hψ1 z) hε0.le
      simp only
      linarith
  · have hd : fderiv ℝ (fun z => f z - ε * ψ z) z = fderiv ℝ f z - ε • fderiv ℝ ψ z := by
      have h1 : DifferentiableAt ℝ f z := hf.differentiable (by simp) z
      have h2 : DifferentiableAt ℝ ψ z := hψ.differentiable (by simp) z
      rw [fderiv_fun_sub h1 (h2.const_mul ε), fderiv_const_mul h2]
    rw [hd]
    by_cases hj : ∃ j, z ∈ ball (p j) r
    · obtain ⟨j, hj⟩ := hj
      have h1 : fderiv ℝ f z = L j := by
        rw [(hrl j z hj).1.fderiv_eq]
        exact ((L j).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const (p j))).fderiv
      rw [h1]
      intro h0
      have h2 := congrArg norm (sub_eq_zero.1 h0)
      rw [norm_smul, Real.norm_of_nonneg hε0.le] at h2
      have h3 := mul_le_mul_of_nonneg_left (hB j z (ball_subset_closedBall hj)) hε0.le
      linarith [hεL j]
    · push Not at hj
      have h1 := hψout z hj
      rw [h1.fderiv_eq, fderiv_const_apply, smul_zero, sub_zero]
      refine fun h0 => hεr ⟨z, ⟨mem_univ _, h0⟩, ?_⟩
      have h2 := h1.self_of_nhds
      simp only at h2 hz
      rw [h2] at hz
      linarith
  · have h1 := hfR z hz
    have h2 := mul_le_mul_of_nonneg_left (hψ1 z) hε0.le
    simp only
    linarith

/-- A zero of a smooth function with the regular value zero that is positive far away lies on a
smooth simple closed curve of zeros. -/
theorem exists_curve_of_regular {f : ℂ → ℝ} {R : ℝ} (hf : ContDiff ℝ ∞ f)
    (hfr : ∀ z, f z = 0 → fderiv ℝ f z ≠ 0) (hfR : ∀ z, R ≤ ‖z‖ → 0 < f z) {p : ℂ} (hp : f p = 0) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧
      (∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z) ∧ p ∈ range γ ∧ ∀ z ∈ range γ, f z = 0 := by
  have hX : IsCompact {z | f z = 0} := by
    refine isCompact_of_isClosed_isBounded (isClosed_eq hf.continuous continuous_const)
      (isBounded_ball (x := (0 : ℂ)) (r := R) |>.subset fun z hz => ?_)
    rw [mem_ball_zero_iff]
    by_contra! h
    exact (hfR z h).ne' hz
  obtain ⟨𝒞, -, hU, -, h𝒞⟩ := PlaneCurve.exists_circles hX fun z hz =>
    ⟨univ, f, isOpen_univ, mem_univ _, hf.contDiffOn, hfr z hz, rfl⟩
  obtain ⟨C, hC, hpC⟩ : ∃ C ∈ 𝒞, p ∈ C := by
    have : p ∈ ⋃₀ 𝒞 := hU ▸ hp
    exact this
  obtain ⟨⟨γ, hγ, hinj, rfl⟩, hγr⟩ := h𝒞 C hC
  refine ⟨γ, hγ, hinj, hγr, hpC, fun z hz => ?_⟩
  have : z ∈ {z | f z = 0} := hU ▸ mem_sUnion_of_mem hz hC
  exact this

/-- **A smooth closed curve through two common points.**  Two compact subsets of the plane have two
common points, near each of which they lie on the two sides of a line, and each contains a connected
set with both points.  Then a smooth simple closed curve passes through the two points, in the
directions of the lines, and meets the sets nowhere else. -/
theorem exists_curve_through {F G : Set ℂ} (hF : IsCompact F) (hG : IsCompact G) {p : Fin 2 → ℂ}
    (hp : p 0 ≠ p 1) (hFG : F ∩ G ⊆ range p) {L : Fin 2 → ℂ →L[ℝ] ℝ} (hL : ∀ j, L j ≠ 0)
    (hLF : ∀ j, ∀ᶠ z in 𝓝 (p j), z ∈ F → z ≠ p j → L j (z - p j) < 0)
    (hLG : ∀ j, ∀ᶠ z in 𝓝 (p j), z ∈ G → z ≠ p j → 0 < L j (z - p j)) {K K' : Set ℂ}
    (hK : IsPreconnected K) (hKF : K ⊆ F) (hpK : ∀ j, p j ∈ K) (hK' : IsPreconnected K')
    (hKG : K' ⊆ G) (hpK' : ∀ j, p j ∈ K') :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧
      (∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z) ∧ (F ∪ G) ∩ range γ = range p ∧
      ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ (∀ z ∈ range γ, f z = 0) ∧ ∀ j, fderiv ℝ f (p j) = L j := by
  obtain ⟨f, R, hf, hfl, hfF, hfG, hfr, hfR⟩ := exists_regular_of_sides hF hG hp hFG hL hLF hLG
  have hfp : ∀ j, f (p j) = 0 := fun j => by simpa using (hfl j).self_of_nhds
  have hfd : ∀ j, fderiv ℝ f (p j) = L j := fun j => by
    rw [(hfl j).fderiv_eq]
    exact ((L j).hasFDerivAt.comp _ ((hasFDerivAt_id (p j)).sub_const (p j))).fderiv
  -- the circle of zeros through the first point
  obtain ⟨γ, hγ, hinj, hγr, hpC, hγf⟩ := exists_curve_of_regular hf hfr hfR (hfp 0)
  have hmeet : ∀ z ∈ F ∪ G, z ∈ range γ → z ∈ range p := fun z hz hzγ => by
    by_contra h
    rcases hz with hz | hz
    exacts [(hfF z hz h).ne (hγf z hzγ), (hfG z hz h).ne' (hγf z hzγ)]
  -- the circle through the first point passes through the second one
  have hp1 : p 1 ∈ range γ := by
    by_contra h1
    have hmeet' : ∀ z ∈ F ∪ G, z ∈ range γ → z = p 0 := fun z hz hzγ => by
      obtain ⟨j, rfl⟩ := hmeet z hz hzγ
      fin_cases j
      exacts [rfl, absurd hzγ h1]
    obtain ⟨c, hc, -, hcd, -, hcr⟩ := exists_regular_param hγ hinj hγr
    have hcγ : ∀ s, c s ∈ range γ := fun s => hcr ▸ mem_range_self s
    obtain ⟨s, hs⟩ := hcr.symm ▸ hpC
    have hc0 : L 0 (deriv c s) = 0 := by
      have h2 := (hf.differentiable (by simp) (c s)).hasFDerivAt.comp_hasDerivAt s
        (hc.differentiable (by simp) s).hasDerivAt
      rw [show f ∘ c = fun _ => 0 from funext fun s => hγf _ (hcγ s), hs, hfd] at h2
      exact h2.unique (hasDerivAt_const s 0)
    obtain ⟨v, hv⟩ : ∃ v, 0 < L 0 v := by
      obtain ⟨v, hv⟩ : ∃ v, L 0 v ≠ 0 := by
        by_contra! h0
        exact hL 0 (ContinuousLinearMap.ext h0)
      rcases hv.lt_or_gt with h | h
      exacts [⟨-v, by rwa [map_neg, neg_pos]⟩, ⟨v, h⟩]
    have hu : ∀ t, HasDerivAt (fun t : ℝ => p 0 + t • v) v t := fun t => by
      simpa using ((hasDerivAt_id t).smul_const v).const_add (p 0)
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hfl 0).and ((hLF 0).and (hLG 0)))
    have hsub : ∀ z, L 0 (z - p 0) = L 0 z - L 0 (p 0) := fun z => map_sub _ _ _
    have hH : ∀ {H : Set ℂ}, IsPreconnected H → H ⊆ ball (p 0) ρ → (∀ z ∈ H, L 0 (z - p 0) ≠ 0) →
        ∀ {K : Set ℂ}, IsPreconnected K → K ⊆ F ∪ G → (∀ j, p j ∈ K) →
          (∀ z ∈ K, z ∈ ball (p 0) ρ → z ≠ p 0 → z ∈ H) → ∀ {h : ℂ}, h ∈ H →
            (p 1 ∈ Jordan.inside (range γ) ↔ h ∈ Jordan.inside (range γ)) :=
      fun {H} hH hHb hH0 {K} hK hKFG hpK hKH {h} hh =>
        mem_inside_iff_of_touching (isCompact_range hγ).isClosed hK (hpK 0) (hpK 1) hpC h1
          (fun z hz => hmeet' z (hKFG hz)) hH (disjoint_left.2 fun z hz hzγ => hH0 z hz
            ((hball z (hHb hz)).1.symm.trans (hγf z hzγ)))
          (by filter_upwards [ball_mem_nhds (p 0) hρ] with z h1 h2 using hKH z h2 h1) hh
    have hconv : Convex ℝ (ball (p 0) ρ ∩ {z | L 0 z < L 0 (p 0)}) ∧
        Convex ℝ (ball (p 0) ρ ∩ {z | L 0 (p 0) < L 0 z}) :=
      ⟨(convex_ball _ _).inter (convex_halfSpace_lt (L 0).toLinearMap.isLinear _),
        (convex_ball _ _).inter (convex_halfSpace_gt (L 0).toLinearMap.isLinear _)⟩
    have huρ : ∀ᶠ t in 𝓝 (0 : ℝ), p 0 + t • v ∈ ball (p 0) ρ := by
      have h2 := (hu 0).continuousAt.tendsto
      rw [zero_smul, add_zero] at h2
      exact h2.eventually (ball_mem_nhds _ hρ)
    obtain ⟨δ, ⟨⟨-, -, hδ⟩, h2, h3⟩, hδ0⟩ := (((eventually_change_sides hγ hinj hγr hcγ
      (hc.differentiable (by simp) s) (hu 0).differentiableAt (by simp [hs]) (by
        rw [(hu 0).deriv, LinearIndependent.pair_iff]
        intro a b hab
        have h2 := congrArg (L 0) hab
        simp only [map_add, map_smul, hc0, smul_eq_mul, mul_zero, add_zero, map_zero, mul_eq_zero,
          hv.ne', or_false] at h2
        refine ⟨h2, ?_⟩
        rw [h2, zero_smul, zero_add] at hab
        exact (smul_eq_zero.1 hab).resolve_right (hcd s))).and (eventually_sub_and_add huρ)).and
          self_mem_nhdsWithin).exists
    refine hδ ((hH hconv.1.isPreconnected inter_subset_left (fun z hz => ?_) hK
      (hKF.trans subset_union_left) hpK (fun z hz hzb hzp => ⟨hzb, ?_⟩) ⟨h2, ?_⟩).symm.trans
      (hH hconv.2.isPreconnected inter_subset_left (fun z hz => ?_) hK'
      (hKG.trans subset_union_right) hpK' (fun z hz hzb hzp => ⟨hzb, ?_⟩) ⟨h3, ?_⟩))
    · rw [hsub]
      exact (sub_neg.2 hz.2).ne
    · have := (hball z hzb).2.1 (hKF hz) hzp
      rwa [hsub, sub_neg] at this
    · simp only [mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
      nlinarith
    · rw [hsub]
      exact (sub_pos.2 hz.2).ne'
    · have := (hball z hzb).2.2 (hKG hz) hzp
      rwa [hsub, sub_pos] at this
    · simp only [mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
      nlinarith
  refine ⟨γ, hγ, hinj, hγr, Subset.antisymm (fun z hz => hmeet z hz.1 hz.2) ?_, f, hf, hγf, hfd⟩
  rintro _ ⟨j, rfl⟩
  refine ⟨.inl (hKF (hpK j)), ?_⟩
  fin_cases j
  exacts [hpC, hp1]

end FurtherNotions.TwistCurve
