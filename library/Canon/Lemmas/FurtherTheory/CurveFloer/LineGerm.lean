/-
Maps of cells made the identity at flat points of the boundary.
-/
import Canon.Lemmas.FurtherTheory.CurveFloer.MarkedDisc

/-!
# Maps of cells at flat points of the boundary

Two Jordan curves are a line near a common point, with the same outside.  A map of their cells
that fixes the point is changed near it to be the identity there.  So there is a map of the cells
of two smooth Jordan curves that is the identity near two common flat points.

## Main results

* `FurtherTheory.CurveFloer.IsCellMap.exists_eq_near`: the change at one point.
* `FurtherTheory.CurveFloer.exists_cellMap_eq_near`: the map with two fixed germs.
-/

open Set Filter Metric Function Jordan FloerAnalysis.CPT
open scoped Topology ContDiff

noncomputable section

namespace FurtherTheory.CurveFloer

variable {J J' : Set ℂ} {Φ : ℂ → ℂ} {p u : ℂ}

/-- The two sides of a Jordan curve at a point where it is a line. -/
theorem exists_sides (hJ : IsJordanCurve J)
    (hflat : ∀ᶠ z in 𝓝 p, (z ∈ J ↔ inner ℝ u (z - p) = 0)) :
    (∀ᶠ z in 𝓝 p, (0 < inner ℝ u (z - p) → z ∈ inside J) ∧
        (inner ℝ u (z - p) < 0 → z ∈ outside J)) ∨
      ∀ᶠ z in 𝓝 p, (0 < inner ℝ u (z - p) → z ∈ outside J) ∧
        (inner ℝ u (z - p) < 0 → z ∈ inside J) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hflat
  have hpJ : p ∈ J := (hball p (mem_ball_self hr)).2 (by simp)
  have hconv : ∀ s : Set ℝ, Convex ℝ s → Convex ℝ (ball p r ∩ {z | inner ℝ u (z - p) ∈ s}) :=
    fun s hs => (convex_ball p r).inter fun x hx y hy a b ha hb hab => by
      have : a • x + b • y - p = a • (x - p) + b • (y - p) := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
      show inner ℝ u (a • x + b • y - p) ∈ s
      rw [this, inner_add_right, inner_smul_right, inner_smul_right]
      exact hs hx hy ha hb hab
  have hside : ∀ s : Set ℝ, Convex ℝ s → 0 ∉ s →
      ball p r ∩ {z | inner ℝ u (z - p) ∈ s} ⊆ inside J ∨
        ball p r ∩ {z | inner ℝ u (z - p) ∈ s} ⊆ outside J := fun s hs h0 => by
    have hdis : Disjoint (ball p r ∩ {z | inner ℝ u (z - p) ∈ s}) J :=
      disjoint_left.2 fun z hz hzJ => h0 ((hball z hz.1).1 hzJ ▸ hz.2)
    rcases (ball p r ∩ {z | inner ℝ u (z - p) ∈ s}).eq_empty_or_nonempty with he | ⟨w, hw⟩
    · exact .inl (he ▸ empty_subset _)
    rcases mem_inside_or_mem_outside (disjoint_left.1 hdis hw) with h | h
    · exact .inl (subset_inside_of_isPreconnected (hconv s hs).isPreconnected hdis hw h)
    · exact .inr (subset_outside_of_isPreconnected (hconv s hs).isPreconnected hdis hw h)
  have hin : ∃ᶠ z in 𝓝 p, z ∈ inside J := mem_closure_iff_frequently.1
    (frontier_subset_closure (hJ.frontier_inside.symm ▸ hpJ))
  have hout : ∃ᶠ z in 𝓝 p, z ∈ outside J := mem_closure_iff_frequently.1
    (frontier_subset_closure (hJ.frontier_outside.symm ▸ hpJ))
  have hb : ∀ᶠ z in 𝓝 p, z ∈ ball p r := ball_mem_nhds p hr
  rcases hside (Ioi 0) (convex_Ioi 0) (by simp) with h1 | h1 <;>
    rcases hside (Iio 0) (convex_Iio 0) (by simp) with h2 | h2
  · obtain ⟨z, hz, hzb⟩ := (hout.and_eventually hb).exists
    rcases lt_trichotomy (inner ℝ u (z - p)) 0 with h | h | h
    · exact absurd hz ((disjoint_inside_outside J).notMem_of_mem_left (h2 ⟨hzb, h⟩))
    · exact absurd ((hball z hzb).2 h) ((disjoint_outside J).notMem_of_mem_left hz)
    · exact absurd hz ((disjoint_inside_outside J).notMem_of_mem_left (h1 ⟨hzb, h⟩))
  · exact .inl (hb.mono fun z hz => ⟨fun h => h1 ⟨hz, h⟩, fun h => h2 ⟨hz, h⟩⟩)
  · exact .inr (hb.mono fun z hz => ⟨fun h => h1 ⟨hz, h⟩, fun h => h2 ⟨hz, h⟩⟩)
  · obtain ⟨z, hz, hzb⟩ := (hin.and_eventually hb).exists
    rcases lt_trichotomy (inner ℝ u (z - p)) 0 with h | h | h
    · exact absurd (h2 ⟨hzb, h⟩) ((disjoint_inside_outside J).notMem_of_mem_left hz)
    · exact absurd ((hball z hzb).2 h) ((disjoint_inside J).notMem_of_mem_left hz)
    · exact absurd (h1 ⟨hzb, h⟩) ((disjoint_inside_outside J).notMem_of_mem_left hz)

/-- A linear map that keeps the orientation and a half plane is joined to the identity by maps that
keep the orientation. -/
theorem planeDet_interpolate_pos {D : ℂ →L[ℝ] ℂ} (hD : 0 < planeDet D) (hu : ‖u‖ = 1)
    (hpos : ∀ y, 0 < inner ℝ u y → 0 ≤ inner ℝ u (D y)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < planeDet (ContinuousLinearMap.id ℝ ℂ + s • (D - ContinuousLinearMap.id ℝ ℂ)) := by
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have huv : inner ℝ u (Complex.I * u) = 0 := by
    simp [Complex.inner]
    ring
  have h1 : 0 ≤ inner ℝ u (D u) := hpos u (huu ▸ one_pos)
  have h2 : inner ℝ u (D (Complex.I * u)) = 0 := by
    by_contra hc
    have h3 := hpos (u + (-(inner ℝ u (D u) + 1) / inner ℝ u (D (Complex.I * u))) • (Complex.I * u))
      (by rw [inner_add_right, inner_smul_right, huu, huv]; norm_num)
    rw [map_add, map_smul, inner_add_right, inner_smul_right, div_mul_cancel₀ _ hc] at h3
    linarith
  have hsq : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, one_pow]
  rw [apply_eq_re_im D u] at h1
  rw [apply_eq_re_im D (Complex.I * u)] at h2
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im] at h1 h2
  have he : planeDet (ContinuousLinearMap.id ℝ ℂ + s • (D - ContinuousLinearMap.id ℝ ℂ)) =
      (1 - s) ^ 2 + s * (1 - s) * ((D 1).re + (D Complex.I).im) + s ^ 2 * planeDet D := by
    simp [planeDet]
    ring
  rw [he]
  unfold planeDet at hD ⊢
  set a := u.re
  set b := u.im
  set p₁ := (D 1).re
  set p₂ := (D 1).im
  set q₁ := (D Complex.I).re
  set q₂ := (D Complex.I).im
  -- the two eigenvalues
  set δ := a * (a * p₁ + b * q₁) + b * (a * p₂ + b * q₂) with hδ
  set α := -b * (-b * p₁ + a * q₁) + a * (-b * p₂ + a * q₂) with hα
  have h2' : a * (-b * p₁ + a * q₁) + b * (-b * p₂ + a * q₂) = 0 := by linarith
  have hδ0 : 0 ≤ δ := by linarith
  have hdet : δ * α = p₁ * q₂ - p₂ * q₁ := by
    rw [hδ, hα]
    linear_combination (-b * (a * p₁ + b * q₁) + a * (a * p₂ + b * q₂)) * h2' +
      (p₁ * q₂ - p₂ * q₁) * (a * a + b * b + 1) * hsq
  have htr : p₁ + q₂ = δ + α := by
    rw [hδ, hα]
    linear_combination -(p₁ + q₂) * hsq
  have hα0 : 0 < α := by
    by_contra h
    nlinarith
  have h4 : 0 ≤ s * (1 - s) * (p₁ + q₂) :=
    mul_nonneg (mul_nonneg hs.1 (sub_nonneg.2 hs.2)) (by linarith)
  rcases hs.1.eq_or_lt with h0 | h0
  · rw [← h0]
    norm_num
  · have h5 : 0 < s ^ 2 * (p₁ * q₂ - p₂ * q₁) := mul_pos (pow_pos h0 2) hD
    nlinarith [sq_nonneg (1 - s)]

/-- A supported family that keeps a line consists of maps of the cell of a Jordan curve which is
this line on the support. -/
theorem isCellMap_of_isSupportedFamily {O : Set ℂ} {Θ : ℝ → ℂ → ℂ}
    (hΘ : Manifold.IsSupportedFamily O Θ) (t : ℝ)
    (hflat : ∀ z ∈ O, (z ∈ J ↔ inner ℝ u (z - p) = 0))
    (hk : ∀ z, inner ℝ u (Θ t z - p) = 0 ↔ inner ℝ u (z - p) = 0) : IsCellMap J J (Θ t) := by
  have hJ : ∀ z, Θ t z ∈ J ↔ z ∈ J := fun z => by
    by_cases hz : z ∈ O
    · rw [hflat z hz, hflat _ ((hΘ.mem_iff t z).2 hz), hk]
    · rw [hΘ.eq_of_notMem t hz]
  refine ⟨⟨univ, isOpen_univ, subset_univ _, (hΘ.contDiff t).contDiffOn⟩,
    (hΘ.bijective t).1.injOn, fun z _ => det_eq_planeDet _ ▸ hΘ.det_fderiv_pos t z, ?_⟩
  ext z
  refine ⟨fun ⟨w, hw, hwz⟩ => hwz ▸ (hJ w).2 hw, fun hz => ?_⟩
  obtain ⟨w, rfl⟩ := (hΘ.bijective t).2 z
  exact mem_image_of_mem _ ((hJ w).1 hz)

/-- **The change at one point.**  A map of cells that fixes a flat point of both boundaries is
changed near this point to be the identity there. -/
theorem IsCellMap.exists_eq_near (hJ : IsJordanCurve J) (h : IsCellMap J J' Φ) (hu : ‖u‖ = 1)
    (hp : Φ p = p) (hflat : ∀ᶠ z in 𝓝 p, z ∈ J ↔ inner ℝ u (z - p) = 0)
    (hflat' : ∀ᶠ z in 𝓝 p, z ∈ J' ↔ inner ℝ u (z - p) = 0)
    (hout : ∃ᶠ z in 𝓝 p, z ∈ outside J ∧ z ∈ outside J') {N : Set ℂ} (hN : N ∈ 𝓝 p) :
    ∃ Φ', IsCellMap J J' Φ' ∧ Φ' =ᶠ[𝓝 p] id ∧ ∀ z ∉ N, Φ' z = Φ z := by
  have hJ' := h.isJordanCurve hJ
  have hpJ : p ∈ J := hflat.self_of_nhds.2 (by simp)
  -- a normal of the line that points inwards
  obtain ⟨v, hv, hvu, hside⟩ : ∃ v : ℂ, ‖v‖ = 1 ∧
      (∀ z, inner ℝ v (z - p) = 0 ↔ inner ℝ u (z - p) = 0) ∧
      ∀ᶠ z in 𝓝 p, (0 < inner ℝ v (z - p) → z ∈ inside J ∧ z ∈ inside J') ∧
        (inner ℝ v (z - p) < 0 → z ∈ outside J ∧ z ∈ outside J') := by
    rcases exists_sides hJ hflat with h1 | h1 <;> rcases exists_sides hJ' hflat' with h2 | h2
    · exact ⟨u, hu, fun z => Iff.rfl, (h1.and h2).mono fun z hz =>
        ⟨fun h => ⟨hz.1.1 h, hz.2.1 h⟩, fun h => ⟨hz.1.2 h, hz.2.2 h⟩⟩⟩
    · obtain ⟨z, ⟨hz, hz'⟩, ⟨h1, h2⟩, h3⟩ := (hout.and_eventually ((h1.and h2).and hflat)).exists
      rcases lt_trichotomy (inner ℝ u (z - p)) 0 with h4 | h4 | h4
      · exact absurd hz' (disjoint_left.1 (disjoint_inside_outside J') (h2.2 h4))
      · exact absurd (h3.2 h4) (disjoint_left.1 (disjoint_outside J) hz)
      · exact absurd hz (disjoint_left.1 (disjoint_inside_outside J) (h1.1 h4))
    · obtain ⟨z, ⟨hz, hz'⟩, ⟨h1, h2⟩, h3⟩ := (hout.and_eventually ((h1.and h2).and hflat)).exists
      rcases lt_trichotomy (inner ℝ u (z - p)) 0 with h4 | h4 | h4
      · exact absurd hz (disjoint_left.1 (disjoint_inside_outside J) (h1.2 h4))
      · exact absurd (h3.2 h4) (disjoint_left.1 (disjoint_outside J) hz)
      · exact absurd hz' (disjoint_left.1 (disjoint_inside_outside J') (h2.1 h4))
    · exact ⟨-u, by rwa [norm_neg], fun z => by rw [inner_neg_left, neg_eq_zero],
        (h1.and h2).mono fun z hz => by
        rw [inner_neg_left, neg_pos, neg_lt_zero]
        exact ⟨fun h => ⟨hz.1.2 h, hz.2.2 h⟩, fun h => ⟨hz.1.1 h, hz.2.1 h⟩⟩⟩
  obtain ⟨O, hO, hJO, hs, hi, -⟩ := h.exists_isOpen hJ
  have hpO : O ∈ 𝓝 p := hO.mem_nhds (hJO (subset_cell J hpJ))
  have hc : Tendsto Φ (𝓝 p) (𝓝 p) := by
    have := (h.contDiffAt (subset_cell J hpJ)).continuousAt
    rwa [ContinuousAt, hp] at this
  -- the map keeps the sides of the line
  have hsign : ∀ᶠ z in 𝓝 p, (0 < inner ℝ v (z - p) → 0 < inner ℝ v (Φ z - p)) ∧
      (inner ℝ v (z - p) < 0 → inner ℝ v (Φ z - p) < 0) ∧
      (inner ℝ v (z - p) = 0 → inner ℝ v (Φ z - p) = 0) := by
    filter_upwards [hside, hc.eventually hside, hflat, hc.eventually hflat', hpO] with
      z h1 h2 h3 h4 hz
    rw [hvu, hvu]
    refine ⟨fun h5 => ?_, fun h5 => ?_, fun h5 => h4.1 (h.image_eq ▸ mem_image_of_mem Φ (h3.2 h5))⟩
    · have h6 : Φ z ∈ inside J' := h.image_inside hJ ▸ mem_image_of_mem Φ (h1.1 h5).1
      rcases lt_trichotomy (inner ℝ v (Φ z - p)) 0 with h7 | h7 | h7
      · exact absurd (h2.2 h7).2 (disjoint_left.1 (disjoint_inside_outside J') h6)
      · exact absurd (h4.2 ((hvu _).1 h7)) (disjoint_left.1 (disjoint_inside J') h6)
      · exact h7
    · have h6 : Φ z ∉ cell J' := fun h6 => by
        obtain ⟨w, hw, hwz⟩ := (h.image_cell hJ).symm.subset h6
        have h7 : z ∈ cell J := hi (hJO hw) hz hwz ▸ hw
        exact disjoint_left.1 (disjoint_cell_outside J) h7 (h1.2 h5).1
      rcases lt_trichotomy (inner ℝ v (Φ z - p)) 0 with h7 | h7 | h7
      · exact h7
      · exact absurd (subset_cell J' (h4.2 ((hvu _).1 h7))) h6
      · exact absurd (inside_subset_cell J' (h2.1 h7).2) h6
  -- the differential keeps the half plane
  have hD : HasFDerivAt Φ (fderiv ℝ Φ p) p :=
    ((h.contDiffAt (subset_cell J hpJ)).differentiableAt (by simp)).hasFDerivAt
  have hDpos : ∀ y, 0 < inner ℝ v y → 0 ≤ inner ℝ v (fderiv ℝ Φ p y) := fun y hy => by
    have hline : HasDerivAt (fun r : ℝ => p + r • y) y 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add p
    have hcomp : HasDerivAt (fun r : ℝ => inner ℝ v (Φ (p + r • y) - p))
        (inner ℝ v (fderiv ℝ Φ p y)) 0 :=
      (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0
        ((hD.comp_hasDerivAt_of_eq 0 hline (by simp)).sub_const p)
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hcomp).mono_left
      (nhdsWithin_mono 0 fun r (hr : r ∈ Ioi (0 : ℝ)) => ne_of_gt hr)) ?_
    have hl : Tendsto (fun r : ℝ => p + r • y) (𝓝[>] 0) (𝓝 p) := by
      have := hline.continuousAt.tendsto
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [hl.eventually hsign, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    rw [slope_def_field]
    simp only [zero_smul, add_zero, hp, sub_self, inner_zero_right, sub_zero]
    refine div_nonneg (hr.1 ?_).le hr0.le
    rw [add_sub_cancel_left, inner_smul_right]
    exact mul_pos hr0 hy
  obtain ⟨W, hWO, hWo, hpW⟩ := _root_.eventually_nhds_iff.1 (hsign.and hpO)
  set f : ℝ → ℂ → ℂ := fun s z => z + s • (Φ z - z) with hf
  have hfs : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W) := by
    have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => Φ q.2) (univ ×ˢ W) :=
      hs.comp contDiff_snd.contDiffOn fun q hq => (hWO _ hq.2).2
    exact contDiff_snd.contDiffOn.add
      (contDiff_fst.contDiffOn.smul (h1.sub contDiff_snd.contDiffOn))
  have hfd : ∀ s, fderiv ℝ (f s) p =
      ContinuousLinearMap.id ℝ ℂ + s • (fderiv ℝ Φ p - ContinuousLinearMap.id ℝ ℂ) := fun s =>
    ((hasFDerivAt_id p).add ((hD.sub (hasFDerivAt_id p)).const_smul s)).fderiv
  obtain ⟨O₁, hO₁, hO₁o, hpO₁⟩ := _root_.eventually_nhds_iff.1 (hflat.and hN)
  obtain ⟨Θ, τ, hΘ, hkeep, -, -, -, hτ, -, hnear⟩ :=
    Manifold.exists_supportedFamily_extending_keeping isCompact_singleton hWo
      (singleton_subset_iff.2 hpW) hfs (fun y _ => by simp [hf]) hO₁o isOpen_empty (by simp)
      (fun s _ => injOn_singleton _ _)
      (fun s hs y hy => by
        rw [mem_singleton_iff.1 hy, hfd]
        exact bijective_of_planeDet_ne_zero (planeDet_interpolate_pos
          (h.planeDet_pos p (subset_cell J hpJ)) hv hDpos hs).ne')
      (fun s _ y hy => .inl (by rw [mem_singleton_iff.1 hy]; simpa [hf, hp] using hpO₁))
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hsides := hkeep (innerSL ℝ v) (inner ℝ v p) v hvv
    (by rw [innerSL_apply_norm, hv, one_mul]) fun r hr y hy => by
      have h1 := (hWO y hy).1
      have h2 : inner ℝ v (f r y) - inner ℝ v p =
          (1 - r) * inner ℝ v (y - p) + r * inner ℝ v (Φ y - p) := by
        simp only [hf, inner_add_right, inner_smul_right, inner_sub_right]
        ring
      have h3 : inner ℝ v y - inner ℝ v p = inner ℝ v (y - p) := (inner_sub_right _ _ _).symm
      show inner ℝ v (f r y) = _ ↔ inner ℝ v y = _
      rw [← sub_eq_zero, h2, ← sub_eq_zero (a := inner ℝ v y), h3]
      have hr0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
      rcases lt_trichotomy (inner ℝ v (y - p)) 0 with h4 | h4 | h4
      · exact iff_of_false (ne_of_lt (convex_Iio (0 : ℝ) h4 (h1.2.1 h4) hr0 hr.1 (by ring))) h4.ne
      · simp only [h4, h1.2.2 h4, mul_zero, add_zero]
      · exact iff_of_false (ne_of_gt (convex_Ioi (0 : ℝ) h4 (h1.1 h4) hr0 hr.1 (by ring))) h4.ne'
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hmap : IsCellMap J J (Θ' 1) :=
    isCellMap_of_isSupportedFamily hΘ' 1 (fun z hz => (hO₁ z hz).1) fun z => by
      have h1 := hsides 1 (Θ' 1 z)
      rw [(hinv 1 z).2] at h1
      have h2 : ∀ w, innerSL ℝ v w - inner ℝ v p = inner ℝ v (w - p) := fun w => by
        rw [inner_sub_right]
        rfl
      rw [h2, h2] at h1
      rw [← hvu, ← hvu, ← sign_eq_zero_iff, ← h1, sign_eq_zero_iff]
  have hnear1 : ∀ᶠ y in 𝓝 p, Θ 1 y = Φ y := by
    rw [nhdsSet_singleton] at hnear
    filter_upwards [hnear] with y hy
    rw [hy 1, hτ]
    simp [hf]
  have hΘp : Θ' 1 p = p := by
    have h1 := (hinv 1 p).1
    rwa [hnear1.self_of_nhds, hp] at h1
  refine ⟨Φ ∘ Θ' 1, h.comp hmap hJ, ?_, fun z hz => ?_⟩
  · have hc' : Tendsto (Θ' 1) (𝓝 p) (𝓝 p) := by
      have := (hΘ'.contDiff 1).continuous.tendsto p
      rwa [hΘp] at this
    filter_upwards [hc'.eventually hnear1] with z hz
    rw [comp_apply, ← hz, (hinv 1 z).2, id]
  · rw [comp_apply, hΘ'.eq_of_notMem 1 fun hzO => hz (hO₁ z hzO).2]

/-- **The map with two fixed germs.**  Between the cells of two smooth Jordan curves that are one
line near each of two common points, with the same outside there, is a map that is the identity
near both points. -/
theorem exists_cellMap_eq_near {γ γ' : Circle → ℂ} (hγ : Continuous γ) (hi : Injective γ)
    (hsm : ∀ p ∈ range γ, PlaneCurve.IsCurveAt (range γ) p) (hγ' : Continuous γ')
    (hi' : Injective γ') (hsm' : ∀ p ∈ range γ', PlaneCurve.IsCurveAt (range γ') p) {P : Bool → ℂ}
    (hP : P true ≠ P false) {u : Bool → ℂ} (hu : ∀ b, ‖u b‖ = 1)
    (hflat : ∀ b, ∀ᶠ z in 𝓝 (P b), z ∈ range γ ↔ inner ℝ (u b) (z - P b) = 0)
    (hflat' : ∀ b, ∀ᶠ z in 𝓝 (P b), z ∈ range γ' ↔ inner ℝ (u b) (z - P b) = 0)
    (hout : ∀ b, ∃ᶠ z in 𝓝 (P b), z ∈ outside (range γ) ∧ z ∈ outside (range γ')) :
    ∃ Φ, IsCellMap (range γ) (range γ') Φ ∧ ∀ b, Φ =ᶠ[𝓝 (P b)] id := by
  have hJ : IsJordanCurve (range γ) := ⟨γ, hγ, hi, rfl⟩
  have hJs : IsJordanCurve (sphere (0 : ℂ) 1) := isJordanCurve_sphere one_pos
  have hmem : ∀ b, P b ∈ range γ := fun b => (hflat b).self_of_nhds.2 (by simp)
  have hmem' : ∀ b, P b ∈ range γ' := fun b => (hflat' b).self_of_nhds.2 (by simp)
  obtain ⟨β, hβ, hβ1, hβ2⟩ := exists_markedDisc hγ hi hsm (hmem true) (hmem false) hP
  obtain ⟨β', hβ', hβ'1, hβ'2⟩ := exists_markedDisc hγ' hi' hsm' (hmem' true) (hmem' false) hP
  obtain ⟨ψ, hψ, hψβ, -⟩ := hβ.exists_inverse hJs
  have hψβ' : ∀ z ∈ sphere (0 : ℂ) 1, ψ (β z) = z := fun z hz =>
    hψβ.self_of_nhdsSet z (subset_cell _ hz)
  have h0 := hβ'.comp hψ hJ
  obtain ⟨Φ₁, h1, h1t, h1f⟩ := h0.exists_eq_near hJ (hu true)
    (by rw [comp_apply, ← hβ1, hψβ' 1 (by simp), hβ'1, hβ1]) (hflat true) (hflat' true) (hout true)
    (isOpen_ne.mem_nhds hP : {z | z ≠ P false} ∈ 𝓝 (P true))
  obtain ⟨N, hN, hPN⟩ : ∃ N ∈ 𝓝 (P false), Nᶜ ∈ 𝓝 (P true) := by
    obtain ⟨V, W, hV, hW, hVP, hWP, hVW⟩ := t2_separation hP
    exact ⟨W, hW.mem_nhds hWP, mem_of_superset (hV.mem_nhds hVP) hVW.subset_compl_right⟩
  obtain ⟨Φ₂, h2, h2f, h2N⟩ := h1.exists_eq_near hJ (hu false)
    (by rw [h1f _ fun h => h rfl, comp_apply, ← hβ2, hψβ' (-1) (by simp), hβ'2, hβ2]) (hflat false)
    (hflat' false) (hout false) hN
  refine ⟨Φ₂, h2, fun b => ?_⟩
  cases b
  · exact h2f
  · filter_upwards [h1t, hPN] with z hz hzN
    rw [h2N z hzN, hz]

end FurtherTheory.CurveFloer
