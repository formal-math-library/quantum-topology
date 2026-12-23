/-
Straight pairs of one edge chart seen in another.
-/
import Canon.Lemmas.HandleCalculus.LineField.LineGerm
import Canon.Lemmas.HandleCalculus.LineField.Proofs.EdgeChart

/-!
# Windows between edge charts

Near all but finitely many points of a common line the straight pairs of one edge chart are pairs
along two constant families of arcs in another.  Two such pairs of arcs are joined by families, so
straight pairs of two charts are joined inside a third along a short piece of the line.

## Main results

* `HandleCalculus.LineField.IsEdgeChart.exists_germ`: the arcs at general points.
* `HandleCalculus.LineField.IsEdgeChart.exists_window`: the joining families.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex Function

namespace HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
  {W X : Set E} {C B : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → E}
  {g h h' : (Fin 4 → ℝ) → E} {ρ ρ' ρ'' : ℝ} {N N' N'' : Set (Fin k → ℝ)} {y : Fin k → ℝ}

/-- The model is preserved by translations along its line. -/
theorem smul_add_mem_lineModel_iff {t : ℝ} {q : Fin 4 → ℝ} :
    t • ![0, 1, 0, 0] + q ∈ lineModel ↔ q ∈ lineModel := by
  simp [lineModel, -Matrix.cons_add, -Matrix.smul_cons]

/-- Near a general point of a common line the straight pairs of the chart `h` are pairs along
two constant families of arcs with straight starts in the chart `g`, which differ from each other's
mirror images. -/
theorem IsEdgeChart.exists_germ (hg : IsEdgeChart W X C B f g ρ N)
    (hh : IsEdgeChart W X C B f h ρ' N') (hy : y ∈ N) (hy' : y ∈ N') (hyB : y ∈ B) :
    ∃ T > (0 : ℝ), ∀ m₁ m₂ : ℝ, m₁ < m₂ → |m₁ - cubeCoord g (f y) 1| < T →
      |m₂ - cubeCoord g (f y) 1| < T →
      ∃ τ₀ ∈ Ioo m₁ m₂, ∃ (c₁ c₂ : ℝ → ℝ) (ω₁ ω₂ : ℝ → Fin 3 → ℝ), ∃ σ > (0 : ℝ),
        ContinuousOn c₁ (Icc 0 1) ∧ ContinuousOn c₂ (Icc 0 1) ∧ c₁ 0 = 0 ∧ c₂ 0 = 0 ∧
        IsSideArc ω₁ ∧ IsSideArc ω₂ ∧
        (∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∃ v : Fin 3 → ℝ, ∀ σ ∈ Icc 0 δ, ω₁ σ = ![1, 0, 0] + σ • v) ∧
        (∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∃ v : Fin 3 → ℝ, ∀ σ ∈ Icc 0 δ, ω₂ σ = ![1, 0, 0] + σ • v) ∧
        (∀ σ ∈ Ioc (0 : ℝ) 1, ω₁ σ ≠ ![ω₂ σ 0, -ω₂ σ 1, ω₂ σ 2]) ∧
        ∀ w ∈ N, cubeCoord g (f w) 0 < σ → |cubeCoord g (f w) 1 - τ₀| < σ → ∀ s ∈ Ioc 0 σ,
          straightPair h f w s = arcPair g f (fun p => c₁ p.2) (fun p => ω₁ p.2)
            (fun p => c₂ p.2) (fun p => ω₂ p.2) w s := by
  set e : Fin 4 → ℝ := ![0, 1, 0, 0] with he
  have hen : ∀ t : ℝ, ‖t • e‖ ≤ |t| := fun t => by
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_
    fin_cases i <;> simp [e]
  have haxis : ∀ {g' : (Fin 4 → ℝ) → E} {r : ℝ} {M : Set (Fin k → ℝ)},
      IsEdgeChart W X C B f g' r M → ∀ w ∈ M, w ∈ B →
        cubeCoord g' (f w) = cubeCoord g' (f w) 1 • e := fun hc w hw hwB => by
    obtain ⟨-, h2, h3, -, hB0⟩ := hc.sheet w hw
    ext i
    fin_cases i <;> simp [e, hB0.1 hwB, h2, h3]
  have hey := haxis hg y hy hyB
  set τ := cubeCoord g (f y) 1
  -- the points of the line near the point
  obtain ⟨T, hT, hline⟩ : ∃ T > (0 : ℝ), ∀ t, |t - τ| < T →
      ∃ w ∈ N, w ∈ N' ∧ w ∈ B ∧ cubeCoord g (f w) = t • e ∧ g (t • e) = f w := by
    obtain ⟨T₁, hT₁, hcov⟩ := Metric.eventually_nhds_iff.1 (hg.cover y hy N' (hh.mem_nhds y hy'))
    refine ⟨min T₁ ρ, lt_min hT₁ hg.pos, fun t ht => ?_⟩
    have hd : ‖t • e - cubeCoord g (f y)‖ ≤ |t - τ| := by rw [hey, ← sub_smul]; exact hen _
    obtain ⟨w, ⟨hwN, hwN'⟩, hw⟩ := hcov (y := t • e)
      (by rw [dist_eq_norm]; exact hd.trans_lt (ht.trans_le (min_le_left _ _)))
      (by simp [e]) (by simp [e]) (by simp [e])
    have hcube : t • e ∈ Icc (-1 : Fin 4 → ℝ) 1 :=
      (hg.mem_model y hy _ (hd.trans (ht.le.trans (min_le_right _ _)))).1
    have hwe : cubeCoord g (f w) = t • e := hw ▸ hg.isPL.1.leftInvOn_invFunOn hcube
    exact ⟨w, hwN, hwN', (hg.sheet w hwN).2.2.2.2.2 (by simp [hwe, e]), hwe, hw⟩
  refine ⟨T, hT, fun m₁ m₂ hm h1 h2 => ?_⟩
  have hIcc : ∀ t ∈ Icc m₁ m₂, |t - τ| < T := fun t ht => abs_lt.2
    ⟨by linarith [(abs_lt.1 h1).1, ht.1], by linarith [(abs_lt.1 h2).2, ht.2]⟩
  -- the parameter in the other chart
  let φ : ℝ → ℝ := fun t => cubeCoord h (g (t • e)) 1
  have hφspec : ∀ t ∈ Icc m₁ m₂, ∃ w ∈ N, w ∈ N' ∧ cubeCoord g (f w) = t • e ∧
      g (t • e) = f w ∧ cubeCoord h (f w) = φ t • e ∧ h (φ t • e) = g (t • e) ∧
        t • e ∈ Icc (-1 : Fin 4 → ℝ) 1 := fun t ht => by
    obtain ⟨w, hwN, hwN', hwB, hwe, hw⟩ := hline t (hIcc t ht)
    have hh' : cubeCoord h (f w) = φ t • e := by
      rw [haxis hh w hwN' hwB]
      simp only [φ, hw]
    exact ⟨w, hwN, hwN', hwe, hw, hh', by rw [← hh', (hh.sheet w hwN').1, hw],
      hwe ▸ hg.coord_mem hwN⟩
  have hφc : ContinuousOn φ (Icc m₁ m₂) := by
    refine (continuous_apply 1).comp_continuousOn ?_
    refine (hh.isPL.continuousOn_invFunOn isCompact_Icc).comp
      (hg.isPL.continuousOn.comp (by fun_prop : Continuous fun t : ℝ => t • e).continuousOn
        fun t ht => ?_) fun t ht => ?_
    · obtain ⟨w, -, -, -, -, -, -, hc⟩ := hφspec t ht
      exact hc
    · obtain ⟨w, -, hw', -, hw, -⟩ := hφspec t ht
      exact hw ▸ hh.mem_image hw'
  have hφi : InjOn φ (Icc m₁ m₂) := fun t ht t' ht' htt => by
    obtain ⟨w, -, -, -, -, -, hw, hc⟩ := hφspec t ht
    obtain ⟨w', -, -, -, -, -, hw', hc'⟩ := hφspec t' ht'
    simpa [e] using congrFun (hg.isPL.1 hc hc' (hw.symm.trans (htt ▸ hw'))) 1
  have hbetween : ∀ t ∈ Ioo (min (φ m₁) (φ m₂)) (max (φ m₁) (φ m₂)),
      ∃ τ' ∈ Ioo m₁ m₂, φ τ' = t := fun t ht => by
    have huI : uIcc m₁ m₂ = Icc m₁ m₂ := uIcc_of_le hm.le
    obtain ⟨τ', hτ', rfl⟩ :=
      intermediate_value_uIcc (huI.symm ▸ hφc) (Ioo_subset_Icc_self ht : t ∈ uIcc (φ m₁) (φ m₂))
    rw [huI] at hτ'
    refine ⟨τ', ⟨hτ'.1.lt_of_ne ?_, hτ'.2.lt_of_ne ?_⟩, rfl⟩ <;> rintro rfl
    · rcases le_total (φ m₁) (φ m₂) with hle | hle
      · exact (min_eq_left hle ▸ ht.1).false
      · exact (max_eq_left hle ▸ ht.2).false
    · rcases le_total (φ m₁) (φ τ') with hle | hle
      · exact (max_eq_right hle ▸ ht.2).false
      · exact (min_eq_right hle ▸ ht.1).false
  have hne : φ m₁ ≠ φ m₂ := fun h' =>
    hm.ne (hφi (left_mem_Icc.2 hm.le) (right_mem_Icc.2 hm.le) h')
  obtain ⟨t₀, ht₀, ρ₁, hρ₁, τ₀, c, Y, hc, hYc, hYi, hYh, hYs, hform⟩ :=
    exists_line_germ hg.isPL hh.isPL (e := e) (fun h' => by simpa [e] using congrFun h' 1)
      (min_lt_max.2 hne) (fun t ht => by
        obtain ⟨τ', hτ', rfl⟩ := hbetween t ht
        obtain ⟨w, hwN, hwN', -, hw, hwh, hh', -⟩ := hφspec τ' (Ioo_subset_Icc_self hτ')
        have hball : ∀ᶠ p in 𝓝 (φ τ' • e), p ∈ Icc (-1 : Fin 4 → ℝ) 1 := by
          filter_upwards [closedBall_mem_nhds _ hh.pos] with p hp
          exact (hh.mem_model w hwN' p (hwh ▸ mem_closedBall_iff_norm.1 hp)).1
        refine hball.and ?_
        have hev : ∀ᶠ p in 𝓝[Icc (-1 : Fin 4 → ℝ) 1] (φ τ' • e), h p ∈ g '' Icc (-1) 1 := by
          refine (tendsto_nhdsWithin_iff.2 ⟨hh.isPL.continuousOn _ hball.self_of_nhds,
            eventually_nhdsWithin_of_forall fun p hp => hh.image_subset (mem_image_of_mem h hp)⟩ :
              Tendsto h _ (𝓝[W] h (φ τ' • e))).eventually_mem ?_
          rw [hh', hw]
          exact hg.mem_nhds_image w hwN
        exact (eventually_nhdsWithin_iff.1 hev).and hball |>.mono fun p hp => hp.1 hp.2)
      (fun t ht => by
        obtain ⟨τ', hτ', rfl⟩ := hbetween t ht
        obtain ⟨w, -, -, -, -, -, hh', hcube⟩ := hφspec τ' (Ioo_subset_Icc_self hτ')
        exact ⟨τ', hcube, hh'.symm⟩)
  obtain ⟨τ', hτ', rfl⟩ := hbetween t₀ ht₀
  obtain ⟨w₀, hw₀, hw₀', hw₀e, hw₀g, hw₀h, hhg, hτcube⟩ := hφspec τ' (Ioo_subset_Icc_self hτ')
  have h00 : (0 : Fin 4 → ℝ) ∈ closedBall 0 ρ₁ := mem_closedBall_self hρ₁.le
  have hY0 : Y 0 = 0 := by simpa using hYh 0 h00 0 (left_mem_Icc.2 zero_le_one)
  obtain rfl : τ₀ = τ' := by
    obtain ⟨-, hin, heq⟩ := hform 0 (by simp [hρ₁.le]) 0 h00
    simp only [add_zero, mul_zero, hY0] at hin heq
    simpa [e] using congrFun (hg.isPL.1 hin hτcube (heq.symm.trans hhg)) 1
  refine ⟨τ₀, hτ', ?_⟩
  -- a small ball round the origin
  obtain ⟨r₁, hr₁, hcovh⟩ := Metric.eventually_nhds_iff.1
    (hh.cover w₀ hw₀' N (hg.mem_nhds w₀ hw₀))
  obtain ⟨r₂, hr₂, hYsmall⟩ := Metric.continuousWithinAt_iff.1 (hYc 0 h00) ρ hg.pos
  obtain ⟨ρ₂, hρ₂, hρ₂1, hρ₂2, hρ₂3, hρ₂4⟩ : ∃ ρ₂ > (0 : ℝ),
      ρ₂ ≤ ρ₁ / 2 ∧ ρ₂ ≤ ρ' ∧ ρ₂ < r₁ ∧ ρ₂ < r₂ := by
    refine ⟨min (min (ρ₁ / 2) ρ') (min r₁ r₂ / 2), lt_min (lt_min (by linarith) hh.pos)
      (by linarith [lt_min hr₁ hr₂]), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩ <;>
      linarith [min_le_left r₁ r₂, min_le_right r₁ r₂, lt_min hr₁ hr₂,
        min_le_right (min (ρ₁ / 2) ρ') (min r₁ r₂ / 2)]
  have hsub : closedBall (0 : Fin 4 → ℝ) ρ₂ ⊆ closedBall 0 ρ₁ :=
    closedBall_subset_closedBall (by linarith)
  have hYe : ∀ p a, p ∈ closedBall (0 : Fin 4 → ℝ) ρ₂ → p + a • e ∈ closedBall (0 : Fin 4 → ℝ) ρ₂ →
      Y (p + a • e) = Y p + (c * a) • e := fun p a hp hpa => by
    have h1 := mem_closedBall_zero_iff.1 hp
    have h2 := mem_closedBall_zero_iff.1 hpa
    have ha : |a| ≤ ρ₁ := by
      have e1 := (norm_le_pi_norm (p + a • e) 1).trans h2
      have e2 := (norm_le_pi_norm p 1).trans h1
      simp only [e, Pi.add_apply, Pi.smul_apply, Matrix.cons_val, smul_eq_mul, mul_one,
        Real.norm_eq_abs] at e1 e2
      calc |a| = |(p 1 + a) - p 1| := by ring_nf
        _ ≤ |p 1 + a| + |p 1| := abs_sub _ _
        _ ≤ ρ₁ := by linarith
    obtain ⟨-, i1, e1⟩ := hform a ha p (hsub hp)
    obtain ⟨-, i2, e2⟩ := hform 0 (by simp [hρ₁.le]) (p + a • e) (hsub hpa)
    simp only [add_zero, mul_zero] at i2 e2
    rw [show (φ τ₀ + a) • e + p = φ τ₀ • e + (p + a • e) by rw [add_smul]; abel] at e1
    have := hg.isPL.1 i2 i1 (e2.symm.trans e1)
    rw [add_smul, add_assoc] at this
    rw [add_left_cancel this, add_comm]
  have hYX : ∀ p ∈ closedBall (0 : Fin 4 → ℝ) ρ₂, Y p ∈ lineModel ↔ p ∈ lineModel := fun p hp => by
    obtain ⟨-, -, he'⟩ := hform 0 (by simp [hρ₁.le]) p (hsub hp)
    simp only [add_zero, mul_zero] at he'
    have hd : ‖Y p‖ < ρ := by
      have := hYsmall (hsub hp) (by
        rw [dist_zero_right]; exact (mem_closedBall_zero_iff.1 hp).trans_lt hρ₂4)
      rwa [hY0, dist_zero_right] at this
    have hmg := (hg.mem_model w₀ hw₀ (τ₀ • e + Y p) (by simpa [hw₀e] using hd.le)).2
    have hmh := (hh.mem_model w₀ hw₀' (φ τ₀ • e + p)
      (by simpa [hw₀h] using (mem_closedBall_zero_iff.1 hp).trans hρ₂2)).2
    rw [smul_add_mem_lineModel_iff] at hmg hmh
    rw [← hmg, ← he', hmh]
  obtain ⟨μ, β, hμ, hYd⟩ : ∃ μ β : ℝ, 0 < μ ∧
      ∀ a ∈ Icc 0 ρ₂, Y ![a, 0, 0, 0] = ![a * μ, a * β, 0, 0] := by
    set p : Fin 4 → ℝ := ![ρ₂, 0, 0, 0]
    have hp : p ∈ closedBall (0 : Fin 4 → ℝ) ρ₂ := mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg hρ₂.le).2 fun i => by
        fin_cases i <;> simp [p, abs_of_pos hρ₂, hρ₂.le])
    obtain ⟨w, ⟨hwN', hwN⟩, hw⟩ := hcovh (y := φ τ₀ • e + p)
      (by rw [hw₀h, dist_eq_norm, add_sub_cancel_left]
          exact (mem_closedBall_zero_iff.1 hp).trans_lt hρ₂3)
      (by simp [e, p, hρ₂.le]) (by simp [e, p]) (by simp [e, p])
    obtain ⟨hcube, hin, hval⟩ := hform 0 (by simp [hρ₁.le]) p (hsub hp)
    simp only [add_zero, mul_zero] at hcube hin hval
    have hcg : cubeCoord g (f w) = τ₀ • e + Y p :=
      (congrArg (cubeCoord g) (hw.symm.trans hval)).trans (hg.isPL.1.leftInvOn_invFunOn hin)
    have hch : cubeCoord h (f w) = φ τ₀ • e + p :=
      hw ▸ hh.isPL.1.leftInvOn_invFunOn hcube
    obtain ⟨-, g2, g3, g0, gB⟩ := hg.sheet w hwN
    obtain ⟨-, -, -, -, kB⟩ := hh.sheet w hwN'
    have hwB : w ∉ B := fun hb => hρ₂.ne' (by simpa [hch, e, p] using kB.1 hb)
    rw [hcg] at g2 g3 g0 gB
    simp [e] at g2 g3 g0 gB
    refine ⟨Y p 0 / ρ₂, Y p 1 / ρ₂, div_pos (g0.lt_of_ne' fun h' => hwB (gB.2 h')) hρ₂,
      fun a ha => ?_⟩
    have := hYh p (hsub hp) (a / ρ₂) ⟨div_nonneg ha.1 hρ₂.le, (div_le_one hρ₂).2 ha.2⟩
    rw [show (a / ρ₂) • p = ![a, 0, 0, 0] by
      ext i; fin_cases i <;> simp [p, hρ₂.ne']] at this
    rw [this]
    ext i
    fin_cases i <;> simp [g2, g3] <;> ring
  obtain ⟨K, hK, c₁, c₂, ω₁, ω₂, hc₁, hc₂, hc₁0, hc₂0, hω₁, hω₂, hl₁, hl₂, hne₁₂, hpair⟩ :=
    exists_germ_arcs hc hρ₂ hμ (hYc.mono hsub) (hYi.mono hsub) (fun p hp => hYh p (hsub hp))
      (fun p v hv => hYs p v fun a ha => hsub (hv a ha)) hYe hYX hYd
  set D := 1 + 1 / μ + (1 + |β| / μ) / |c|
  have hc' : 0 < |c| := abs_pos.2 hc
  have hD : 0 < D := by positivity
  refine ⟨c₁, c₂, ω₁, ω₂, min K ρ₂ / D, div_pos (lt_min hK hρ₂) hD, hc₁, hc₂, hc₁0, hc₂0, hω₁,
    hω₂, hl₁, hl₂, hne₁₂, fun w hw hR hT s hs => ?_⟩
  obtain ⟨hgw, -, -, h0, -⟩ := hg.sheet w hw
  set R := cubeCoord g (f w) 0
  set T' := cubeCoord g (f w) 1
  set σ := min K ρ₂ / D
  have hσD : σ * D = min K ρ₂ := div_mul_cancel₀ _ hD.ne'
  have hσ : 0 ≤ σ := (div_pos (lt_min hK hρ₂) hD).le
  set r := R / μ
  set dt := (T' - τ₀ - β * r) / c
  have hr : 0 ≤ r := div_nonneg h0 hμ.le
  have hrσ : r ≤ σ * (1 / μ) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right hR.le hμ.le
  have hbig : 0 ≤ σ * ((1 + |β| / μ) / |c|) := by positivity
  have hsum : σ + σ * (1 / μ) + σ * ((1 + |β| / μ) / |c|) = min K ρ₂ := by
    rw [← hσD]; simp only [D]; ring
  have hrs : r + s ≤ min K ρ₂ := by linarith [hs.2]
  have hdt : |dt| ≤ ρ₁ := by
    have h1 : |T' - τ₀ - β * r| ≤ σ * (1 + |β| / μ) := by
      refine (abs_sub _ _).trans ?_
      rw [mul_add, mul_one, abs_mul, abs_of_nonneg hr,
        show σ * (|β| / μ) = |β| * (σ * (1 / μ)) by ring]
      exact add_le_add hT.le (mul_le_mul_of_nonneg_left hrσ (abs_nonneg _))
    rw [show |dt| = |T' - τ₀ - β * r| / |c| from abs_div _ _]
    have h2 : σ * ((1 + |β| / μ) / |c|) ≤ ρ₂ := by
      have : 0 ≤ σ * (1 / μ) := mul_nonneg hσ (by positivity)
      linarith [min_le_right K ρ₂]
    calc |T' - τ₀ - β * r| / |c| ≤ σ * (1 + |β| / μ) / |c| :=
          div_le_div_of_nonneg_right h1 hc'.le
      _ ≤ ρ₁ := by rw [mul_div_assoc]; linarith
  have hmem : ∀ a, |a| ≤ s → ![r - s / 2, -(s / 2), a, 0] ∈ closedBall (0 : Fin 4 → ℝ) ρ₂ :=
    fun a ha => mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hρ₂.le).2 fun i => by
      have := min_le_right K ρ₂
      have := hs.1
      fin_cases i <;> simp
      · exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [abs_of_pos hs.1]; linarith
      · linarith
      · exact hρ₂.le)
  have hmem0 : ![r, 0, 0, 0] ∈ closedBall (0 : Fin 4 → ℝ) ρ₂ :=
    mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hρ₂.le).2 fun i => by
      have := min_le_right K ρ₂
      fin_cases i <;> simp [abs_of_nonneg hr, hρ₂.le]; linarith [hs.1])
  have hshift : τ₀ + c * dt = T' - β * r := by
    simp only [dt, mul_div_cancel₀ _ hc]; ring
  have hcoord : cubeCoord g (f w) = ![μ * r, T', 0, 0] := by
    rw [hg.coord_eq hw, show μ * r = R from mul_div_cancel₀ _ hμ.ne']
  -- the coordinates in the other chart
  have hwh : cubeCoord h (f w) = (φ τ₀ + dt) • e + ![r, 0, 0, 0] := by
    obtain ⟨hcube, -, hval⟩ := hform dt hdt _ (hsub hmem0)
    refine (congrArg (cubeCoord h) ?_).trans (hh.isPL.1.leftInvOn_invFunOn hcube)
    rw [hval, ← hgw, hshift, hYd r ⟨hr, by linarith [min_le_right K ρ₂, hs.1]⟩, hcoord]
    congr 1
    ext i
    fin_cases i <;> simp [e] <;> ring
  have hpush : straightPush (cubeCoord h (f w)) s =
      (φ τ₀ + dt) • e + ![r - s / 2, -(s / 2), s, 0] ∧
      sideFlip (straightPush (cubeCoord h (f w)) s) =
        (φ τ₀ + dt) • e + ![r - s / 2, -(s / 2), -s, 0] := by
    rw [hwh]
    constructor <;> ext i <;> fin_cases i <;> simp [e, straightPush, sideFlip] <;> ring
  have hpl := hform dt hdt _ (hsub (hmem s (abs_of_pos hs.1).le))
  have hmi := hform dt hdt _ (hsub (hmem (-s) (by rw [abs_neg, abs_of_pos hs.1])))
  rw [straightPair, hpush.2, hpush.1, hpl.2.2, hmi.2.2, hshift, arcPair, hcoord]
  have := congrArg (Sym2.map g) (hpair r s T' hr hs.1.le (hrs.trans (min_le_left _ _)))
  simpa only [Sym2.map_mk, Prod.map_apply] using this

/-- **Windows.**  On a short piece of a common line distinct families of arcs in one edge chart
join the straight pairs of two others: in the middle their shifts along the line differ. -/
theorem IsEdgeChart.exists_window (hg : IsEdgeChart W X C B f g ρ N)
    (hh : IsEdgeChart W X C B f h ρ' N') (hh' : IsEdgeChart W X C B f h' ρ'' N'')
    (hy : y ∈ N) (hy' : y ∈ N') (hy'' : y ∈ N'') (hyB : y ∈ B) :
    ∃ T₀ > (0 : ℝ), ∀ T ∈ Ioo 0 T₀, ∃ (τ₁ τ₂ : ℝ) (σ : ℝ) (c c' : ℝ × ℝ → ℝ)
      (ω ω' : ℝ × ℝ → Fin 3 → ℝ), IsArcFamily c ω ∧ IsArcFamily c' ω' ∧
        AreDistinctArcs c ω c' ω' ∧ 0 < σ ∧
        cubeCoord g (f y) 1 - T < τ₁ - σ ∧ τ₁ < cubeCoord g (f y) 1 ∧
        cubeCoord g (f y) 1 < τ₂ ∧ τ₂ + σ < cubeCoord g (f y) 1 + T ∧
        ∀ w ∈ N, cubeCoord g (f w) 0 < σ → ∀ s ∈ Ioc 0 σ,
          (cubeCoord g (f w) 1 ∈ Ioc (τ₁ - σ) τ₁ →
            arcPair g f c ω c' ω' w s = straightPair h f w s) ∧
          (cubeCoord g (f w) 1 ∈ Ico τ₂ (τ₂ + σ) →
            arcPair g f c ω c' ω' w s = straightPair h' f w s) := by
  obtain ⟨Ta, hTa, ha⟩ := hg.exists_germ hh hy hy' hyB
  obtain ⟨Tb, hTb, hb⟩ := hg.exists_germ hh' hy hy'' hyB
  set τ := cubeCoord g (f y) 1
  refine ⟨min Ta Tb, lt_min hTa hTb, fun T hT => ?_⟩
  have hT1 : T < Ta := hT.2.trans_le (min_le_left _ _)
  have hT2 : T < Tb := hT.2.trans_le (min_le_right _ _)
  have h0 : 0 < T := hT.1
  obtain ⟨τ₁, hτ₁, a₁, a₂, α₁, α₂, σa, hσa, ha₁, ha₂, ha₁0, ha₂0, hα₁, hα₂, hla₁, hla₂, hdα, hea⟩ :=
    ha (τ - T / 2) (τ - T / 4) (by linarith) (abs_lt.2 ⟨by linarith, by linarith⟩)
      (abs_lt.2 ⟨by linarith, by linarith⟩)
  obtain ⟨τ₂, hτ₂, b₁, b₂, β₁, β₂, σb, hσb, hb₁, hb₂, hb₁0, hb₂0, hβ₁, hβ₂, hlb₁, hlb₂, hdβ, heb⟩ :=
    hb (τ + T / 4) (τ + T / 2) (by linarith) (abs_lt.2 ⟨by linarith, by linarith⟩)
      (abs_lt.2 ⟨by linarith, by linarith⟩)
  obtain ⟨G₁, hG₁, hG₁e, hG₁a⟩ := exists_sideArcs hα₁ hβ₁ hla₁ hlb₁
  obtain ⟨G₂, hG₂, hG₂e, hG₂a⟩ := exists_sideArcs hα₂ hβ₂ hla₂ hlb₂
  have hlt : τ₁ < τ₂ := by linarith [hτ₁.2, hτ₂.1]
  let u : ℝ → ℝ := fun t => max 0 (min 1 ((t - τ₁) / (τ₂ - τ₁)))
  have hu : Continuous u := by fun_prop
  have huI : ∀ t, u t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hu0 : ∀ t ≤ τ₁, u t = 0 := fun t ht => max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  have hu1 : ∀ t ≥ τ₂, u t = 1 := fun t ht => by
    have : 1 ≤ (t - τ₁) / (τ₂ - τ₁) := (one_le_div (by linarith)).2 (by linarith)
    simp [u, min_eq_left this]
  let wa : ℝ → ℝ := fun v => max 0 (1 - 3 * v)
  let wb : ℝ → ℝ := fun v => max 0 (3 * v - 2)
  let u' : ℝ → ℝ := fun t => max 0 (min 1 (3 * u t - 1))
  have hu'I : ∀ t, u' t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hfam : ∀ {a b : ℝ → ℝ} {G : ℝ × ℝ → Fin 3 → ℝ} (η : ℝ), ContinuousOn a (Icc 0 1) →
      ContinuousOn b (Icc 0 1) → a 0 = 0 → b 0 = 0 → ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1) →
      (∀ v ∈ Icc (0 : ℝ) 1, IsSideArc fun σ => G (v, σ)) →
      IsArcFamily (fun p => wa (u p.1) * a p.2 + wb (u p.1) * b p.2 +
        η * (1 - wa (u p.1) - wb (u p.1)) * p.2) fun p => G (u' p.1, p.2) := by
    intro a b G η hac hbc ha0 hb0 hG hGa
    have hu' : Continuous fun p : ℝ × ℝ => u' p.1 := by fun_prop
    have hwa : Continuous fun p : ℝ × ℝ => wa (u p.1) := by fun_prop
    have hwb : Continuous fun p : ℝ × ℝ => wb (u p.1) := by fun_prop
    refine ⟨?_, hG.comp (hu'.continuousOn.prodMk continuousOn_snd) fun p hp => ⟨hu'I _, hp.2⟩,
      fun t => ?_, fun t => hGa _ (hu'I t)⟩
    · exact ((hwa.continuousOn.mul (hac.comp continuousOn_snd fun p hp => hp.2)).add
        (hwb.continuousOn.mul (hbc.comp continuousOn_snd fun p hp => hp.2))).add
        ((continuous_const.mul ((continuous_const.sub hwa).sub hwb)).continuousOn.mul
          continuousOn_snd)
    · simp [ha0, hb0]
  refine ⟨τ₁, τ₂, min (min σa σb) (T / 4), _, _, _, _,
    hfam 1 ha₁ hb₁ ha₁0 hb₁0 hG₁ hG₁a, hfam (-1) ha₂ hb₂ ha₂0 hb₂0 hG₂ hG₂a, fun t σ hσ => ?_,
    lt_min (lt_min hσa hσb) (by linarith), ?_, by linarith [hτ₁.2], by linarith [hτ₂.1], ?_,
    fun w hw hR s hs => ⟨fun hwT => ?_, fun hwT => ?_⟩⟩
  · have hσI := Ioc_subset_Icc_self hσ
    rcases le_or_gt (u t) (1 / 3) with h1 | h1
    · refine .inr ?_
      have e : u' t = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      simpa [e, (hG₁e σ hσI).1, (hG₂e σ hσI).1] using hdα σ hσ
    rcases le_or_gt (2 / 3) (u t) with h2 | h2
    · refine .inr ?_
      have e : u' t = 1 := by simp [u', min_eq_left (show 1 ≤ 3 * u t - 1 by linarith)]
      simpa [e, (hG₁e σ hσI).2, (hG₂e σ hσI).2] using hdβ σ hσ
    · refine .inl ?_
      have ea : wa (u t) = 0 := max_eq_left (by linarith)
      have eb : wb (u t) = 0 := max_eq_left (by linarith)
      simp only [ea, eb]
      intro e
      linarith [hσ.1]
  · linarith [hτ₁.1, min_le_right (min σa σb) (T / 4)]
  · linarith [hτ₂.2, min_le_right (min σa σb) (T / 4)]
  · set σ := min (min σa σb) (T / 4)
    have hσa' : σ ≤ σa := (min_le_left _ _).trans (min_le_left _ _)
    rw [hea w hw (hR.trans_le hσa') (abs_lt.2 ⟨by linarith [hwT.1], by linarith [hwT.2]⟩) s
      ⟨hs.1, hs.2.trans hσa'⟩]
    obtain ⟨hq, -, -, h00, -⟩ := hg.sheet w hw
    have hp := arcParam_mem h00 hs.1.le
    simp [arcPair, arcPush, wa, wb, u', hu0 _ hwT.2, (hG₁e _ hp).1, (hG₂e _ hp).1]
  · set σ := min (min σa σb) (T / 4)
    have hσb' : σ ≤ σb := (min_le_left _ _).trans (min_le_right _ _)
    rw [heb w hw (hR.trans_le hσb') (abs_lt.2 ⟨by linarith [hwT.1], by linarith [hwT.2]⟩) s
      ⟨hs.1, hs.2.trans hσb'⟩]
    obtain ⟨hq, -, -, h00, -⟩ := hg.sheet w hw
    have hp := arcParam_mem h00 hs.1.le
    norm_num [arcPair, arcPush, wa, wb, u', hu1 _ hwT.1, (hG₁e _ hp).2, (hG₂e _ hp).2]

end HandleCalculus.LineField

end
