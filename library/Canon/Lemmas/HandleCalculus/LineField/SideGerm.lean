/-
The side arcs of a transition between charts along a triple line.
-/
import Canon.Lemmas.HandleCalculus.LineField.SidePush

/-!
# Side arcs of a transition

The homogeneous part of a transition of charts at a general point of a triple line carries the
straight pushes of the first chart to pushes along two side arcs with straight starts in the
second, one on either side, which differ from each other's mirror images after the start.

## Main results

* `HandleCalculus.LineField.exists_germ_arcs`: the arcs.
-/

noncomputable section

open Set Filter Topology

namespace HandleCalculus.LineField

/-- The part of a point across the axis. -/
def crossPart (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![x 0, x 2, x 3]

/-- The model only sees the part across the axis. -/
theorem mem_lineModel_iff_crossPart {x : Fin 4 → ℝ} :
    x ∈ lineModel ↔ crossPart x 2 = 0 ∧ |crossPart x 1| = -(2 * min 0 (crossPart x 0)) :=
  Iff.rfl

/-- Multiples of the end of a side, `η = 1` for `A` and `η = -1` for `B`, lie in the model. -/
theorem mem_lineModel_of_crossPart {x : Fin 4 → ℝ} {m η : ℝ} (hm : 0 ≤ m) (hη : η = 1 ∨ η = -1)
    (h : crossPart x = m • ![-(1 / 2), η, 0]) : x ∈ lineModel := by
  rw [mem_lineModel_iff_crossPart, h]
  simp only [Pi.smul_apply, smul_eq_mul]
  have : m * -(1 / 2) ≤ 0 := by nlinarith
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [min_eq_right this]
  rcases hη with rfl | rfl <;> simp [abs_of_nonneg hm] <;> ring

/-- A point of the model off the first sheet's plane lies on one of the other two sheets. -/
theorem crossPart_eq_of_mem_lineModel {x : Fin 4 → ℝ} (h : x ∈ lineModel) :
    (0 ≤ x 0 ∧ crossPart x = x 0 • ![1, 0, 0]) ∨ (x 2 ≠ 0 ∧ ∃ η : ℝ, (η = 1 ∨ η = -1) ∧
      crossPart x = |x 2| • ![-(1 / 2), η, 0]) := by
  obtain ⟨h3, h2⟩ := h
  rcases le_or_gt 0 (x 0) with h0 | h0
  · rw [min_eq_left h0, mul_zero, neg_zero, abs_eq_zero] at h2
    exact .inl ⟨h0, by ext i; fin_cases i <;> simp [crossPart, h2, h3]⟩
  · rw [min_eq_right h0.le] at h2
    refine .inr ⟨fun e => by rw [e, abs_zero] at h2; linarith, ?_⟩
    rcases abs_choice (x 2) with e | e
    · refine ⟨1, .inl rfl, ?_⟩
      ext i; fin_cases i <;> simp [crossPart, h3]
      · rw [h2]; ring
      · exact e.symm
    · refine ⟨-1, .inr rfl, ?_⟩
      ext i; fin_cases i <;> simp [crossPart, h3]
      · rw [h2]; ring
      · linarith

/-- Two directions with one projection are proportional. -/
theorem eq_smul_of_stereo_eq {x y : Fin 3 → ℝ} (hx : 0 < stereoDen x) (hy : 0 < stereoDen y)
    (h : stereo x = stereo y) : x = (stereoDen x / stereoDen y) • y := by
  conv_rhs => arg 2; rw [← stereoDen_smul_stereoInv hy]
  rw [smul_smul, div_mul_cancel₀ _ hy.ne', ← h, stereoDen_smul_stereoInv hx]

/-- The straight push of the height `(1 - σ) / μ` for the time `σ` to the side `η`. -/
def unitPush (μ η σ : ℝ) : Fin 4 → ℝ :=
  ![(1 - σ) / μ - σ / 2, -(σ / 2), η * σ, 0]

/-- The part of the straight push across the axis. -/
theorem crossPart_unitPush (μ η σ : ℝ) :
    crossPart (unitPush μ η σ) = ((1 - σ) / μ) • ![1, 0, 0] + σ • ![-(1 / 2), η, 0] := by
  ext i; fin_cases i <;> simp [crossPart, unitPush] <;> ring

variable {ρ μ c β : ℝ} {Y : (Fin 4 → ℝ) → Fin 4 → ℝ}

/-- Proportional images have proportional sources, across the axis. -/
theorem crossPart_eq_of_map (hc : c ≠ 0) (hρ : 0 < ρ)
    (hYi : InjOn Y (Metric.closedBall 0 ρ))
    (hYh : ∀ y ∈ Metric.closedBall (0 : Fin 4 → ℝ) ρ, ∀ k ∈ Icc (0 : ℝ) 1, Y (k • y) = k • Y y)
    (hYe : ∀ y k, y ∈ Metric.closedBall (0 : Fin 4 → ℝ) ρ →
      y + k • ![0, 1, 0, 0] ∈ Metric.closedBall (0 : Fin 4 → ℝ) ρ →
        Y (y + k • ![0, 1, 0, 0]) = Y y + (c * k) • ![0, 1, 0, 0])
    {p q : Fin 4 → ℝ} (hp : p ∈ Metric.closedBall 0 ρ) (hq : q ∈ Metric.closedBall 0 ρ) {t : ℝ}
    (ht : 0 ≤ t) (h : crossPart (Y p) = t • crossPart (Y q)) :
    crossPart p = t • crossPart q := by
  set e : Fin 4 → ℝ := ![0, 1, 0, 0]
  set a := (Y p 1 - t * Y q 1) / c
  set η := min 1 (ρ / ((t + |a| + 1) * (ρ + 1)))
  have hden : 0 < (t + |a| + 1) * (ρ + 1) := by positivity
  have hη : 0 < η := lt_min one_pos (div_pos hρ hden)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηt : η * (t + |a| + 1) * (ρ + 1) ≤ ρ := by
    rw [mul_assoc, ← le_div_iff₀ hden]; exact min_le_right _ _
  have hta : 0 < t + |a| + 1 := by positivity
  have hηt1 : η * t ≤ 1 := by
    have h1 : η * t * 1 ≤ η * (t + |a| + 1) * (ρ + 1) := by
      gcongr
      · linarith [abs_nonneg a]
      · linarith
    have : η * (t + |a| + 1) ≤ 1 := by
      by_contra hgt
      nlinarith [mul_lt_mul_of_pos_right (not_le.1 hgt) (by linarith : (0 : ℝ) < ρ + 1)]
    nlinarith [abs_nonneg a]
  have hηq : (η * t) • q ∈ Metric.closedBall (0 : Fin 4 → ℝ) ρ := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (mul_nonneg hη.le ht)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hηt1).trans (mem_closedBall_zero_iff.1 hq)
  have hmem : (η * t) • q + (η * a) • e ∈ Metric.closedBall (0 : Fin 4 → ℝ) ρ := by
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    have he : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      fin_cases i <;> simp [e]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hη.le ht), Real.norm_eq_abs,
      abs_mul, abs_of_pos hη]
    calc η * t * ‖q‖ + η * |a| * ‖e‖ ≤ η * t * (ρ + 1) + η * |a| * (ρ + 1) := by
          gcongr
          · linarith [mem_closedBall_zero_iff.1 hq]
          · linarith
      _ ≤ η * (t + |a| + 1) * (ρ + 1) := by nlinarith
      _ ≤ ρ := hηt
  have heq : Y ((η * t) • q + (η * a) • e) = Y (η • p) := by
    rw [hYe _ _ hηq hmem, hYh q hq _ ⟨mul_nonneg hη.le ht, hηt1⟩, hYh p hp η ⟨hη.le, hη1⟩]
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [crossPart] at h0 h1 h2
    have hca : c * a = Y p 1 - t * Y q 1 := mul_div_cancel₀ _ hc
    ext i
    fin_cases i <;> simp [e]
    · linear_combination -η * h0
    · linear_combination η * hca
    · linear_combination -η * h1
    · linear_combination -η * h2
  have hηp : η • p ∈ Metric.closedBall (0 : Fin 4 → ℝ) ρ := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hη.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hη1).trans (mem_closedBall_zero_iff.1 hp)
  have hpq := hYi hmem hηp heq
  refine smul_right_injective _ hη.ne' (?_ : η • crossPart p = η • t • crossPart q)
  have g : ∀ i, η * p i = η * t * q i + η * a * e i := fun i => by
    have := congrFun hpq i
    simp at this
    exact this.symm
  ext i
  fin_cases i <;> simp [crossPart]
  · simpa [e, mul_assoc, hη.ne'] using g 0
  · simpa [e, mul_assoc, hη.ne'] using g 2
  · simpa [e, mul_assoc, hη.ne'] using g 3

/-- **The arcs of a transition.**  The straight pushes of the source are pushes along two arcs. -/
theorem exists_germ_arcs (hc : c ≠ 0) (hρ : 0 < ρ) (hμ : 0 < μ)
    (hYc : ContinuousOn Y (Metric.closedBall 0 ρ)) (hYi : InjOn Y (Metric.closedBall 0 ρ))
    (hYh : ∀ y ∈ Metric.closedBall (0 : Fin 4 → ℝ) ρ, ∀ k ∈ Icc (0 : ℝ) 1, Y (k • y) = k • Y y)
    (hYs : ∀ y v, (∀ k ∈ Icc (0 : ℝ) 1, y + k • v ∈ Metric.closedBall (0 : Fin 4 → ℝ) ρ) →
      ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ u, ∀ k ∈ Icc 0 δ, Y (y + k • v) = Y y + k • u)
    (hYe : ∀ y k, y ∈ Metric.closedBall (0 : Fin 4 → ℝ) ρ →
      y + k • ![0, 1, 0, 0] ∈ Metric.closedBall (0 : Fin 4 → ℝ) ρ →
        Y (y + k • ![0, 1, 0, 0]) = Y y + (c * k) • ![0, 1, 0, 0])
    (hYX : ∀ y ∈ Metric.closedBall (0 : Fin 4 → ℝ) ρ, Y y ∈ lineModel ↔ y ∈ lineModel)
    (hYd : ∀ a ∈ Icc 0 ρ, Y ![a, 0, 0, 0] = ![a * μ, a * β, 0, 0]) :
    ∃ K > (0 : ℝ), ∃ (c₁ c₂ : ℝ → ℝ) (ω₁ ω₂ : ℝ → Fin 3 → ℝ),
      ContinuousOn c₁ (Icc 0 1) ∧ ContinuousOn c₂ (Icc 0 1) ∧ c₁ 0 = 0 ∧ c₂ 0 = 0 ∧
      IsSideArc ω₁ ∧ IsSideArc ω₂ ∧
      (∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∃ v : Fin 3 → ℝ, ∀ σ ∈ Icc 0 δ, ω₁ σ = ![1, 0, 0] + σ • v) ∧
      (∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∃ v : Fin 3 → ℝ, ∀ σ ∈ Icc 0 δ, ω₂ σ = ![1, 0, 0] + σ • v) ∧
      (∀ σ ∈ Ioc (0 : ℝ) 1, ω₁ σ ≠ ![ω₂ σ 0, -ω₂ σ 1, ω₂ σ 2]) ∧
      ∀ r s t : ℝ, 0 ≤ r → 0 ≤ s → r + s ≤ K →
        s((t - β * r) • ![0, 1, 0, 0] + Y ![r - s / 2, -(s / 2), s, 0],
            (t - β * r) • ![0, 1, 0, 0] + Y ![r - s / 2, -(s / 2), -s, 0]) =
          s(arcPush (fun p => c₁ p.2) (fun p => ω₁ p.2) ![μ * r, t, 0, 0] s,
            sideFlip (arcPush (fun p => c₂ p.2) (fun p => ω₂ p.2) ![μ * r, t, 0, 0] s)) := by
  set L := 1 / μ + 2
  have hL : 0 < L := by positivity
  set κ := ρ / L
  have hκ : 0 < κ := div_pos hρ hL
  have hsize : ∀ η : ℝ, η = 1 ∨ η = -1 → ∀ σ ∈ Icc (0 : ℝ) 1,
      κ • unitPush μ η σ ∈ Metric.closedBall (0 : Fin 4 → ℝ) ρ := by
    intro η hη σ hσ
    have h : ‖unitPush μ η σ‖ ≤ L := (pi_norm_le_iff_of_nonneg hL.le).2 fun i => by
      have h1 : 0 ≤ (1 - σ) / μ := div_nonneg (by linarith [hσ.2]) hμ.le
      have h2 : (1 - σ) / μ ≤ 1 / μ := div_le_div_of_nonneg_right (by linarith [hσ.1]) hμ.le
      have hh : |η * σ| = σ := by
        rcases hη with rfl | rfl <;> simp [abs_of_nonneg hσ.1]
      fin_cases i <;> simp [unitPush, L]
      · exact abs_le.2 ⟨by linarith [hσ.1, hσ.2, inv_nonneg.2 hμ.le],
          by linarith [hσ.1, one_div μ]⟩
      · rw [abs_of_nonneg hσ.1]; linarith [hσ.2, inv_nonneg.2 hμ.le]
      · rw [← abs_mul, hh]; linarith [hσ.2, inv_nonneg.2 hμ.le]
      · positivity
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hκ.le]
    calc κ * ‖unitPush μ η σ‖ ≤ κ * L := mul_le_mul_of_nonneg_left h hκ.le
      _ = ρ := div_mul_cancel₀ _ hL.ne'
  let Y₁ : ℝ → ℝ → Fin 4 → ℝ := fun η σ => κ⁻¹ • Y (κ • unitPush μ η σ)
  have hcross : ∀ η σ, crossPart (Y₁ η σ) = κ⁻¹ • crossPart (Y (κ • unitPush μ η σ)) :=
    fun η σ => by ext i; fin_cases i <;> simp [Y₁, crossPart]
  have hcrossκ : ∀ η σ, crossPart (κ • unitPush μ η σ) = κ • crossPart (unitPush μ η σ) :=
    fun η σ => by ext i; fin_cases i <;> simp [crossPart]
  have hY0 : ∀ η, Y₁ η 0 = ![1, β / μ, 0, 0] := by
    intro η
    have e : κ • unitPush μ η 0 = ![κ / μ, 0, 0, 0] := by
      ext i; fin_cases i <;> simp [unitPush]; ring
    have hmem : κ / μ ∈ Icc 0 ρ := by
      refine ⟨by positivity, ?_⟩
      rw [show κ / μ = ρ * ((1 / μ) / L) by simp [κ]; ring]
      exact mul_le_of_le_one_right hρ.le (div_le_one_of_le₀ (by simp [L]) hL.le)
    simp only [Y₁, e, hYd _ hmem]
    ext i; fin_cases i <;> simp <;> field_simp
  -- the projections across the axis separate the straight pushes
  have hsep : ∀ η η' : ℝ, (η = 1 ∨ η = -1) → (η' = 1 ∨ η' = -1) → ∀ σ ∈ Icc (0 : ℝ) 1,
      ∀ σ' ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t → crossPart (Y₁ η σ) = t • crossPart (Y₁ η' σ') →
        crossPart (unitPush μ η σ) = t • crossPart (unitPush μ η' σ') := by
    intro η η' hη hη' σ hσ σ' hσ' t ht h
    rw [hcross, hcross, smul_comm t] at h
    have := crossPart_eq_of_map hc hρ hYi hYh hYe (hsize η hη σ hσ) (hsize η' hη' σ' hσ') ht
      (smul_right_injective _ (inv_ne_zero hκ.ne') h)
    rw [hcrossκ, hcrossκ, smul_comm t] at this
    exact smul_right_injective _ hκ.ne' this
  have hmodel : ∀ η : ℝ, η = 1 ∨ η = -1 → ∀ σ ∈ Icc (0 : ℝ) 1,
      Y (κ • unitPush μ η σ) ∈ lineModel → σ = 0 ∨ σ = 1 := by
    intro η hη σ hσ hmem
    have hσ' := (hYX _ (hsize η hη σ hσ)).1 hmem
    rw [mem_lineModel_iff_crossPart, hcrossκ, crossPart_unitPush] at hσ'
    have h2 := hσ'.2
    have habs : |κ * (σ * η)| = κ * σ := by
      rcases hη with rfl | rfl <;> simp [abs_of_pos hκ, abs_of_nonneg hσ.1]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, mul_one, zero_add] at h2
    rw [habs] at h2
    rcases le_total 0 (κ * ((1 - σ) / μ + σ * -(1 / 2))) with h | h
    · rw [min_eq_left h] at h2
      left
      exact (mul_eq_zero.1 (by linarith : κ * σ = 0)).resolve_left hκ.ne'
    · rw [min_eq_right h] at h2
      right
      have : κ * ((1 - σ) / μ) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hκ.ne'
      · rcases div_eq_zero_iff.1 h' with h'' | h''
        · linarith
        · exact absurd h'' hμ.ne'
  have hend : ∀ η : ℝ, η = 1 ∨ η = -1 → ∃ η' : ℝ, (η' = 1 ∨ η' = -1) ∧ ∃ m > (0 : ℝ),
      crossPart (Y₁ η 1) = m • ![-(1 / 2), η', 0] := by
    intro η hη
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hsrc : κ • unitPush μ η 1 ∈ lineModel := by
      refine mem_lineModel_of_crossPart hκ.le hη ?_
      rw [hcrossκ, crossPart_unitPush]; simp
    have hY := (hYX _ (hsize η hη 1 h1)).2 hsrc
    rcases crossPart_eq_of_mem_lineModel hY with ⟨h0, e⟩ | ⟨h2, η', hη', e⟩
    · exfalso
      have h00 : crossPart (Y₁ 1 0) = ![1, 0, 0] := by
        rw [hY0]; ext i; fin_cases i <;> simp [crossPart]
      have := hsep η 1 hη (.inl rfl) 1 h1 0 (left_mem_Icc.2 zero_le_one)
        (κ⁻¹ * Y (κ • unitPush μ η 1) 0) (mul_nonneg (inv_nonneg.2 hκ.le) h0)
        (by rw [hcross, e, smul_smul, h00])
      have h1' := congrFun this 1
      simp [crossPart_unitPush] at h1'
      rcases hη with rfl | rfl <;> norm_num at h1'
    · refine ⟨η', hη', κ⁻¹ * |Y (κ • unitPush μ η 1) 2|, by positivity, ?_⟩
      rw [hcross, e, smul_smul]
  obtain ⟨a, ha, m, hm, hma⟩ := hend 1 (.inl rfl)
  obtain ⟨b, hb, n, hn, hnb⟩ := hend (-1) (.inr rfl)
  have hab : b = -a := by
    have : a ≠ b := by
      rintro rfl
      have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
      have := hsep 1 (-1) (.inl rfl) (.inr rfl) 1 h1 1 h1 (m / n) (by positivity)
        (by rw [hma, hnb, smul_smul, div_mul_cancel₀ _ hn.ne'])
      have h1' := congrFun this 1
      simp [crossPart_unitPush] at h1'
      linarith [div_nonneg hm.le hn.le]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact absurd rfl this | norm_num
  -- the arc of the straight pushes that end on the side `η'`
  have harc : ∀ η η' : ℝ, (η = 1 ∨ η = -1) → (η' = 1 ∨ η' = -1) → (∃ m > (0 : ℝ),
      crossPart (Y₁ η 1) = m • ![-(1 / 2), η', 0]) →
      IsSideArc (fun σ => ![Y₁ η σ 0, η' * Y₁ η σ 2, Y₁ η σ 3]) ∧
      ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∃ v : Fin 3 → ℝ,
        ∀ σ ∈ Icc 0 δ, ![Y₁ η σ 0, η' * Y₁ η σ 2, Y₁ η σ 3] = ![1, 0, 0] + σ • v := by
    intro η η' hη hη' he
    have hη2 : η' * η' = 1 := by rcases hη' with rfl | rfl <;> norm_num
    let ω : ℝ → Fin 3 → ℝ := fun σ => ![Y₁ η σ 0, η' * Y₁ η σ 2, Y₁ η σ 3]
    have hback : ∀ σ, crossPart (Y₁ η σ) = ![ω σ 0, η' * ω σ 1, ω σ 2] := fun σ => by
      ext i; fin_cases i <;> simp [crossPart, ω, ← mul_assoc, hη2]
    have hω0 : ω 0 = ![1, 0, 0] := by
      ext i; fin_cases i <;> simp [ω, hY0]
    have hden : ∀ σ ∈ Icc (0 : ℝ) 1, 0 < stereoDen (ω σ) := by
      intro σ hσ
      by_contra hle
      have hcases : ω σ 0 = ω σ 1 / 2 ∧ ω σ 2 = 0 ∧ ω σ 1 ≤ 0 := by
        refine ⟨?_, ?_, ?_⟩ <;> by_contra h
        exacts [hle (stereoDen_pos (.inl h)), hle (stereoDen_pos (.inr (.inl h))),
          hle (stereoDen_pos (.inr (.inr (not_le.1 h))))]
      obtain ⟨h0, h2, h1⟩ := hcases
      have hmem : Y (κ • unitPush μ η σ) ∈ lineModel := by
        refine mem_lineModel_of_crossPart (m := κ * -ω σ 1) (by nlinarith) (η := -η')
          (by rcases hη' with rfl | rfl <;> simp) ?_
        have := hback σ
        rw [hcross] at this
        rw [← smul_inv_smul₀ hκ.ne' (crossPart (Y (κ • unitPush μ η σ))), this]
        ext i; fin_cases i <;> simp [h0, h2] <;> ring
      rcases hmodel η hη σ hσ hmem with rfl | rfl
      · simp [hω0] at h0
      · obtain ⟨m, hm, e⟩ := he
        have e1 : ω 1 1 = m := by
          show η' * Y₁ η 1 2 = m
          have := congrFun e 1
          simp [crossPart] at this
          rw [this, mul_comm m, ← mul_assoc, hη2, one_mul]
        linarith [e1 ▸ h1]
    have hωc : ContinuousOn ω (Icc 0 1) := by
      have hu : Continuous fun σ => κ • unitPush μ η σ := by
        refine Continuous.const_smul (continuous_pi fun i => ?_) κ
        fin_cases i <;> simp [unitPush] <;> fun_prop
      have hY₁ : ∀ i, ContinuousOn (fun σ => Y₁ η σ i) (Icc 0 1) := fun i =>
        (continuous_apply i).comp_continuousOn
          ((hYc.comp hu.continuousOn (hsize η hη)).const_smul κ⁻¹)
      exact continuousOn_pi.2 fun i => by
        fin_cases i
        exacts [hY₁ 0, continuousOn_const.mul (hY₁ 2), hY₁ 3]
    refine ⟨⟨hωc, hω0, ?_, hden, fun σ hσ σ' hσ' h => ?_⟩, ?_⟩
    · obtain ⟨m, hm, e⟩ := he
      refine ⟨m, hm, ?_⟩
      have e0 := congrFun e 0
      have e1 := congrFun e 1
      have e2 := congrFun e 2
      simp [crossPart] at e0 e1 e2
      ext i; fin_cases i <;> simp [e0, e1, e2]
      rw [mul_comm m, ← mul_assoc, hη2, one_mul]
    · have hs := eq_smul_of_stereo_eq (hden σ hσ) (hden σ' hσ') h
      set r := stereoDen (ω σ) / stereoDen (ω σ') with hr
      have hsep' := hsep η η hη hη σ hσ σ' hσ' r (div_nonneg (hden σ hσ).le (hden σ' hσ').le)
        (by rw [hback, hback, hs]; ext i; fin_cases i <;> simp; ring)
      have h0 := congrFun hsep' 0
      have h1 := congrFun hsep' 1
      simp [crossPart_unitPush] at h0 h1
      have hσeq : σ = r * σ' := by
        rcases hη with rfl | rfl <;> linarith
      have h3 : (1 - σ) / μ = r * ((1 - σ') / μ) := by rw [hσeq] at h0 ⊢; linarith
      have h4 : 1 - σ = r * (1 - σ') := by
        field_simp at h3
        linarith
      have hr1 : r = 1 := by linarith
      rw [hσeq, hr1, one_mul]
    · obtain ⟨δ, hδ, u, hu⟩ := hYs (κ • unitPush μ η 0)
        (κ • (unitPush μ η 1 - unitPush μ η 0)) fun k hk => by
          have : κ • unitPush μ η 0 + k • κ • (unitPush μ η 1 - unitPush μ η 0) =
              κ • unitPush μ η k := by
            ext i; fin_cases i <;> simp [unitPush] <;> ring
          rw [this]; exact hsize η hη k hk
      refine ⟨δ, hδ.1, hδ.2, ![κ⁻¹ * u 0, η' * (κ⁻¹ * u 2), κ⁻¹ * u 3], fun σ hσ => ?_⟩
      have hσe : κ • unitPush μ η σ =
          κ • unitPush μ η 0 + σ • κ • (unitPush μ η 1 - unitPush μ η 0) := by
        ext i; fin_cases i <;> simp [unitPush] <;> ring
      have hlin : Y₁ η σ = Y₁ η 0 + σ • κ⁻¹ • u := by
        show κ⁻¹ • Y (κ • unitPush μ η σ) = _
        rw [hσe, hu σ hσ, smul_add, smul_comm σ]
      rw [hlin, hY0]
      ext i; fin_cases i <;> simp; ring
  have hcc : ∀ η : ℝ, η = 1 ∨ η = -1 →
      ContinuousOn (fun σ => Y₁ η σ 1 - β * (1 - σ) / μ) (Icc 0 1) ∧
        Y₁ η 0 1 - β * (1 - 0) / μ = 0 := by
    intro η hη
    have hu : Continuous fun σ => κ • unitPush μ η σ := by
      refine Continuous.const_smul (continuous_pi fun i => ?_) κ
      fin_cases i <;> simp [unitPush] <;> fun_prop
    exact ⟨((continuous_apply 1).comp_continuousOn
      ((hYc.comp hu.continuousOn (hsize η hη)).const_smul κ⁻¹)).sub (by fun_prop),
      by simp [hY0]⟩
  refine ⟨κ / (μ + 1), by positivity, ?_⟩
  have hmain : ∀ η η' : ℝ, (η = 1 ∨ η = -1) → η' * η' = 1 → ∀ r s t : ℝ, 0 ≤ r → 0 ≤ s →
      r + s ≤ κ / (μ + 1) →
      (t - β * r) • ![0, 1, 0, 0] + Y ![r - s / 2, -(s / 2), η * s, 0] =
        ![1, 1, η', 1] * arcPush (fun p => Y₁ η p.2 1 - β * (1 - p.2) / μ)
          (fun p => ![Y₁ η p.2 0, η' * Y₁ η p.2 2, Y₁ η p.2 3]) ![μ * r, t, 0, 0] s := by
    intro η η' hη hη' r s t hr hs hrs
    rw [le_div_iff₀ (by linarith)] at hrs
    set S := μ * r + s with hS
    have hSκ : S ≤ κ := by nlinarith
    have hS0 : 0 ≤ S := by positivity
    obtain ⟨σ, hσ, hσr, hσs⟩ : ∃ σ, σ = s / S ∧ S * ((1 - σ) / μ) = r ∧ S * σ = s := by
      rcases hS0.eq_or_lt with h | h
      · have hr0 : r = 0 := by nlinarith
        have hs0 : s = 0 := by nlinarith
        exact ⟨_, rfl, by simp [← h, hr0], by simp [← h, hs0]⟩
      · refine ⟨_, rfl, ?_, mul_div_cancel₀ _ h.ne'⟩
        field_simp
        rw [hS]; ring
    have hσI : σ ∈ Icc (0 : ℝ) 1 := hσ ▸ arcParam_mem (mul_nonneg hμ.le hr) hs
    have hpoint : ![r - s / 2, -(s / 2), η * s, 0] = (S / κ) • κ • unitPush μ η σ := by
      rw [smul_smul, div_mul_cancel₀ _ hκ.ne']
      ext i; fin_cases i <;> simp [unitPush] <;> rw [← hσs]
      · linear_combination -hσr
      · ring
      · ring
    have hY : Y ![r - s / 2, -(s / 2), η * s, 0] = S • Y₁ η σ := by
      rw [hpoint, hYh _ (hsize η hη σ hσI) _ ⟨by positivity, (div_le_one hκ).2 hSκ⟩, smul_smul,
        div_eq_mul_inv]
    have hq : (![μ * r, t, 0, 0] : Fin 4 → ℝ) 0 + s = S := rfl
    have hval : arcPush (fun p => Y₁ η p.2 1 - β * (1 - p.2) / μ)
        (fun p => ![Y₁ η p.2 0, η' * Y₁ η p.2 2, Y₁ η p.2 3]) ![μ * r, t, 0, 0] s =
          ![S * Y₁ η σ 0, t + S * (Y₁ η σ 1 - β * (1 - σ) / μ),
            S * (η' * Y₁ η σ 2), S * Y₁ η σ 3] := by
      simp only [arcPush, hq, ← hσ]
      ext i; fin_cases i <;> simp
    rw [hY, hval]
    ext i; fin_cases i <;> simp
    · linear_combination β * hσr
    · linear_combination -(S * Y₁ η σ 2) * hη'
  have hflip : ∀ q : Fin 4 → ℝ, sideFlip q = ![1, 1, -1, 1] * q := fun q => by
    ext i; fin_cases i <;> simp [sideFlip]
  have hid : ∀ q : Fin 4 → ℝ, ![1, 1, 1, 1] * q = q := fun q => by
    ext i; fin_cases i <;> simp
  -- the two straight pushes stay apart
  have hdist : ∀ σ ∈ Ioc (0 : ℝ) 1, crossPart (Y₁ 1 σ) ≠ crossPart (Y₁ (-1) σ) := fun σ hσ e => by
    have := congrFun (hsep 1 (-1) (.inl rfl) (.inr rfl) σ (Ioc_subset_Icc_self hσ) σ
      (Ioc_subset_Icc_self hσ) 1 zero_le_one (by rw [e, one_smul])) 1
    simp [crossPart_unitPush] at this
    linarith [hσ.1]
  rcases ha with rfl | rfl
  · subst hab
    obtain ⟨h1, s1⟩ := harc 1 1 (.inl rfl) (.inl rfl) ⟨m, hm, hma⟩
    obtain ⟨h2, s2⟩ := harc (-1) (-1) (.inr rfl) (.inr rfl) ⟨n, hn, hnb⟩
    refine ⟨_, _, _, _, (hcc 1 (.inl rfl)).1, (hcc (-1) (.inr rfl)).1, (hcc 1 (.inl rfl)).2,
      (hcc (-1) (.inr rfl)).2, h1, h2, s1, s2, fun σ hσ e => hdist σ hσ ?_,
      fun r s t hr hs hrs => ?_⟩
    · ext i
      fin_cases i
      · simpa [crossPart] using congrFun e 0
      · simpa [crossPart] using congrFun e 1
      · simpa [crossPart] using congrFun e 2
    have e1 := hmain 1 1 (.inl rfl) (by norm_num) r s t hr hs hrs
    have e2 := hmain (-1) (-1) (.inr rfl) (by norm_num) r s t hr hs hrs
    rw [one_mul, hid] at e1
    rw [neg_one_mul, ← hflip] at e2
    rw [e1, e2]
  · obtain rfl : b = 1 := by rw [hab, neg_neg]
    obtain ⟨h2, s2⟩ := harc 1 (-1) (.inl rfl) (.inr rfl) ⟨m, hm, hma⟩
    obtain ⟨h1, s1⟩ := harc (-1) 1 (.inr rfl) (.inl rfl) ⟨n, hn, hnb⟩
    refine ⟨_, _, _, _, (hcc (-1) (.inr rfl)).1, (hcc 1 (.inl rfl)).1, (hcc (-1) (.inr rfl)).2,
      (hcc 1 (.inl rfl)).2, h1, h2, s1, s2, fun σ hσ e => hdist σ hσ ?_,
      fun r s t hr hs hrs => ?_⟩
    · ext i
      fin_cases i
      · simpa [crossPart] using (congrFun e 0).symm
      · simpa [crossPart] using (congrFun e 1).symm
      · simpa [crossPart] using (congrFun e 2).symm
    have e2 := hmain 1 (-1) (.inl rfl) (by norm_num) r s t hr hs hrs
    have e1 := hmain (-1) 1 (.inr rfl) (by norm_num) r s t hr hs hrs
    rw [one_mul, ← hflip] at e2
    rw [neg_one_mul, hid] at e1
    rw [e1, e2]
    exact Sym2.eq_swap

end HandleCalculus.LineField

end
