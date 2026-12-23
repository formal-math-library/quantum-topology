/-
The orbit into the saddle of the plane model separates the others.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Space

/-!
# The threshold radius

Among the orbits of the plane model that start below, exactly one tends to the saddle.  Those
nearer to the axis tend to the sink, the others pass and leave at the radius at which they came.

## Main results

* `RimField.symmetric`: an orbit that crosses the height zero is symmetric;
* `RimField.exists_threshold`: the radius that separates the orbits from below.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace FurtherProofs.TautFoliation.RimField

variable {ε M : ℝ} {γ : ℝ → ℝ × ℝ} (hγ : ∀ τ, HasDerivAt γ (planeField ε M (γ τ)) τ)
include hγ

/-- Time shifts of orbits are orbits. -/
theorem hasDerivAt_shift (b τ : ℝ) :
    HasDerivAt (fun σ => γ (σ + b)) (planeField ε M (γ (τ + b))) τ :=
  (hγ (τ + b)).comp_add_const τ b

/-- In the lower half an orbit inside the unit cylinder tends to the sink. -/
theorem tendsto_sink_of_lt (hε : 0 < ε) (hM : 0 < M) (h0 : ∀ τ, 0 ≤ (γ τ).1) {a : ℝ}
    (ha : (γ a).2 ≤ 0) (hs : (γ a).1 < 1) : Tendsto γ atTop (𝓝 (0, -1)) := by
  by_cases h : ∃ σ, a ≤ σ ∧ (γ σ).2 ≤ 0 ∧ level (γ σ) < 1
  · obtain ⟨σ, -, hσ, hu⟩ := h
    exact tendsto_sink hγ hε hM h0 hσ hu
  push Not at h
  have hc := continuous_orbit hγ
  have hS : ∀ τ, a ≤ τ → τ ∈ {τ | (γ τ).1 ≤ (γ a).1 ∧ (γ τ).2 ≤ 0} := fun τ hτ => by
    refine forall_ge_of_closed ((isClosed_le (continuous_fst.comp hc) continuous_const).inter
      (isClosed_le (continuous_snd.comp hc) continuous_const)) ⟨le_refl (γ a).1, ha⟩
      (fun x hx hax => ?_) hτ
    have hx2 : (γ x).2 < 0 := by
      refine lt_of_le_of_ne hx.2 fun h2 => ?_
      have h3 : 1 ≤ (γ x).1 + (γ x).2 ^ 2 := h x hax hx.2
      rw [h2] at h3
      have h4 : (γ x).1 ≤ (γ a).1 := hx.1
      linarith
    obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := x)).1 <| nhdsWithin_le_nhds <|
      (continuous_snd.comp hc).continuousAt.eventually (gt_mem_nhds hx2)
    refine ⟨δ, hδ, fun y hy => ⟨?_, show (γ y).2 ≤ 0 from (hsub hy : (γ y).2 < 0).le⟩⟩
    refine le_trans (neg_le_neg_iff.1 ?_) (show (γ x).1 ≤ (γ a).1 from hx.1)
    exact le_of_hasDerivAt_nonneg (f := fun σ => -(γ σ).1) hy.1.le
      (fun σ => (hasDerivAt_fst hγ σ).neg) fun σ hσ => neg_nonneg.2 <|
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg two_pos.le (cut_nonneg _ _))
          (hsub ⟨hσ.1, hσ.2.trans hy.2⟩ : (γ σ).2 < 0).le) (h0 σ)
  rcases fate hγ hε hM h0 a with ⟨σ, hσ, h1, h2⟩ | ⟨p, hp, hlim⟩
  · have h3 : (γ σ).1 ≤ (γ a).1 := (hS σ hσ).1
    have h4 : (γ σ).2 = 0 := le_antisymm (hS σ hσ).2 h1
    have h5 : 1 < (γ σ).1 + (γ σ).2 ^ 2 := h2
    rw [h4] at h5
    linarith
  · have h1 : p.1 ≤ (γ a).1 := le_of_tendsto ((continuous_fst.tendsto p).comp hlim) <|
      (eventually_ge_atTop a).mono fun τ hτ => (hS τ hτ).1
    have h2 : p.2 ≤ 0 := le_of_tendsto ((continuous_snd.tendsto p).comp hlim) <|
      (eventually_ge_atTop a).mono fun τ hτ => (hS τ hτ).2
    rcases hp with rfl | rfl | rfl
    · exact absurd h2 (by norm_num)
    · exact hlim
    · exact absurd hs (not_lt.2 h1)

/-- An orbit which crosses the height zero is symmetric about it. -/
theorem symmetric {a : ℝ} (ha : (γ a).2 = 0) (τ : ℝ) :
    γ (a + τ) = ((γ (a - τ)).1, -(γ (a - τ)).2) := by
  have h := FlowOrbit.eq_of_hasDerivAt ((contDiff_planeField ε M).of_le (by simp))
    (hasDerivAt_shift hγ a) (hasDerivAt_reverse (hasDerivAt_shift hγ a)) (c := 0)
    (by simp [Prod.ext_iff, ha])
  have h' := congrFun h τ
  rw [show -τ + a = a - τ by ring] at h'
  rw [add_comm a τ, h']

/-- An orbit that comes from the lower to the upper half crosses the height zero outside the unit
circle. -/
theorem exists_crossing (hε : 0 < ε) (h0 : ∀ τ, 0 ≤ (γ τ).1) {a b : ℝ} (hab : a ≤ b)
    (ha : (γ a).2 < 0) (hb : 0 < (γ b).2) : ∃ σ ∈ Ioo a b, (γ σ).2 = 0 ∧ 1 < (γ σ).1 := by
  obtain ⟨σ, hσ, h⟩ := intermediate_value_Ioo hab
    (continuous_snd.comp (continuous_orbit hγ)).continuousOn ⟨ha, hb⟩
  have h' : (γ σ).2 = 0 := h
  refine ⟨σ, hσ, h', ?_⟩
  by_contra! h1
  rcases h1.lt_or_eq with h1 | h1
  · exact hb.not_ge (stay hγ hε h0 h'.le (by simpa [level, h'] using h1) hσ.2.le).1
  · have h2 := eq_of_field_eq_zero hγ (a := σ)
      (by simp [planeField, level, h', h1, lift_eq hε (show (1 : ℝ) ≤ 1 + ε by linarith)]) a
    rw [h2, h'] at ha
    exact lt_irrefl _ ha

/-- An orbit that tends to the saddle does so along a line. -/
theorem eventually_sqrt_add_eq_one (hε : 0 < ε) (h : Tendsto γ atTop (𝓝 (1, 0))) :
    ∀ᶠ τ in atTop, 0 < (γ τ).1 ∧ √(γ τ).1 + (γ τ).2 = 1 := by
  have hs := (continuous_fst.tendsto ((1 : ℝ), (0 : ℝ))).comp h
  have hl := (contDiff_level.continuous.tendsto ((1 : ℝ), (0 : ℝ))).comp h
  have hx : Tendsto (fun τ => √(γ τ).1 + (γ τ).2) atTop (𝓝 1) := by
    simpa using ((Real.continuous_sqrt.tendsto _).comp hs).add
      ((continuous_snd.tendsto ((1 : ℝ), (0 : ℝ))).comp h)
  obtain ⟨a, ha⟩ := ((hs.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).and
    ((hl.eventually (gt_mem_nhds (show level (1, 0) < 1 + ε by simp [level, hε]))).and
      (hx.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))))).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop a] with b hb
  refine ⟨(ha b hb).1, ?_⟩
  -- the distance of `√s + t` from one does not decrease
  have hd : ∀ τ, a ≤ τ → HasDerivAt (fun σ => (√(γ σ).1 + (γ σ).2 - 1) ^ 2)
      ((√(γ τ).1 + (γ τ).2 - 1) ^ 2 * (√(γ τ).1 + (γ τ).2 + 1)) τ := fun τ hτ => by
    have h1 : 0 < (γ τ).1 := (ha τ hτ).1
    have h3 : √(γ τ).1 ^ 2 = (γ τ).1 := Real.sq_sqrt h1.le
    refine (((((hasDerivAt_fst hγ τ).sqrt h1.ne').add (hasDerivAt_snd hγ τ)).sub_const 1).pow
      2).congr_deriv ?_
    have h2 : level (γ τ) ≤ 1 + ε := (ha τ hτ).2.1.le
    have h4 : 2 * cut ε (level (γ τ)) * (γ τ).2 * (γ τ).1 / (2 * √(γ τ).1) =
        (γ τ).2 * √(γ τ).1 := by
      rw [cut_eq_one hε h2, div_eq_iff (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 h1).ne')]
      linear_combination (-(2 * (γ τ).2)) * h3
    rw [h4, lift_eq hε h2]
    have h5 : level (γ τ) = √(γ τ).1 ^ 2 + (γ τ).2 ^ 2 := by rw [h3]; rfl
    rw [h5]
    simp only [Pi.add_apply]
    push_cast
    ring
  have hm : ∀ τ, b ≤ τ → (√(γ b).1 + (γ b).2 - 1) ^ 2 ≤ (√(γ τ).1 + (γ τ).2 - 1) ^ 2 :=
    fun τ hτ => by
      refine monotoneOn_of_deriv_nonneg (convex_Icc b τ)
        (f := fun σ => (√(γ σ).1 + (γ σ).2 - 1) ^ 2)
        (fun σ hσ => (hd σ (hb.trans hσ.1)).continuousAt.continuousWithinAt)
        (fun σ hσ => (hd σ ?_).differentiableAt.differentiableWithinAt) (fun σ hσ => ?_)
        ⟨le_rfl, hτ⟩ ⟨hτ, le_rfl⟩ hτ
      · exact hb.trans (interior_subset hσ).1
      · have hσ' := hb.trans (interior_subset hσ).1
        rw [(hd σ hσ').deriv]
        exact mul_nonneg (sq_nonneg _) (by linarith [(ha σ hσ').2.2])
  have h0 : (√(γ b).1 + (γ b).2 - 1) ^ 2 ≤ 0 := by
    refine ge_of_tendsto (b := (√(γ b).1 + (γ b).2 - 1) ^ 2) (f := fun τ => _)
      (show Tendsto (fun τ => (√(γ τ).1 + (γ τ).2 - 1) ^ 2) atTop (𝓝 0) by
        simpa using (hx.sub_const 1).pow 2) ((eventually_ge_atTop b).mono hm)
  have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h0 (sq_nonneg _))
  linarith

/-- Below the height `-2` the orbits are vertical. -/
theorem eq_of_le (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 < M) (h0 : ∀ τ, 0 ≤ (γ τ).1) {a : ℝ}
    (ha : (γ a).2 = -2) {τ : ℝ} (hτ : τ ≤ a) : γ τ = ((γ a).1, -2 + M * (τ - a)) := by
  refine FlowOrbit.eqOn_of_hasDerivWithinAt ((contDiff_planeField ε M).of_le (by simp)) (a := τ)
    (b := a) (c := a) ⟨hτ, le_rfl⟩ (fun s _ => (hγ s).hasDerivWithinAt)
    (g := fun σ => ((γ a).1, -2 + M * (σ - a))) (fun s hs => ?_) (Prod.ext rfl (by simp [ha]))
    ⟨le_rfl, hτ⟩
  have h : 1 + 2 * ε ≤ level ((γ a).1, -2 + M * (s - a)) := by
    have h1 : M * (s - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM.le (by linarith [hs.2])
    simp only [level]
    nlinarith [h0 a]
  have h2 : planeField ε M ((γ a).1, -2 + M * (s - a)) = (0, M) := by
    simp [planeField, cut_eq_zero hε h, lift_eq_of_le hε h]
  rw [h2]
  exact ((hasDerivAt_const s (γ a).1).prodMk
    ((((hasDerivAt_id s).sub_const a).const_mul M).const_add (-2))).hasDerivWithinAt.congr_deriv
      (by simp)

/-- An orbit has the height `-2` once. -/
theorem eq_of_height (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 < M) (h0 : ∀ τ, 0 ≤ (γ τ).1) {a b : ℝ}
    (ha : (γ a).2 = -2) (hb : (γ b).2 = -2) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha (le_of_not_ge hab)).symm
  have h := eq_of_le hγ hε hε1 hM h0 hb hab
  rw [h] at ha
  have h1 : M * (a - b) = 0 := by linarith [show -2 + M * (a - b) = -2 from ha]
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd h2 hM.ne'
  · linarith

/-- An orbit above level one in the upper half leaves upwards. -/
theorem tendsto_height (hM : 0 < M) (h0 : ∀ τ, 0 ≤ (γ τ).1) {a : ℝ} (ha : 0 ≤ (γ a).2)
    (hu : 1 < level (γ a)) : Tendsto (fun τ => (γ τ).2) atTop atTop := by
  refine tendsto_atTop_mono' _ ((eventually_ge_atTop a).mono fun τ hτ =>
    (escape hγ hM h0 ha hu hτ).2) ?_
  exact tendsto_atTop_add_const_left _ _ ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop
    (lt_min hM (by linarith)))

/-- An orbit from below which tends to the saddle stays in the lower half. -/
theorem neg_of_tendsto_saddle (hε : 0 < ε) (hM : 0 < M) (h0 : ∀ τ, 0 ≤ (γ τ).1)
    (h : Tendsto γ atTop (𝓝 (1, 0))) {a : ℝ} (ha : (γ a).2 < 0) {τ : ℝ} (hτ : a ≤ τ) :
    (γ τ).2 < 0 := by
  by_contra! h1
  obtain ⟨σ, hσ, h2⟩ := intermediate_value_Icc hτ
    (continuous_snd.comp (continuous_orbit hγ)).continuousOn ⟨ha.le, h1⟩
  have h2' : (γ σ).2 = 0 := h2
  rcases lt_trichotomy (γ σ).1 1 with h3 | h3 | h3
  · have h4 := tendsto_nhds_unique h
      (tendsto_sink hγ hε hM h0 h2'.le (by simpa [level, h2'] using h3))
    simp at h4
  · have h4 := eq_of_field_eq_zero hγ (a := σ)
      (by simp [planeField, level, h2', h3, lift_eq hε (show (1 : ℝ) ≤ 1 + ε by linarith)]) a
    rw [h4, h2'] at ha
    exact lt_irrefl _ ha
  · have h4 : 1 < level (γ σ) := by simpa [level, h2'] using h3
    exact not_tendsto_nhds_of_tendsto_atTop (tendsto_height hγ hM h0 h2'.ge h4) 0
      ((continuous_snd.tendsto ((1 : ℝ), (0 : ℝ))).comp h)

/-- An orbit which crosses the height zero outside the unit circle stays out of the unit
cylinder. -/
theorem one_lt_fst (hM : 0 < M) (h0 : ∀ τ, 0 ≤ (γ τ).1) {a : ℝ} (ha : (γ a).2 = 0)
    (h1 : 1 < (γ a).1) (τ : ℝ) : 1 < (γ τ).1 := by
  have h : ∀ τ, a ≤ τ → 1 < (γ τ).1 := fun τ hτ => h1.trans_le <|
    le_of_hasDerivAt_nonneg hτ (hasDerivAt_fst hγ) fun σ hσ => by
      have h2 := (escape hγ hM h0 ha.ge (by simpa [level, ha] using h1) hσ.1.le).2
      have h3 : 0 ≤ min M ((level (γ a) - 1) / 2) * (σ - a) :=
        mul_nonneg (le_min hM.le (by simp only [level, ha]; linarith)) (by linarith [hσ.1])
      exact mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (cut_nonneg _ _)) (by linarith)) (h0 σ)
  rcases le_total a τ with hτ | hτ
  · exact h τ hτ
  · have h2 := symmetric hγ ha (τ - a)
    rw [show a + (τ - a) = τ by ring, show a - (τ - a) = 2 * a - τ by ring] at h2
    rw [h2]
    exact h _ (by linarith)

/-- At most one orbit from below tends to the saddle. -/
theorem fst_eq_of_tendsto_saddle (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 < M)
    (h0 : ∀ τ, 0 ≤ (γ τ).1) {δ : ℝ → ℝ × ℝ} (hδ : ∀ τ, HasDerivAt δ (planeField ε M (δ τ)) τ)
    (hδ0 : ∀ τ, 0 ≤ (δ τ).1) (h : Tendsto γ atTop (𝓝 (1, 0))) (h' : Tendsto δ atTop (𝓝 (1, 0)))
    {a : ℝ} (ha : (γ a).2 = -2) (ha' : (δ a).2 = -2) : (γ a).1 = (δ a).1 := by
  obtain ⟨b, hb⟩ := ((eventually_sqrt_add_eq_one hγ hε h).and
    ((eventually_sqrt_add_eq_one hδ hε h').and (eventually_ge_atTop a))).exists_forall_of_atTop
  have hneg : ∀ τ, b ≤ τ → (γ τ).2 < 0 ∧ (δ τ).2 < 0 := fun τ hτ =>
    ⟨neg_of_tendsto_saddle hγ hε hM h0 h (by linarith) (hb τ hτ).2.2,
      neg_of_tendsto_saddle hδ hε hM hδ0 h' (by linarith) (hb τ hτ).2.2⟩
  -- both orbits pass the height of the higher of their points at time `b`
  have hcross : ∀ {η : ℝ → ℝ × ℝ}, Continuous η → Tendsto η atTop (𝓝 (1, 0)) → ∀ {y : ℝ},
      (η b).2 ≤ y → y < 0 → ∃ σ, b ≤ σ ∧ (η σ).2 = y := fun {η} hc hη y hy hy0 => by
    obtain ⟨d, hd⟩ := (((continuous_snd.tendsto ((1 : ℝ), (0 : ℝ))).comp hη).eventually
      (lt_mem_nhds hy0)).exists_forall_of_atTop
    obtain ⟨σ, hσ, h1⟩ := intermediate_value_Icc (le_max_left b d)
      (continuous_snd.comp hc).continuousOn ⟨hy, (hd _ (le_max_right b d)).le⟩
    exact ⟨σ, hσ.1, h1⟩
  obtain ⟨σ, hσ, h1⟩ := hcross (continuous_orbit hγ) h (le_max_left _ (δ b).2)
    (max_lt (hneg b le_rfl).1 (hneg b le_rfl).2)
  obtain ⟨σ', hσ', h1'⟩ := hcross (continuous_orbit hδ) h' (le_max_right (γ b).2 _)
    (max_lt (hneg b le_rfl).1 (hneg b le_rfl).2)
  have heq : γ σ = δ σ' := by
    have h2 := (hb σ hσ).1
    have h3 := (hb σ' hσ').2.1
    refine Prod.ext ?_ (h1.trans h1'.symm)
    rw [← Real.sq_sqrt h2.1.le, ← Real.sq_sqrt h3.1.le, show √(γ σ).1 = √(δ σ').1 by linarith]
  have hshift := FlowOrbit.eq_of_hasDerivAt ((contDiff_planeField ε M).of_le (by simp))
    (hasDerivAt_shift hγ (σ - σ')) hδ (c := σ') (by simpa using heq)
  have h4 := congrFun hshift a
  have h5 := eq_of_height hγ hε hε1 hM h0 ha (b := a + (σ - σ')) (by rw [h4, ha'])
  rw [← h4, ← h5]

omit hγ

/-- **The threshold.**  There is a radius `r` greater than one such that the orbits that start at
the height `-2` nearer to the axis tend to the sink, those at this distance tend to the saddle,
and those further out come to the height `2` at the radius at which they started, and cross the
height zero outside the unit circle. -/
theorem exists_threshold (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 < M) :
    ∃ r, 1 < r ∧ r ^ 2 < 1 + 2 * ε ∧ ∀ γ : ℝ → ℝ × ℝ,
      (∀ τ, HasDerivAt γ (planeField ε M (γ τ)) τ) → (∀ τ, 0 ≤ (γ τ).1) → (γ 0).2 = -2 →
      ((γ 0).1 < r ^ 2 → Tendsto γ atTop (𝓝 (0, -1))) ∧
      ((γ 0).1 = r ^ 2 → Tendsto γ atTop (𝓝 (1, 0))) ∧
      (r ^ 2 < (γ 0).1 → ∃ σ, 0 < σ ∧ (γ σ).2 = 0 ∧ 1 < (γ σ).1 ∧ γ (2 * σ) = ((γ 0).1, 2)) := by
  obtain ⟨Θ, hΘ, hΘ0, hΘd, -⟩ := exists_flow (c := 0) hε M contDiff_const
  set g : ℝ → ℝ → ℝ × ℝ := fun r τ => toPlane (Θ τ (r, -2))
  have hg : ∀ r τ, HasDerivAt (g r) (planeField ε M (g r τ)) τ := fun r τ =>
    hasDerivAt_plane (hΘd τ _)
  have hg0 : ∀ r τ, 0 ≤ (g r τ).1 := fun r τ => Complex.normSq_nonneg _
  have hgi : ∀ r, g r 0 = (r ^ 2, -2) := fun r => by
    simp only [g, hΘ0, toPlane, Complex.normSq_ofReal, sq]
  have hgc : ∀ τ, Continuous fun r => g r τ := fun τ =>
    contDiff_toPlane.continuous.comp (hΘ.continuous.comp (continuous_const.prodMk
      (Complex.continuous_ofReal.prodMk continuous_const)))
  set A : Set ℝ := ⋃ τ, {r | (g r τ).2 < 0 ∧ (g r τ).1 < 1}
  set B : Set ℝ := ⋃ τ, {r | 0 < (g r τ).2}
  have hA : IsOpen A := isOpen_iUnion fun τ =>
    (isOpen_lt (continuous_snd.comp (hgc τ)) continuous_const).inter
      (isOpen_lt (continuous_fst.comp (hgc τ)) continuous_const)
  have hB : IsOpen B := isOpen_iUnion fun τ =>
    isOpen_lt continuous_const (continuous_snd.comp (hgc τ))
  have hAs : ∀ r ∈ A, Tendsto (g r) atTop (𝓝 (0, -1)) := fun r hr => by
    obtain ⟨τ, h1, h2⟩ := mem_iUnion.1 hr
    exact tendsto_sink_of_lt (hg r) hε hM (hg0 r) h1.le h2
  have hBp : ∀ r ∈ B, ∃ σ, 0 < σ ∧ (g r σ).2 = 0 ∧ 1 < (g r σ).1 := fun r hr => by
    obtain ⟨τ, h1 : 0 < (g r τ).2⟩ := mem_iUnion.1 hr
    have hτ : 0 ≤ τ := by
      by_contra! hτ
      rw [eq_of_le (hg r) hε hε1 hM (hg0 r) (a := 0) (by rw [hgi]) hτ.le] at h1
      have h2 : 0 < -2 + M * (τ - 0) := h1
      nlinarith
    obtain ⟨σ, hσ, h2, h3⟩ := exists_crossing (hg r) hε (hg0 r) hτ (by rw [hgi]; norm_num) h1
    exact ⟨σ, hσ.1, h2, h3⟩
  have hAB : Disjoint A B := disjoint_left.2 fun r hrA hrB => by
    obtain ⟨σ, -, h2, h3⟩ := hBp r hrB
    exact not_tendsto_nhds_of_tendsto_atTop
      (tendsto_height (hg r) hM (hg0 r) h2.ge (by simpa [level, h2] using h3)) _
      ((continuous_snd.tendsto _).comp (hAs r hrA))
  have hC : ∀ r, r ∉ A → r ∉ B → Tendsto (g r) atTop (𝓝 (1, 0)) := fun r hrA hrB => by
    rcases fate (hg r) hε hM (hg0 r) 0 with ⟨σ, -, h1, h2⟩ | ⟨p, hp, hlim⟩
    · obtain ⟨τ, hτ⟩ := ((tendsto_height (hg r) hM (hg0 r) h1 h2).eventually_gt_atTop 0).exists
      exact absurd (mem_iUnion.2 ⟨τ, hτ⟩) hrB
    · have h1 := (continuous_fst.tendsto p).comp hlim
      have h2 := (continuous_snd.tendsto p).comp hlim
      rcases hp with rfl | rfl | rfl
      · obtain ⟨τ, hτ⟩ := (h2.eventually (lt_mem_nhds one_pos)).exists
        exact absurd (mem_iUnion.2 ⟨τ, hτ⟩) hrB
      · obtain ⟨τ, hτ⟩ := ((h2.eventually (gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))).and
          (h1.eventually (gt_mem_nhds one_pos))).exists
        exact absurd (mem_iUnion.2 ⟨τ, hτ⟩) hrA
      · exact hlim
  have h0A : (0 : ℝ) ∈ A := mem_iUnion.2 ⟨0, by simp [hgi]⟩
  have hbig : ∀ r, 1 + 2 * ε ≤ r ^ 2 → r ∈ B := fun r hr => by
    have h1 : ∀ τ, planeField ε M (r ^ 2, -2 + M * τ) = (0, M) := fun τ => by
      have h2 : 1 + 2 * ε ≤ level (r ^ 2, -2 + M * τ) := by
        simp only [level]
        nlinarith [sq_nonneg (-2 + M * τ)]
      simp [planeField, cut_eq_zero hε h2, lift_eq_of_le hε h2]
    have h3 := FlowOrbit.eq_of_hasDerivAt ((contDiff_planeField ε M).of_le (by simp)) (hg r)
      (g := fun τ => (r ^ 2, -2 + M * τ)) (fun τ => by
        rw [h1]
        exact ((hasDerivAt_const τ (r ^ 2)).prodMk
          (((hasDerivAt_id τ).const_mul M).const_add (-2))).congr_deriv (by simp))
      (c := 0) (by simp [hgi])
    refine mem_iUnion.2 ⟨3 / M, ?_⟩
    have h4 := congrFun h3 (3 / M)
    simp only [mem_ofPred_eq, h4]
    rw [mul_div_cancel₀ _ hM.ne']
    norm_num
  obtain ⟨r, hr0, hrA, hrB⟩ : ∃ r, 0 ≤ r ∧ r ∉ A ∧ r ∉ B := by
    by_contra! h
    have h1 := isPreconnected_Ici (a := (0 : ℝ)) |>.subset_left_of_subset_union hA hB hAB
      (fun r hr => or_iff_not_imp_left.2 fun h2 => by
        by_contra h3
        exact h3 (h r hr h2)) ⟨0, le_rfl, h0A⟩
    have h2 : (3 : ℝ) ∈ B := hbig 3 (by norm_num; linarith)
    exact disjoint_left.1 hAB (h1 (show (0 : ℝ) ≤ 3 by norm_num)) h2
  have huniq : ∀ s, 0 ≤ s → s ∉ A → s ∉ B → s = r := fun s hs hsA hsB => by
    have h1 := fst_eq_of_tendsto_saddle (hg s) hε hε1 hM (hg0 s) (hg r) (hg0 r) (hC s hsA hsB)
      (hC r hrA hrB) (a := 0) (by rw [hgi]) (by rw [hgi])
    rw [hgi, hgi] at h1
    exact (sq_eq_sq₀ hs hr0).1 h1
  have hlt : Ico 0 r ⊆ A := isPreconnected_Ico.subset_left_of_subset_union hA hB hAB
    (fun s hs => or_iff_not_imp_left.2 fun h2 => by
      by_contra h3
      exact hs.2.ne (huniq s hs.1 h2 h3))
    ⟨0, ⟨le_rfl, lt_of_le_of_ne hr0 fun h => hrA (h ▸ h0A)⟩, h0A⟩
  have hgt : Ioi r ⊆ B := isPreconnected_Ioi.subset_left_of_subset_union hB hA hAB.symm
    (fun s hs => or_iff_not_imp_left.2 fun h2 => by
      by_contra h3
      exact (show r < s from hs).ne' (huniq s (hr0.trans (le_of_lt hs)) h3 h2))
    ⟨r + 3, by simp, hbig _ (by nlinarith)⟩
  refine ⟨r, ?_, ?_, fun γ hγ hγ0 hγi => ?_⟩
  · obtain ⟨b, ⟨hb, hb'⟩, hb0⟩ := ((eventually_sqrt_add_eq_one (hg r) hε (hC r hrA hrB)).and
      (eventually_ge_atTop 0)).exists
    have hneg := fun τ (hτ : 0 ≤ τ) => neg_of_tendsto_saddle (hg r) hε hM (hg0 r) (hC r hrA hrB)
      (a := 0) (by rw [hgi]; norm_num) hτ
    have h1 : (g r b).1 ≤ (g r 0).1 := neg_le_neg_iff.1 <|
      le_of_hasDerivAt_nonneg (f := fun σ => -(g r σ).1) hb0
        (fun σ => (hasDerivAt_fst (hg r) σ).neg) fun σ hσ => neg_nonneg.2 <|
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg two_pos.le (cut_nonneg _ _)) (hneg σ hσ.1.le).le) (hg0 r σ)
    rw [hgi] at h1
    have h2 := hneg b hb0
    have h3 := Real.sq_sqrt hb.le
    have h4 : 1 < √(g r b).1 := by linarith
    by_contra! h5
    nlinarith [show (g r b).1 ≤ r ^ 2 from h1]
  · by_contra! h
    exact hrB (hbig r h)
  · set s := √(γ 0).1
    have hs : (γ 0).1 = s ^ 2 := (Real.sq_sqrt (hγ0 0)).symm
    have heq : γ = g s := FlowOrbit.eq_of_hasDerivAt ((contDiff_planeField ε M).of_le (by simp)) hγ
      (hg s) (c := 0) (by rw [hgi]; exact Prod.ext hs hγi)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    rw [hs]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [heq]
      exact hAs s (hlt ⟨hs0, lt_of_pow_lt_pow_left₀ 2 hr0 h⟩)
    · rw [heq, (sq_eq_sq₀ hs0 hr0).1 h]
      exact hC r hrA hrB
    · obtain ⟨σ, h1, h2, h3⟩ := hBp s (hgt (lt_of_pow_lt_pow_left₀ 2 hs0 h))
      refine ⟨σ, h1, heq ▸ h2, heq ▸ h3, ?_⟩
      have h4 := symmetric (hg s) h2 σ
      rw [sub_self, hgi] at h4
      rw [heq, two_mul, h4]
      simp

end FurtherProofs.TautFoliation.RimField

end
