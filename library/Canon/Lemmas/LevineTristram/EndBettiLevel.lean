/-
The first Betti number of the end of the level of a slab surface.
-/
import Canon.Lemmas.Bordism.ComponentRestriction
import Canon.Lemmas.LevineTristram.EndBetti
import Canon.Lemmas.LevineTristram.EndLevel
import Canon.Lemmas.LevineTristram.SlabSurface

/-!
# The first Betti number of the end of the level

Let `w` be a function as the level function of a slab surface.  For small `c > 0` the end
`Knot.endLevel w c` consists of three pieces in a row: the two parts outside the slab are graphs
over the two ends of the level and the middle part follows the zero set of `w`.  So it is
connected and its first Betti number is at most the sum of theirs.

## Main results

* `Knot.exists_pos_endLevel_preconnected_finrank_le`: the bound by the three pieces.
* `Knot.SlabSurface.exists_pos_endLevel_preconnected_finrank_le`: the bound by the genera, for
  two knots.
* `Knot.SlabSurface.exists_pos_endLevel_preconnected_finrank_le_bottom_empty`: the same with an
  empty bottom.
-/

open Set Filter AlgebraicTopology Module
open scoped ContDiff Manifold Topology EuclideanSpace

noncomputable section

namespace Knot

variable {w : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ} {c : ℝ}

/-- The part of the end over a side of the slab retracts up to homotopy into the end surface. -/
theorem exists_endPiece_model (hw : Continuous w) {I : Set ℝ} {a : ℝ}
    (hprod : ∀ x, ∀ t ∈ I, w (x, t) = w (x, a)) (hinj : InjOn slabHeight I)
    (hpos : ∀ t ∈ I, 0 < slabHeight t)
    {τ : ℝ → ℝ} (hτ : Continuous τ) (hτy : ∀ y, 0 < y → τ y ∈ I ∧ slabHeight (τ y) = y)
    {δ : ℝ} {Θ : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    (hΘ : Continuous fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => Θ q.1 q.2)
    (hΘ0 : ∀ p, Θ 0 p = p) (hvert : ∀ s x, (Θ s (x, a)).2 = a)
    (hΘw : ∀ s x, |(w (x, a)).im| ≤ δ → |(w (x, a)).re| ≤ δ → |(w (x, a)).re + s| ≤ δ →
      w (Θ s (x, a)) = w (x, a) + s)
    (hc : 0 < c) (hcδ : 2 * c ≤ δ) :
    ∃ (r : C(↥{p : ↥(endLevel w c) | p.1.2 ∈ I},
        ↥{x | (w (x, a)).im = 0 ∧ (w (x, a)).re ≤ 0}))
      (i : C(↥{x | (w (x, a)).im = 0 ∧ (w (x, a)).re ≤ 0},
        ↥{p : ↥(endLevel w c) | p.1.2 ∈ I})),
      (i.comp r).Homotopic (ContinuousMap.id _) := by
  -- the push off a neighbourhood of the link
  obtain ⟨σ, hσ⟩ : ∃ σ : EuclideanSpace ℝ (Fin 3) → ℝ,
      σ = fun x => min 0 (-(w (x, a)).re - 2 * c) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ρ = fun u x => (Θ ((1 - u) * σ x) (x, a)).1 := ⟨_, rfl⟩
  have hwa : Continuous fun x => w (x, a) := hw.comp (continuous_id.prodMk continuous_const)
  have hρc : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 3) => ρ q.1 q.2 := by
    have hσc : Continuous σ := by
      rw [hσ]
      exact continuous_const.min
        ((Complex.continuous_re.comp hwa).neg.sub continuous_const)
    rw [hρ]
    exact continuous_fst.comp (hΘ.comp (((continuous_const.sub continuous_fst).mul
      (hσc.comp continuous_snd)).prodMk (continuous_snd.prodMk continuous_const)))
  have hwρ : ∀ u x, 0 ≤ u → u ≤ 1 → (w (x, a)).im = 0 → (w (x, a)).re ≤ 0 →
      w (ρ u x, a) = w (x, a) + ((1 - u) * σ x : ℝ) := by
    intro u x hu0 hu1 him hre
    have hpair : (ρ u x, a) = Θ ((1 - u) * σ x) (x, a) :=
      Prod.ext (by simp [hρ]) (hvert _ _).symm
    rw [hpair]
    rcases le_total 0 (-(w (x, a)).re - 2 * c) with h | h
    · have h0 : σ x = 0 := by simp [hσ, min_eq_left h]
      simp [h0, hΘ0]
    · have hs : σ x = -(w (x, a)).re - 2 * c := by simp [hσ, min_eq_right h]
      refine hΘw _ x (by rw [him, abs_zero]; linarith) (abs_le.2 ⟨by linarith, by linarith⟩) ?_
      rw [hs]
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  -- the height over a point
  obtain ⟨T, hT⟩ : ∃ T : EuclideanSpace ℝ (Fin 3) → ℝ,
      T = fun x => τ (Real.log (-(w (x, a)).re / c)) := ⟨_, rfl⟩
  have hTmem : ∀ x, (w (x, a)).im = 0 → (w (x, a)).re < -c →
      T x ∈ I ∧ w (x, T x) + ((c * Real.exp (slabHeight (T x)) : ℝ) : ℂ) = 0 := by
    intro x him hre
    have hq : 1 < -(w (x, a)).re / c := by rw [lt_div_iff₀ hc]; linarith
    obtain ⟨hI, hDT⟩ := hτy _ (Real.log_pos hq)
    rw [hT]
    refine ⟨hI, ?_⟩
    rw [hprod x _ hI, hDT, Real.exp_log (by linarith), mul_div_cancel₀ _ hc.ne']
    exact Complex.ext (by simp) (by simp [him])
  have hmem : ∀ (u : unitInterval) x, (w (x, a)).im = 0 → (w (x, a)).re ≤ 0 →
      ((u : ℝ) = 0 ∨ (w (x, a)).re < -c) →
      (w (ρ u x, a)).im = 0 ∧ (w (ρ u x, a)).re < -c := by
    intro u x him hre hu
    have h := hwρ u x u.2.1 u.2.2 him hre
    refine ⟨by simp [h, him], ?_⟩
    rw [h, Complex.add_re, Complex.ofReal_re, hσ]
    dsimp only
    rcases hu with h0 | h0
    · rw [h0, sub_zero, one_mul]
      rcases le_total 0 (-(w (x, a)).re - 2 * c) with h' | h'
      · rw [min_eq_left h']; linarith
      · rw [min_eq_right h']; linarith
    · have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 u.2.2)
        (min_le_left 0 (-(w (x, a)).re - 2 * c))
      linarith
  have hTc : ∀ {X : Type} [TopologicalSpace X] (f : X → EuclideanSpace ℝ (Fin 3)), Continuous f →
      (∀ y, (w (f y, a)).re < -c) → Continuous fun y => T (f y) := by
    intro X _ f hf hlt
    rw [hT]
    exact hτ.comp ((((Complex.continuous_re.comp (hwa.comp hf)).neg).div_const c).log fun y =>
      (div_pos (show 0 < -(w (f y, a)).re by linarith [hlt y]) hc).ne')
  set U : Set ↥(endLevel w c) :=
    {p | p.1.2 ∈ I}
  have hU : ∀ p : U, (w (p.1.1.1, a)).im = 0 ∧ (w (p.1.1.1, a)).re < -c ∧
      T p.1.1.1 = p.1.1.2 := fun p => by
    obtain ⟨him, hre⟩ := mem_endLevel.1 p.1.2
    have hw' : w p.1.1 = w (p.1.1.1, a) := hprod p.1.1.1 p.1.1.2 p.2
    rw [hw'] at him hre
    have hexp : 1 < Real.exp (slabHeight p.1.1.2) := Real.one_lt_exp_iff.2 (hpos _ p.2)
    refine ⟨him, by nlinarith, ?_⟩
    rw [hT]
    dsimp only
    rw [hre, neg_neg, mul_div_cancel_left₀ _ hc.ne', Real.log_exp]
    exact hinj (hτy _ (hpos _ p.2)).1 p.2 (hτy _ (hpos _ p.2)).2
  let r : C(U, {x | (w (x, a)).im = 0 ∧ (w (x, a)).re ≤ 0}) :=
    ⟨fun p => ⟨p.1.1.1, (hU p).1, by linarith [(hU p).2.1]⟩,
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  have hi : ∀ (u : unitInterval) (x : {x | (w (x, a)).im = 0 ∧ (w (x, a)).re ≤ 0}),
      ((u : ℝ) = 0 ∨ (w (x.1, a)).re < -c) →
      T (ρ u x) ∈ I ∧
        w (ρ u x, T (ρ u x)) + ((c * Real.exp (slabHeight (T (ρ u x))) : ℝ) : ℂ) = 0 :=
    fun u x hu => hTmem _ (hmem u x x.2.1 x.2.2 hu).1 (hmem u x x.2.1 x.2.2 hu).2
  have h0 : (((0 : unitInterval) : ℝ)) = 0 := rfl
  let i : C({x | (w (x, a)).im = 0 ∧ (w (x, a)).re ≤ 0}, U) :=
    ⟨fun x => ⟨⟨(ρ (0 : unitInterval) x, T (ρ (0 : unitInterval) x)), (hi 0 x (Or.inl h0)).2⟩,
      (hi 0 x (Or.inl h0)).1⟩, by
      have h1 : Continuous fun x : {x | (w (x, a)).im = 0 ∧ (w (x, a)).re ≤ 0} =>
          ρ (0 : unitInterval) x :=
        hρc.comp (continuous_const.prodMk continuous_subtype_val)
      exact ((h1.prodMk (hTc _ h1 fun x => (hmem 0 x x.2.1 x.2.2 (Or.inl h0)).2)).subtype_mk
        _).subtype_mk _⟩
  refine ⟨r, i, ⟨{
    toFun := fun q => ⟨⟨(ρ q.1 (r q.2), T (ρ q.1 (r q.2))), (hi q.1 (r q.2) ?_).2⟩,
      (hi q.1 (r q.2) ?_).1⟩
    continuous_toFun := ?_
    map_zero_left := fun p => rfl
    map_one_left := fun p => ?_ }⟩⟩
  · exact Or.inr (hU q.2).2.1
  · exact Or.inr (hU q.2).2.1
  · have h1 : Continuous fun q : unitInterval × U => ρ q.1 (r q.2) :=
      hρc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (r.continuous.comp continuous_snd)))
    exact ((h1.prodMk (hTc _ h1 fun q =>
      (hmem q.1 (r q.2).1 (r q.2).2.1 (r q.2).2.2 (Or.inr (hU q.2).2.1)).2)).subtype_mk
      _).subtype_mk _
  · refine Subtype.ext (Subtype.ext ?_)
    have hρ1 : ρ ((1 : unitInterval) : ℝ) (r p) = p.1.1.1 := by simp [hρ, hΘ0, r]
    show (ρ ((1 : unitInterval) : ℝ) (r p), T (ρ ((1 : unitInterval) : ℝ) (r p))) = p.1.1
    rw [hρ1, (hU p).2.2]

/-- **The bound by the three pieces.**  For small `c > 0` the first Betti number of the end of
the level is at most the sum of those of the two end surfaces and the surface in the slab. -/
theorem exists_pos_endLevel_preconnected_finrank_le (hw : ContDiff ℝ ∞ w)
    (h₀ : ∀ x t, t ≤ 0 → w (x, t) = w (x, 0)) (h₁ : ∀ x t, 1 ≤ t → w (x, t) = w (x, 1))
    (hfar : ∃ R : ℝ, ∀ x t, R ≤ ‖x‖ → w (x, t) = 1)
    (hreg : ∀ p, w p = 0 → Function.Surjective (fderiv ℝ w p))
    (hK₀ : ∀ x ∈ {x | w (x, 0) = 0}, ∀ y ∈ {x | w (x, 0) = 0}, JoinedIn {x | w (x, 0) = 0} x y)
    (hK₁ : ∀ x ∈ {x | w (x, 1) = 0}, ∀ y ∈ {x | w (x, 1) = 0}, JoinedIn {x | w (x, 1) = 0} x y)
    (hF₀ : ∀ x y : ↥{x | (w (x, 0)).im = 0 ∧ (w (x, 0)).re ≤ 0}, Joined x y)
    (hF₁ : ∀ x y : ↥{x | (w (x, 1)).im = 0 ∧ (w (x, 1)).re ≤ 0}, Joined x y)
    (hne₀ : ∀ x, (w (x, 0)).im = 0 → (w (x, 0)).re ≤ 0 → ∃ y, w (y, 0) = 0)
    (hne₁ : ∀ x, (w (x, 1)).im = 0 → (w (x, 1)).re ≤ 0 → ∃ y, w (y, 1) = 0)
    [PathConnectedSpace ↥{p | w p = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1}]
    [FiniteDimensional ℚ
      (singularCohomologyB ℚ ↥{x | (w (x, 0)).im = 0 ∧ (w (x, 0)).re ≤ 0} ℚ 1)]
    [FiniteDimensional ℚ
      (singularCohomologyB ℚ ↥{p | w p = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1} ℚ 1)]
    [FiniteDimensional ℚ
      (singularCohomologyB ℚ ↥{x | (w (x, 1)).im = 0 ∧ (w (x, 1)).re ≤ 0} ℚ 1)] :
    ∃ c₀ > 0, ∀ c : ℝ, 0 < c → c ≤ c₀ →
      PreconnectedSpace ↥(endLevel w c) ∧
      FiniteDimensional ℚ (singularCohomologyB ℚ ↥(endLevel w c) ℚ 1) ∧
      finrank ℚ (singularCohomologyB ℚ ↥(endLevel w c) ℚ 1) ≤
      finrank ℚ (singularCohomologyB ℚ ↥{x | (w (x, 0)).im = 0 ∧ (w (x, 0)).re ≤ 0} ℚ 1) +
        finrank ℚ (singularCohomologyB ℚ ↥{p | w p = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1} ℚ 1) +
        finrank ℚ (singularCohomologyB ℚ ↥{x | (w (x, 1)).im = 0 ∧ (w (x, 1)).re ≤ 0} ℚ 1) := by
  obtain ⟨δ, Θ, hδ, hΘ, hΘ0, hΘadd, hvert, hslab, hΘw⟩ := exists_levelFlow hw h₀ h₁ hfar hreg
  have hD : Continuous slabHeight := contDiff_slabHeight.continuous
  have hD01 : ∀ t ∈ Icc (0 : ℝ) 1, slabHeight t = 0 := fun t ht => slabHeight_of_mem ht
  obtain ⟨τ₀, hτ₀, hτ₀y⟩ : ∃ τ : ℝ → ℝ, Continuous τ ∧
      ∀ y, 0 < y → τ y ∈ Iio (0 : ℝ) ∧ slabHeight (τ y) = y := by
    refine ⟨fun y => -endGrowthInv y, continuous_endGrowthInv.neg, fun y hy => ?_⟩
    have h : 0 < endGrowthInv y := endGrowthInv_zero ▸ endGrowthInv.strictMono hy
    exact ⟨neg_neg_of_pos h, by rw [slabHeight_of_nonpos (neg_nonpos.2 h.le), neg_neg,
      endGrowth_endGrowthInv hy.le]⟩
  obtain ⟨τ₁, hτ₁, hτ₁y⟩ : ∃ τ : ℝ → ℝ, Continuous τ ∧
      ∀ y, 0 < y → τ y ∈ Ioi (1 : ℝ) ∧ slabHeight (τ y) = y := by
    refine ⟨fun y => 1 + endGrowthInv y, continuous_const.add continuous_endGrowthInv,
      fun y hy => ?_⟩
    have h : 0 < endGrowthInv y := endGrowthInv_zero ▸ endGrowthInv.strictMono hy
    exact ⟨lt_add_of_pos_right 1 h, by rw [slabHeight_of_one_le (le_add_of_nonneg_right h.le),
      add_sub_cancel_left, endGrowth_endGrowthInv hy.le]⟩
  obtain ⟨M, hM⟩ : ∃ M, ∀ t ∈ Icc (-1 : ℝ) 2, |slabHeight t| ≤ M :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn hD.continuousOn
  refine ⟨δ * Real.exp (-|M|) / 2, by positivity, fun c hc hcc => ?_⟩
  have hexp1 : Real.exp (-|M|) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg M))
  have h2c : 2 * c ≤ δ := by nlinarith
  have hcE : ∀ t ∈ Icc (-1 : ℝ) 2, |c * Real.exp (slabHeight t)| ≤ δ := fun t ht => by
    rw [abs_of_pos (by positivity)]
    calc c * Real.exp (slabHeight t) ≤ (δ * Real.exp (-|M|) / 2) * Real.exp |M| := by
          gcongr
          exact (le_abs_self _).trans ((hM t ht).trans (le_abs_self M))
      _ = δ / 2 := by
          rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
            mul_one]
      _ ≤ δ := by linarith
  have hkeep : ∀ s p, slabHeight (Θ s p).2 = slabHeight p.2 := fun s p => by
    by_cases h : p.2 ≤ 0 ∨ 1 ≤ p.2
    · rw [hvert s p h]
    · simp only [not_or, not_le] at h
      rw [hD01 _ (hslab s p ⟨h.1.le, h.2.le⟩), hD01 _ ⟨h.1.le, h.2.le⟩]
  have hwin : ∀ s p, p.2 ∈ Ioo (-1 / 2 : ℝ) (3 / 2) → (Θ s p).2 ∈ Ioo (-1 / 2 : ℝ) (3 / 2) :=
    fun s p hp => by
      by_cases h : p.2 ≤ 0 ∨ 1 ≤ p.2
      · rwa [hvert s p h]
      · simp only [not_or, not_le] at h
        obtain ⟨h', h''⟩ := hslab s p ⟨h.1.le, h.2.le⟩
        exact ⟨by linarith, by linarith⟩
  have h12 : ∀ t ∈ Ioo (-1 / 2 : ℝ) (3 / 2), t ∈ Icc (-1 : ℝ) 2 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- from the zero set to the end and back
  obtain ⟨fwd, hfwd⟩ : ∃ fwd : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ,
      fwd = fun z => Θ (-(c * Real.exp (slabHeight z.2))) z := ⟨_, rfl⟩
  obtain ⟨back, hback⟩ : ∃ back : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ,
      back = fun p => Θ (c * Real.exp (slabHeight p.2)) p := ⟨_, rfl⟩
  have hfwdc : Continuous fwd := by
    rw [hfwd]
    exact hΘ.comp ((continuous_const.mul
      (Real.continuous_exp.comp (hD.comp continuous_snd))).neg.prodMk continuous_id)
  have hbackc : Continuous back := by
    rw [hback]
    exact hΘ.comp ((continuous_const.mul
      (Real.continuous_exp.comp (hD.comp continuous_snd))).prodMk continuous_id)
  have hfwdw : ∀ z, w z = 0 → z.2 ∈ Icc (-1 : ℝ) 2 →
      w (fwd z) + ((c * Real.exp (slabHeight (fwd z).2) : ℝ) : ℂ) = 0 := fun z hz ht => by
    rw [hfwd]
    dsimp only
    rw [hkeep, hΘw _ _ ht (by simp [hz, hδ.le]) (by simp [hz, hδ.le])
      (by simpa [hz] using hcE _ ht), hz]
    push_cast
    ring
  have hbackw : ∀ p, w p + ((c * Real.exp (slabHeight p.2) : ℝ) : ℂ) = 0 → p.2 ∈ Icc (-1 : ℝ) 2 →
      w (back p) = 0 := fun p hp ht => by
    obtain ⟨him, hre⟩ := mem_endLevel.1 hp
    rw [hback]
    dsimp only
    rw [hΘw _ _ ht (by simp [him, hδ.le]) (by rw [hre, abs_neg]; exact hcE _ ht)
      (by simp [hre, hδ.le]), hp]
  have hfb : ∀ p, fwd (back p) = p := fun p => by
    rw [hfwd, hback]
    dsimp only
    rw [hkeep, ← hΘadd, neg_add_cancel, hΘ0]
  have hclamp : ∀ z : EuclideanSpace ℝ (Fin 3) × ℝ, w z = 0 → ∀ u ∈ Icc (0 : ℝ) 1,
      w (z.1, (1 - u) * (projIcc (0 : ℝ) 1 zero_le_one z.2 : ℝ) + u * z.2) = 0 :=
    fun z hz u hu => by
    rcases le_or_gt z.2 0 with h | h
    · rw [projIcc_of_le_left zero_le_one h, h₀ _ _ (by nlinarith [hu.1]), ← h₀ _ _ h]
      exact hz
    rcases le_or_gt 1 z.2 with h' | h'
    · rw [projIcc_of_right_le zero_le_one h', h₁ _ _ (by nlinarith [hu.1]), ← h₁ _ _ h']
      exact hz
    · rw [projIcc_of_mem zero_le_one ⟨h.le, h'.le⟩,
        show (1 - u) * z.2 + u * z.2 = z.2 by ring]
      exact hz
  have hwinu : ∀ t ∈ Ioo (-1 / 2 : ℝ) (3 / 2), ∀ u ∈ Icc (0 : ℝ) 1,
      (1 - u) * (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) + u * t ∈ Ioo (-1 / 2 : ℝ) (3 / 2) :=
    fun t ht u hu => by
      have hp := (projIcc (0 : ℝ) 1 zero_le_one t).2
      exact convex_Ioo (-1 / 2 : ℝ) (3 / 2) ⟨by linarith [hp.1], by linarith [hp.2]⟩ ht
        (sub_nonneg.2 hu.2) hu.1 (by ring)
  -- the three open pieces
  let V := ↥(endLevel w c)
  let U₀ : Set V := {p | p.1.2 ∈ Iio (0 : ℝ)}
  let U : Set V := {p | p.1.2 ∈ Ioo (-1 / 2 : ℝ) (3 / 2)}
  let U₁ : Set V := {p | p.1.2 ∈ Ioi (1 : ℝ)}
  have hsnd : Continuous fun p : V => p.1.2 := continuous_snd.comp continuous_subtype_val
  have hinjA : InjOn slabHeight (Iio (0 : ℝ)) := fun x hx y hy h => by
    have h' := congrArg endGrowthInv h
    rw [slabHeight_of_nonpos (mem_Iio.1 hx).le, slabHeight_of_nonpos (mem_Iio.1 hy).le,
      endGrowthInv_endGrowth (neg_nonneg.2 (mem_Iio.1 hx).le),
      endGrowthInv_endGrowth (neg_nonneg.2 (mem_Iio.1 hy).le)] at h'
    exact neg_injective h'
  have hinjB : InjOn slabHeight (Ioi (1 : ℝ)) := fun x hx y hy h => by
    have h' := congrArg endGrowthInv h
    rw [slabHeight_of_one_le (mem_Ioi.1 hx).le, slabHeight_of_one_le (mem_Ioi.1 hy).le,
      endGrowthInv_endGrowth (sub_nonneg.2 (mem_Ioi.1 hx).le),
      endGrowthInv_endGrowth (sub_nonneg.2 (mem_Ioi.1 hy).le)] at h'
    exact sub_left_inj.1 h'
  have hposA : ∀ t ∈ Iio (0 : ℝ), 0 < slabHeight t := fun t ht =>
    slabHeight_of_nonpos (mem_Iio.1 ht).le ▸ endGrowth_pos (neg_pos.2 ht)
  have hposB : ∀ t ∈ Ioi (1 : ℝ), 0 < slabHeight t := fun t ht =>
    slabHeight_of_one_le (mem_Ioi.1 ht).le ▸ endGrowth_pos (sub_pos.2 ht)
  obtain ⟨r₀, i₀, hr₀⟩ := exists_endPiece_model (I := Iio (0 : ℝ)) (a := 0) hw.continuous
    (fun x t ht => h₀ x t (le_of_lt ht)) hinjA hposA hτ₀
    hτ₀y hΘ hΘ0 (fun s x => hvert s (x, 0) (Or.inl le_rfl))
    (fun s x => hΘw s (x, 0) (by norm_num)) hc h2c
  obtain ⟨r₁, i₁, hr₁⟩ := exists_endPiece_model (I := Ioi (1 : ℝ)) (a := 1) hw.continuous
    (fun x t ht => h₁ x t (le_of_lt ht)) hinjB hposB hτ₁
    hτ₁y hΘ hΘ0 (fun s x => hvert s (x, 1) (Or.inr le_rfl))
    (fun s x => hΘw s (x, 1) (by norm_num)) hc h2c
  let r : C(U, {p : EuclideanSpace ℝ (Fin 3) × ℝ | w p = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1}) :=
    ⟨fun p => ⟨((back p.1.1).1, projIcc (0 : ℝ) 1 zero_le_one (back p.1.1).2), by
      simpa using hclamp _ (hbackw _ p.1.2 (h12 _ p.2)) 0 (by norm_num), Subtype.coe_prop _⟩,
      ((continuous_fst.comp (hbackc.comp (continuous_subtype_val.comp continuous_subtype_val))
        ).prodMk (continuous_subtype_val.comp (continuous_projIcc.comp (continuous_snd.comp
        (hbackc.comp (continuous_subtype_val.comp continuous_subtype_val)))))).subtype_mk _⟩
  have hwinI : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Ioo (-1 / 2 : ℝ) (3 / 2) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hiU : ∀ z : {p : EuclideanSpace ℝ (Fin 3) × ℝ | w p = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1},
      (fwd z).2 ∈ Ioo (-1 / 2 : ℝ) (3 / 2) := fun z => by
    rw [hfwd]
    exact hwin _ _ (hwinI _ z.2.2)
  let i : C({p : EuclideanSpace ℝ (Fin 3) × ℝ | w p = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1}, U) :=
    ⟨fun z => ⟨⟨fwd z, hfwdw z z.2.1 (h12 _ (hwinI _ z.2.2))⟩, hiU z⟩,
      ((hfwdc.comp continuous_subtype_val).subtype_mk _).subtype_mk hiU⟩
  let mid : unitInterval × U → EuclideanSpace ℝ (Fin 3) × ℝ := fun q =>
    ((back q.2.1.1).1,
      (1 - (q.1 : ℝ)) * (projIcc (0 : ℝ) 1 zero_le_one (back q.2.1.1).2 : ℝ) +
        (q.1 : ℝ) * (back q.2.1.1).2)
  have hmid : ∀ q, w (mid q) = 0 ∧ (mid q).2 ∈ Ioo (-1 / 2 : ℝ) (3 / 2) := fun q => by
    refine ⟨hclamp _ (hbackw _ q.2.1.2 (h12 _ q.2.2)) _ q.1.2, hwinu _ ?_ _ q.1.2⟩
    rw [hback]
    exact hwin _ _ q.2.2
  have hr : (i.comp r).Homotopic (ContinuousMap.id _) := by
    refine ⟨{
      toFun := fun q => ⟨⟨fwd (mid q), hfwdw _ (hmid q).1 (h12 _ (hmid q).2)⟩, ?_⟩
      continuous_toFun := ?_
      map_zero_left := fun p => ?_
      map_one_left := fun p => ?_ }⟩
    · show (fwd (mid q)).2 ∈ Ioo (-1 / 2 : ℝ) (3 / 2)
      rw [hfwd]
      exact hwin _ _ (hmid q).2
    · have hb : Continuous fun q : unitInterval × U => back q.2.1.1 :=
        hbackc.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
      have hu : Continuous fun q : unitInterval × U => (q.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      exact ((hfwdc.comp ((continuous_fst.comp hb).prodMk (((continuous_const.sub hu).mul
        (continuous_subtype_val.comp (continuous_projIcc.comp (continuous_snd.comp hb)))).add
        (hu.mul (continuous_snd.comp hb))))).subtype_mk _).subtype_mk _
    · exact Subtype.ext (Subtype.ext (by simp [mid, i, r]))
    · exact Subtype.ext (Subtype.ext (by simp [mid, hfb]))
  -- the overlaps are images of a link times an interval
  have hjoin : ∀ (J : Set ℝ) (a : ℝ) (S : Set V), Convex ℝ J → S = {p : V | p.1.2 ∈ J} →
      (∀ t ∈ J, t ∈ Icc (-1 : ℝ) 2) → (∀ t ∈ J, t ≤ 0 ∨ 1 ≤ t) →
      (∀ x, ∀ t ∈ J, w (x, t) = w (x, a)) →
      (∀ x ∈ {x | w (x, a) = 0}, ∀ y ∈ {x | w (x, a) = 0}, JoinedIn {x | w (x, a) = 0} x y) →
      ∀ p ∈ S, ∀ q ∈ S, JoinedIn S p q := by
    intro J a S hJ hS hJw hJout hprod hK p hp q hq
    subst hS
    have hside : ∀ p : V, p.1.2 ∈ J → (back p.1).2 = p.1.2 := fun p hp => by
      rw [hback]; exact hvert _ _ (hJout _ hp)
    have hKmem : ∀ p : V, p.1.2 ∈ J → w ((back p.1).1, a) = 0 := fun p hp => by
      rw [← hprod _ _ (hside p hp ▸ hp : (back p.1).2 ∈ J)]
      exact hbackw _ p.2 (hJw _ hp)
    have hj := hK _ (hKmem p hp) _ (hKmem q hq)
    let γ := hj.somePath
    let f : unitInterval → EuclideanSpace ℝ (Fin 3) × ℝ := fun u =>
      (γ u, (1 - (u : ℝ)) * p.1.2 + (u : ℝ) * q.1.2)
    have hfJ : ∀ u, (f u).2 ∈ J := fun u =>
      hJ hp hq (sub_nonneg.2 u.2.2) u.2.1 (by ring)
    have hf0 : ∀ u, w (f u) = 0 := fun u => (hprod _ _ (hfJ u)).trans (hj.somePath_mem u)
    refine ⟨{
      toFun := fun u => ⟨fwd (f u), hfwdw _ (hf0 u) (hJw _ (hfJ u))⟩
      continuous_toFun := (hfwdc.comp (γ.continuous.prodMk
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)))).subtype_mk _
      source' := Subtype.ext ?_
      target' := Subtype.ext ?_ }, fun u => ?_⟩
    · simp only [f, γ.source, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      rw [← hside p hp, Prod.mk.eta, hfb]
    · simp only [f, γ.target, Set.Icc.coe_one, sub_self, one_mul, zero_mul, zero_add]
      rw [← hside q hq, Prod.mk.eta, hfb]
    · show (fwd (f u)).2 ∈ J
      rw [hfwd]
      exact (hvert _ _ (hJout _ (hfJ u))).symm ▸ hfJ u
  -- every point is joined to the middle piece
  have hpre : PreconnectedSpace ↥(endLevel w c) := by
    have hto : ∀ {S : Set V} {P : Type} [TopologicalSpace P] (r' : C(S, P)) (i' : C(P, S)),
        (i'.comp r').Homotopic (ContinuousMap.id _) → (∀ x y : P, Joined x y) →
        ∀ p q : S, Joined (p : V) q := fun r' i' hh hP p q => by
      have hj : ∀ p, Joined (i' (r' p)) p := fun p => hh.elim fun H => ⟨H.evalAt p⟩
      exact (((hj p).symm.trans ((hP (r' p) (r' q)).map i'.continuous)).trans (hj q)).map
        continuous_subtype_val
    have hUU : ∀ p q : V, p ∈ U → q ∈ U → Joined p q := fun p q hp hq =>
      hto r i hr (fun x y => PathConnectedSpace.joined x y) ⟨p, hp⟩ ⟨q, hq⟩
    have hmeet : ∀ y t, t ∈ Ioo (-1 / 2 : ℝ) (3 / 2) → (t ≤ 0 ∨ 1 ≤ t) → w (y, t) = 0 →
        ∃ q : V, q.1.2 = t ∧ q ∈ U := fun y t ht hout hy => by
      have h2 : (fwd (y, t)).2 = t := by rw [hfwd]; exact hvert _ _ hout
      exact ⟨⟨fwd (y, t), hfwdw _ hy (h12 _ ht)⟩, h2,
        show (fwd (y, t)).2 ∈ Ioo (-1 / 2 : ℝ) (3 / 2) from h2.symm ▸ ht⟩
    have hall : ∀ p : V, ∃ q ∈ U, Joined p q := fun p => by
      rcases lt_or_ge p.1.2 0 with h | h
      · obtain ⟨y, hy⟩ := hne₀ _ (r₀ ⟨p, h⟩).2.1 (r₀ ⟨p, h⟩).2.2
        obtain ⟨q, hqt, hq⟩ := hmeet y (-1 / 4) ⟨by norm_num, by norm_num⟩ (Or.inl (by norm_num))
          ((h₀ y _ (by norm_num)).trans hy)
        exact ⟨q, hq, hto r₀ i₀ hr₀ hF₀ ⟨p, h⟩ ⟨q, by
          show q.1.2 < 0
          rw [hqt]; norm_num⟩⟩
      rcases lt_or_ge 1 p.1.2 with h' | h'
      · obtain ⟨y, hy⟩ := hne₁ _ (r₁ ⟨p, h'⟩).2.1 (r₁ ⟨p, h'⟩).2.2
        obtain ⟨q, hqt, hq⟩ := hmeet y (5 / 4) ⟨by norm_num, by norm_num⟩ (Or.inr (by norm_num))
          ((h₁ y _ (by norm_num)).trans hy)
        exact ⟨q, hq, hto r₁ i₁ hr₁ hF₁ ⟨p, h'⟩ ⟨q, by
          show 1 < q.1.2
          rw [hqt]; norm_num⟩⟩
      · exact ⟨p, hwinI _ ⟨h, h'⟩, Joined.refl p⟩
    rcases isEmpty_or_nonempty V with hV | hV
    · exact ⟨Subsingleton.isPreconnected (Set.subsingleton_of_subsingleton)⟩
    · have : PathConnectedSpace V := ⟨hV, fun p q => by
        obtain ⟨p', hp', hpp⟩ := hall p
        obtain ⟨q', hq', hqq⟩ := hall q
        exact (hpp.trans (hUU p' q' hp' hq')).trans hqq.symm⟩
      exact inferInstanceAs (PreconnectedSpace V)
  exact ⟨hpre, finite_and_finrank_le_of_threePieces (U₀ := U₀) (U := U) (U₁ := U₁)
    (isOpen_Iio.preimage hsnd) (isOpen_Ioo.preimage hsnd) (isOpen_Ioi.preimage hsnd)
    (Set.disjoint_left.2 fun p h h' => by
      simp only [U₀, U₁, mem_ofPred_eq, mem_Iio, mem_Ioi] at h h'
      linarith)
    (eq_univ_of_forall fun p => by
      rcases lt_or_ge p.1.2 0 with h | h
      · exact Or.inl (Or.inl h)
      rcases lt_or_ge 1 p.1.2 with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr (hwinI _ ⟨h, h'⟩))
    (hjoin (Ioo (-1 / 2) 0) 0 (U₀ ∩ U) (convex_Ioo _ _)
      (by
        ext p
        simp only [U₀, U, mem_inter_iff, mem_ofPred_eq, mem_Iio, mem_Ioo]
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, by linarith⟩⟩)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (fun t ht => Or.inl ht.2.le)
      (fun x t ht => h₀ x t ht.2.le) hK₀)
    (hjoin (Ioo 1 (3 / 2)) 1 (U₁ ∩ U) (convex_Ioo _ _)
      (by
        ext p
        simp only [U₁, U, mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by linarith, h.2⟩⟩)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (fun t ht => Or.inr ht.1.le)
      (fun x t ht => h₁ x t ht.1.le) hK₁)
    r₀ i₀ hr₀ r i hr r₁ i₁ hr₁⟩

/-- The carrier of a knot is path-connected. -/
theorem joinedIn_carrier (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∀ x ∈ K.carrier, ∀ y ∈ K.carrier, JoinedIn K.carrier x y := by
  intro x hx y hy
  have h : K.carrier = range (K 0) := by
    ext z
    simp [Link.carrier, Fin.exists_fin_one]
  rw [h] at hx hy ⊢
  exact (isPathConnected_range (K.contMDiff 0).continuous).joinedIn x hx y hy

/-- **The bound by the genera.**  For the level function of a slab surface of genus `g` between
two knots with end surfaces of genera `g₀` and `g₁`. -/
theorem SlabSurface.exists_pos_endLevel_preconnected_finrank_le {g g₀ g₁ : ℕ}
    {K₀ K₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T : SlabSurface K₀ K₁ g)
    (hw : ContDiff ℝ ∞ w) (hzero : ∀ p, w p = 0 ↔ T.sect p = 0)
    (h₀ : ∀ x t, t ≤ 0 → w (x, t) = w (x, 0)) (h₁ : ∀ x t, 1 ≤ t → w (x, t) = w (x, 1))
    (hfar : ∃ R : ℝ, ∀ x t, R ≤ ‖x‖ → w (x, t) = 1)
    (hreg : ∀ p, w p = 0 → Function.Surjective (fderiv ℝ w p))
    {F₀ F₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hF₀ : {x | (w (x, 0)).im = 0 ∧ (w (x, 0)).re ≤ 0} = F₀)
    (hF₁ : {x | (w (x, 1)).im = 0 ∧ (w (x, 1)).re ≤ 0} = F₁)
    (hg₀ : Surface.IsOfType F₀ g₀ 1 0) (hg₁ : Surface.IsOfType F₁ g₁ 1 0) :
    ∃ c₀ > 0, ∀ c : ℝ, 0 < c → c ≤ c₀ →
      PreconnectedSpace ↥(endLevel w c) ∧
      FiniteDimensional ℚ (singularCohomologyB ℚ ↥(endLevel w c) ℚ 1) ∧
      finrank ℚ (singularCohomologyB ℚ ↥(endLevel w c) ℚ 1) ≤
      2 * g₀ + 2 * g₁ + 2 * g + 1 := by
  subst hF₀ hF₁
  have hZ : {p | w p = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1} = {p | T.sect p = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1} := by
    simp only [hzero]
  obtain ⟨hf₀, hd₀⟩ := hg₀.finite_and_finrank_singularCohomologyB_one (m := 0)
  obtain ⟨hf₁, hd₁⟩ := hg₁.finite_and_finrank_singularCohomologyB_one (m := 0)
  obtain ⟨hf, hd⟩ := (hZ.symm ▸ T.isOfType : Surface.IsOfType
    ↥{p | w p = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1} g (1 + 1) 0).finite_and_finrank_singularCohomologyB_one
  have hk₀ : {x | w (x, 0) = 0} = K₀.carrier := by
    ext x; simp [hzero, T.sect_zero_eq_zero_iff]
  have hk₁ : {x | w (x, 1) = 0} = K₁.carrier := by
    ext x; simp [hzero, T.sect_one_eq_zero_iff]
  have := (hZ.symm ▸ T.isOfType : Surface.IsOfType
    ↥{p | w p = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1} g (1 + 1) 0).pathConnectedSpace
  have hne : ∀ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, K.carrier.Nonempty := fun K =>
    ⟨K 0 0, mem_iUnion.2 ⟨0, mem_range_self 0⟩⟩
  have := hg₀.pathConnectedSpace
  have := hg₁.pathConnectedSpace
  obtain ⟨c₀, hc₀, h⟩ := Knot.exists_pos_endLevel_preconnected_finrank_le hw h₀ h₁ hfar hreg
    (hk₀.symm ▸ joinedIn_carrier K₀) (hk₁.symm ▸ joinedIn_carrier K₁)
    (fun x y => PathConnectedSpace.joined x y) (fun x y => PathConnectedSpace.joined x y)
    (fun _ _ _ => (hne K₀).imp fun y hy => (hk₀.symm ▸ hy : y ∈ {x | w (x, 0) = 0}))
    (fun _ _ _ => (hne K₁).imp fun y hy => (hk₁.symm ▸ hy : y ∈ {x | w (x, 1) = 0}))
  refine ⟨c₀, hc₀, fun c hc hcc => ⟨(h c hc hcc).1, (h c hc hcc).2.1, (h c hc hcc).2.2.trans ?_⟩⟩
  omega

/-- **The bound with an empty bottom.**  For the level function of a slab surface of genus `g`
bounded by one knot with an end surface of genus `g₁`. -/
theorem SlabSurface.exists_pos_endLevel_preconnected_finrank_le_bottom_empty {g g₁ : ℕ}
    {E₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0}
    {K₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T : SlabSurface E₀ K₁ g)
    (hw : ContDiff ℝ ∞ w) (hzero : ∀ p, w p = 0 ↔ T.sect p = 0)
    (h₀ : ∀ x t, t ≤ 0 → w (x, t) = w (x, 0)) (h₁ : ∀ x t, 1 ≤ t → w (x, t) = w (x, 1))
    (hfar : ∃ R : ℝ, ∀ x t, R ≤ ‖x‖ → w (x, t) = 1)
    (hreg : ∀ p, w p = 0 → Function.Surjective (fderiv ℝ w p))
    {F₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hF₀ : ∀ x, ¬((w (x, 0)).im = 0 ∧ (w (x, 0)).re ≤ 0))
    (hF₁ : {x | (w (x, 1)).im = 0 ∧ (w (x, 1)).re ≤ 0} = F₁)
    (hg₁ : Surface.IsOfType F₁ g₁ 1 0) :
    ∃ c₀ > 0, ∀ c : ℝ, 0 < c → c ≤ c₀ →
      PreconnectedSpace ↥(endLevel w c) ∧
      FiniteDimensional ℚ (singularCohomologyB ℚ ↥(endLevel w c) ℚ 1) ∧
      finrank ℚ (singularCohomologyB ℚ ↥(endLevel w c) ℚ 1) ≤
      2 * g₁ + 2 * g := by
  subst hF₁
  have : IsEmpty ↥{x | (w (x, 0)).im = 0 ∧ (w (x, 0)).re ≤ 0} := ⟨fun x => hF₀ x.1 x.2⟩
  have hs : Subsingleton
      (singularCohomologyB ℚ ↥{x | (w (x, 0)).im = 0 ∧ (w (x, 0)).re ≤ 0} ℚ 1) :=
    singularCohomologyB.subsingleton_of_isEmpty ℚ ℚ 1
  have hd₀ := Module.finrank_zero_of_subsingleton (R := ℚ)
    (M := singularCohomologyB ℚ ↥{x | (w (x, 0)).im = 0 ∧ (w (x, 0)).re ≤ 0} ℚ 1)
  have hZ : {p | w p = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1} = {p | T.sect p = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1} := by
    simp only [hzero]
  obtain ⟨hf₁, hd₁⟩ := hg₁.finite_and_finrank_singularCohomologyB_one (m := 0)
  obtain ⟨hf, hd⟩ := (hZ.symm ▸ T.isOfType : Surface.IsOfType
    ↥{p | w p = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1} g (0 + 1) 0).finite_and_finrank_singularCohomologyB_one
  have hk₀ : ∀ x, w (x, 0) ≠ 0 := fun x hx => hF₀ x (by simp [hx])
  have hk₁ : {x | w (x, 1) = 0} = K₁.carrier := by
    ext x; simp [hzero, T.sect_one_eq_zero_iff]
  have := (hZ.symm ▸ T.isOfType : Surface.IsOfType
    ↥{p | w p = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1} g (0 + 1) 0).pathConnectedSpace
  have hne : K₁.carrier.Nonempty := ⟨K₁ 0 0, mem_iUnion.2 ⟨0, mem_range_self 0⟩⟩
  have := hg₁.pathConnectedSpace
  obtain ⟨c₀, hc₀, h⟩ := Knot.exists_pos_endLevel_preconnected_finrank_le hw h₀ h₁ hfar hreg
    (fun x hx => absurd hx (hk₀ x)) (hk₁.symm ▸ joinedIn_carrier K₁)
    (fun x _ => isEmptyElim x) (fun x y => PathConnectedSpace.joined x y)
    (fun x hx hx' => absurd ⟨hx, hx'⟩ (hF₀ x))
    (fun _ _ _ => hne.imp fun y hy => (hk₁.symm ▸ hy : y ∈ {x | w (x, 1) = 0}))
  refine ⟨c₀, hc₀, fun c hc hcc => ⟨(h c hc hcc).1, (h c hc hcc).2.1, (h c hc hcc).2.2.trans ?_⟩⟩
  omega

end Knot
