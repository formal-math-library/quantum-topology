/-
Uniform margins near the ends of a family of arcs.
-/
import Canon.Lemmas.Knot.TangleClosure.LinearEnds

/-!
# Margins at the ends of a family

Over the compact interval of times the arcs of a family have, near their ends, slopes bounded
below and separate feet, and away from them heights bounded away from `0` and `1`.

## Main results

* `Knot.ArcFamily.Margins`: the margins.
* `Knot.ArcFamily.exists_margins`: they exist.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Knot

/-- A property that holds near `0` at each point of a compact set holds near `0` at all of them. -/
theorem exists_uniform_radius {X Y : Type*} [NormedAddCommGroup X] [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) {P : X → Y → Prop}
    (h : ∀ y ∈ K, ∀ᶠ q in 𝓝 ((0 : X), y), P q.1 q.2) :
    ∃ e : ℝ, 0 < e ∧ ∀ x : X, ‖x‖ ≤ e → ∀ y ∈ K, P x y := by
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 (hK.eventually_forall_of_forall_eventually h)
  exact ⟨r / 2, half_pos hr, fun x hx => hr' (by rw [dist_zero_right]; linarith)⟩

namespace ArcFamily

variable {n : ℕ} (α : ArcFamily n)

/-- The parameter kept in `[0, 1]`. -/
def clampUnit (s : ℝ) : ℝ := max 0 (min 1 s)

theorem continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clampUnit_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : clampUnit s = s := by
  simp [clampUnit, hs.1, hs.2]

theorem clampUnit_mem (s : ℝ) : clampUnit s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The arcs, extended to all parameters, are continuous in both. -/
theorem continuous_arc_clamp (i : Fin n) :
    Continuous fun p : ℝ × ℝ => α.arc p.1 i (clampUnit p.2) :=
  (α.isArcMotion.contDiffOn i).continuousOn.comp_continuous
    (continuous_fst.prodMk (continuous_clampUnit.comp continuous_snd))
    fun _ => ⟨mem_univ _, clampUnit_mem _⟩

/-- The velocity of an arc is the partial derivative of the family. -/
theorem derivWithin_arc_eq (w : ℝ) (i : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    derivWithin (α.arc w i) (Icc 0 1) s =
      fderivWithin ℝ (fun p : ℝ × ℝ => α.arc p.1 i p.2) (univ ×ˢ Icc 0 1) (w, s) (0, 1) := by
  have hp : ((w, s) : ℝ × ℝ) ∈ univ ×ˢ Icc (0 : ℝ) 1 := ⟨mem_univ _, hs⟩
  have hline : HasDerivAt (fun x : ℝ => (w, x)) ((0, 1) : ℝ × ℝ) s :=
    (hasDerivAt_const s w).prodMk (hasDerivAt_id s)
  exact ((((α.isArcMotion.contDiffOn i).differentiableOn (by simp) _ hp).hasFDerivWithinAt).comp_hasDerivWithinAt
    (f := fun x : ℝ => (w, x)) s hline.hasDerivWithinAt
    fun _ hx => ⟨mem_univ _, hx⟩).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)

/-- The velocities, extended to all parameters, are continuous in both. -/
theorem continuous_velocity_clamp (i : Fin n) :
    Continuous fun p : ℝ × ℝ => derivWithin (α.arc p.1 i) (Icc 0 1) (clampUnit p.2) := by
  have hc : ContinuousOn (fun p : ℝ × ℝ =>
      fderivWithin ℝ (fun p : ℝ × ℝ => α.arc p.1 i p.2) (univ ×ˢ Icc 0 1) p (0, 1))
      (univ ×ˢ Icc 0 1) :=
    ((α.isArcMotion.contDiffOn i).continuousOn_fderivWithin
      (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)) (by simp)).clm_apply continuousOn_const
  simp only [α.derivWithin_arc_eq _ i (clampUnit_mem _)]
  exact hc.comp_continuous (continuous_fst.prodMk (continuous_clampUnit.comp continuous_snd))
    fun _ => ⟨mem_univ _, clampUnit_mem _⟩

/-- The margins: zones of width `ζ` at the ends with slopes at least `μ` and separate feet, heights
at least `ν` from each end beyond them, and less than `ν` within `3 ε`. -/
structure Margins (η ε ζ μ ν : ℝ) : Prop where
  eps_pos : 0 < ε
  eps_lt : 3 * ε < ζ
  zeta_le : ζ ≤ 1 / 4
  zeta_lt : ζ < η
  mu_pos : 0 < μ
  nu_le : ν ≤ 1 / 2
  slope_bottom : ∀ w ∈ Icc (0 : ℝ) 1, ∀ i, ∀ s ∈ Icc (0 : ℝ) ζ,
    μ ≤ (derivWithin (α.arc w i) (Icc 0 1) s).2
  slope_top : ∀ w ∈ Icc (0 : ℝ) 1, ∀ i, ∀ s ∈ Icc (1 - ζ) 1,
    μ ≤ (derivWithin (α.arc w i) (Icc 0 1) s).2
  sep_bottom : ∀ w ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → ∀ s ∈ Icc (0 : ℝ) ζ, ∀ s' ∈ Icc (0 : ℝ) ζ,
    (α.arc w i s).1 ≠ (α.arc w j s').1
  sep_top : ∀ w ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → ∀ s ∈ Icc (1 - ζ) 1, ∀ s' ∈ Icc (1 - ζ) 1,
    (α.arc w i s).1 ≠ (α.arc w j s').1
  high : ∀ w ∈ Icc (0 : ℝ) 1, ∀ i, ∀ s ∈ Icc ζ 1, ν ≤ (α.arc w i s).2
  low : ∀ w ∈ Icc (0 : ℝ) 1, ∀ i, ∀ s ∈ Icc 0 (1 - ζ), (α.arc w i s).2 ≤ 1 - ν
  small : ∀ w ∈ Icc (0 : ℝ) 1, ∀ i, ∀ s ∈ Icc 0 (3 * ε), (α.arc w i s).2 < ν
  large : ∀ w ∈ Icc (0 : ℝ) 1, ∀ i, ∀ s ∈ Icc (1 - 3 * ε) 1, 1 - ν < (α.arc w i s).2

/-- **Every family has margins.** -/
theorem exists_margins {η : ℝ} (hη : 0 < η) : ∃ ε ζ μ ν : ℝ, α.Margins η ε ζ μ ν := by
  have hI : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- slopes
  obtain ⟨e₁, he₁, hslope⟩ := exists_uniform_radius (X := ℝ × ℝ) hI
    (P := fun x w => ∀ i, x.1 < (derivWithin (α.arc w i) (Icc 0 1) (clampUnit x.2)).2 ∧
      x.1 < (derivWithin (α.arc w i) (Icc 0 1) (clampUnit (1 - x.2))).2) (fun w hw => by
    refine eventually_all.2 fun i => (ContinuousAt.eventually_lt ?_ ?_ ?_).and
      (ContinuousAt.eventually_lt ?_ ?_ ?_)
    · exact (continuous_fst.comp continuous_fst).continuousAt
    · exact (continuous_snd.comp ((α.continuous_velocity_clamp i).comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))).continuousAt
    · simp [clampUnit_of_mem h0, α.height_deriv_zero_pos w i]
    · exact (continuous_fst.comp continuous_fst).continuousAt
    · exact (continuous_snd.comp ((α.continuous_velocity_clamp i).comp
        (continuous_snd.prodMk (continuous_const.sub (continuous_snd.comp continuous_fst))))).continuousAt
    · simp [clampUnit_of_mem h1, α.height_deriv_one_pos w i])
  -- feet
  obtain ⟨e₂, he₂, hsep⟩ := exists_uniform_radius (X := ℝ × ℝ) hI
    (P := fun x w => ∀ i j, i ≠ j →
      (α.arc w i (clampUnit x.1)).1 ≠ (α.arc w j (clampUnit x.2)).1 ∧
      (α.arc w i (clampUnit (1 - x.1))).1 ≠ (α.arc w j (clampUnit (1 - x.2))).1) (fun w hw => by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    have hc : ∀ (k : Fin n) {f : (ℝ × ℝ) × ℝ → ℝ}, Continuous f →
        Continuous fun q : (ℝ × ℝ) × ℝ => (α.arc q.2 k (clampUnit (f q))).1 := fun k f hf =>
      continuous_fst.comp ((α.continuous_arc_clamp k).comp (continuous_snd.prodMk hf))
    have hopen : ∀ {f g : (ℝ × ℝ) × ℝ → ℂ}, Continuous f → Continuous g →
        f ((0, 0), w) ≠ g ((0, 0), w) → ∀ᶠ q in 𝓝 (((0 : ℝ × ℝ)), w), f q ≠ g q :=
      fun hf hg h => (isOpen_ne_fun hf hg).mem_nhds h
    have hz : (α.arc w i 0).1 ≠ (α.arc w j 0).1 := fun h => hij
      (α.isArcMotion.injective w i j 0 h0 0 h0
        (Prod.ext h (by rw [α.height_zero, α.height_zero]))).1
    have ho : (α.arc w i 1).1 ≠ (α.arc w j 1).1 := fun h => hij
      (α.isArcMotion.injective w i j 1 h1 1 h1
        (Prod.ext h (by rw [α.height_one, α.height_one]))).1
    filter_upwards [hopen (hc i (continuous_fst.comp continuous_fst))
      (hc j (continuous_snd.comp continuous_fst)) (by simpa [clampUnit_of_mem h0] using hz),
      hopen (hc i (f := fun q => 1 - q.1.1) (by fun_prop))
        (hc j (f := fun q => 1 - q.1.2) (by fun_prop))
        (by simpa [clampUnit_of_mem h1] using ho)] with q hq hq' _
    exact ⟨hq, hq'⟩)
  set ζ : ℝ := min (min e₁ e₂) (min (η / 2) (1 / 4)) with hζ
  have hζpos : 0 < ζ := by positivity
  have hζ4 : ζ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hζη : ζ ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hζe₁ : ζ ≤ e₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hζe₂ : ζ ≤ e₂ := (min_le_left _ _).trans (min_le_right _ _)
  -- heights away from the ends
  obtain ⟨e₃, he₃, hhigh⟩ := exists_uniform_radius (X := ℝ) (hI.prod (isCompact_Icc (a := ζ) (b := 1)))
    (P := fun x p => ∀ i, x < (α.arc p.1 i (clampUnit p.2)).2 ∧
      (α.arc p.1 i (clampUnit (1 - p.2))).2 < 1 - x) (fun p hp => by
    have hp2 : p.2 ∈ Icc (0 : ℝ) 1 := ⟨hζpos.le.trans hp.2.1, hp.2.2⟩
    have hp2' : 1 - p.2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hp2.2], by linarith [hp2.1]⟩
    refine eventually_all.2 fun i => (ContinuousAt.eventually_lt ?_ ?_ ?_).and
      (ContinuousAt.eventually_lt ?_ ?_ ?_)
    · exact continuous_fst.continuousAt
    · exact (continuous_snd.comp ((α.continuous_arc_clamp i).comp continuous_snd)).continuousAt
    · rw [clampUnit_of_mem hp2]
      rcases hp.2.2.eq_or_lt with h | h
      · rw [h, α.height_one]; exact zero_lt_one
      · exact (α.isArcMotion.mem_openCylinder _ i _ ⟨hζpos.trans_le hp.2.1, h⟩).2.1
    · exact (continuous_snd.comp ((α.continuous_arc_clamp i).comp
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_const.sub (continuous_snd.comp continuous_snd))))).continuousAt
    · exact (continuous_const.sub continuous_fst).continuousAt
    · rw [clampUnit_of_mem hp2', sub_zero]
      rcases hp.2.2.eq_or_lt with h | h
      · rw [h, sub_self, α.height_zero]; exact zero_lt_one
      · exact (α.isArcMotion.mem_openCylinder _ i (1 - p.2)
          ⟨by linarith, by linarith [hζpos.trans_le hp.2.1]⟩).2.2)
  set ν : ℝ := min e₃ (1 / 2) with hν
  have hνpos : 0 < ν := by positivity
  -- heights at the ends
  obtain ⟨e₄, he₄, hsmall⟩ := exists_uniform_radius (X := ℝ) hI
    (P := fun x w => ∀ i, (α.arc w i (clampUnit x)).2 < ν ∧
      1 - ν < (α.arc w i (clampUnit (1 - x))).2) (fun w hw => by
    refine eventually_all.2 fun i => (ContinuousAt.eventually_lt ?_ ?_ ?_).and
      (ContinuousAt.eventually_lt ?_ ?_ ?_)
    · exact (continuous_snd.comp ((α.continuous_arc_clamp i).comp
        (continuous_snd.prodMk continuous_fst))).continuousAt
    · exact continuousAt_const
    · simpa [clampUnit_of_mem h0, α.height_zero] using hνpos
    · exact continuousAt_const
    · exact (continuous_snd.comp ((α.continuous_arc_clamp i).comp
        (continuous_snd.prodMk (continuous_const.sub continuous_fst)))).continuousAt
    · simpa [clampUnit_of_mem h1, α.height_one] using hνpos)
  refine ⟨min (e₄ / 3) (ζ / 4), ζ, e₁, ν, ⟨by positivity, ?_, hζ4, by linarith, he₁,
    min_le_right _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · linarith [min_le_right (e₄ / 3) (ζ / 4)]
  · intro w hw i s hs
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
    have := (hslope (e₁, s) (norm_prod_le_iff.2 ⟨by rw [Real.norm_eq_abs, abs_of_pos he₁],
      by rw [Real.norm_eq_abs, abs_of_nonneg hs.1]; exact hs.2.trans hζe₁⟩) w hw i).1
    rw [clampUnit_of_mem hsI] at this
    exact this.le
  · intro w hw i s hs
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    have := (hslope (e₁, 1 - s) (norm_prod_le_iff.2 ⟨by rw [Real.norm_eq_abs, abs_of_pos he₁],
      by rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2] : 0 ≤ 1 - s)]
         linarith [hs.1]⟩) w hw i).2
    rw [sub_sub_cancel, clampUnit_of_mem hsI] at this
    exact this.le
  · intro w hw i j hij s hs s' hs'
    have := (hsep (s, s') (norm_prod_le_iff.2
      ⟨by rw [Real.norm_eq_abs, abs_of_nonneg hs.1]; exact hs.2.trans hζe₂,
       by rw [Real.norm_eq_abs, abs_of_nonneg hs'.1]; exact hs'.2.trans hζe₂⟩) w hw i j hij).1
    rwa [clampUnit_of_mem ⟨hs.1, by linarith [hs.2]⟩,
      clampUnit_of_mem ⟨hs'.1, by linarith [hs'.2]⟩] at this
  · intro w hw i j hij s hs s' hs'
    have := (hsep (1 - s, 1 - s') (norm_prod_le_iff.2
      ⟨by rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2] : 0 ≤ 1 - s)]; linarith [hs.1],
       by rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hs'.2] : 0 ≤ 1 - s')]
          linarith [hs'.1]⟩) w hw i j hij).2
    rwa [sub_sub_cancel, sub_sub_cancel, clampUnit_of_mem ⟨by linarith [hs.1], hs.2⟩,
      clampUnit_of_mem ⟨by linarith [hs'.1], hs'.2⟩] at this
  · intro w hw i s hs
    have := (hhigh ν (by rw [Real.norm_eq_abs, abs_of_pos hνpos]; exact min_le_left _ _) (w, s)
      ⟨hw, hs⟩ i).1
    rw [clampUnit_of_mem ⟨by linarith [hs.1], hs.2⟩] at this
    exact this.le
  · intro w hw i s hs
    have := (hhigh ν (by rw [Real.norm_eq_abs, abs_of_pos hνpos]; exact min_le_left _ _) (w, 1 - s)
      ⟨hw, ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩ i).2
    rw [sub_sub_cancel, clampUnit_of_mem ⟨hs.1, by linarith [hs.2]⟩] at this
    exact this.le
  · intro w hw i s hs
    have hb : min (e₄ / 3) (ζ / 4) ≤ e₄ / 3 := min_le_left _ _
    have hb' : min (e₄ / 3) (ζ / 4) ≤ ζ / 4 := min_le_right _ _
    have := (hsmall s (by rw [Real.norm_eq_abs, abs_of_nonneg hs.1]; linarith [hs.2]) w hw i).1
    rwa [clampUnit_of_mem ⟨hs.1, by linarith [hs.2]⟩] at this
  · intro w hw i s hs
    have hb : min (e₄ / 3) (ζ / 4) ≤ e₄ / 3 := min_le_left _ _
    have hb' : min (e₄ / 3) (ζ / 4) ≤ ζ / 4 := min_le_right _ _
    have := (hsmall (1 - s) (by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2] : 0 ≤ 1 - s)]
      linarith [hs.1]) w hw i).2
    rwa [sub_sub_cancel, clampUnit_of_mem ⟨by linarith [hs.1], hs.2⟩] at this

end ArcFamily

end Knot
