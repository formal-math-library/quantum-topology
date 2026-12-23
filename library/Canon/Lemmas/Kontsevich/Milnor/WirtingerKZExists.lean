/-
Existence of solutions of the Wirtinger–KZ system of the picture of a Morse string link and of
its cut-off pictures, and convergence of the cut-off solutions.
-/
import Canon.Lemmas.Kontsevich.Milnor.WirtingerKZBound
import Canon.Lemmas.Kontsevich.Milnor.EndWeight

/-!
# Existence of the solutions of the Wirtinger–KZ system

For the picture `M` of a Morse string link whose forms are bounded by the weights of the edges
(`StringPicture.HasFormBound`), the picture `M.trunc η` cut off at the distance `η` from the ends
of the edges is tame (`StringPicture.IsTame`) with respect to the end weight of `M`, with
constants that do not depend on `η ≥ 0`.  Hence the fixed points `kzSol` of the integral
operators of `M` and of the pictures `M.trunc η` solve their Wirtinger–KZ systems, and their
right-hand sides are dominated by one integrable function.  By dominated convergence and
induction on the length of the word, the solutions of the cut-off pictures converge to the
solution of `M` when `η` tends to zero.

## Main statements

* `StringPicture.IsMorseLike.isTame_trunc`: the cut-off pictures are tame.
* `StringPicture.IsMorseLike.tendsto_kzSol_trunc_of_not_alive`,
  `StringPicture.IsMorseLike.tendsto_kzSol_trunc_lo`: the convergence of the cut-off solutions.
* `StringPicture.exists_wirtingerKZ`: existence of a solution of the Wirtinger–KZ system of the
  picture and of solutions for the cut-off pictures whose values at the bottom ends of the
  strings converge to those of the former.
-/

open MeasureTheory Set Filter Topology

open scoped Interval

noncomputable section

namespace Kontsevich

namespace Milnor

variable {m : ℕ}

/-- The integral of a function does not change when the two ends of the interval move across
intervals on which the function vanishes. -/
theorem integral_eq_of_eq_zero {g : ℝ → ℂ} (hg : ∀ x y, IntervalIntegrable g volume x y)
    {a a' b b' : ℝ} (ha : ∀ s ∈ Ι a a', g s = 0) (hb : ∀ s ∈ Ι b b', g s = 0) :
    ∫ s in a'..b', g s = ∫ s in a..b, g s := by
  have h1 : ∫ s in a'..a, g s = 0 :=
    intervalIntegral.integral_zero_ae (Eventually.of_forall fun s hs => ha s (by rwa [uIoc_comm]))
  have h2 : ∫ s in b..b', g s = 0 := intervalIntegral.integral_zero_ae (Eventually.of_forall hb)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg a' a) (hg a b'),
    ← intervalIntegral.integral_add_adjacent_intervals (hg a b) (hg b b'), h1, h2, zero_add,
    add_zero]

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_forall_le {c : ℕ} (d : Fin c → ℝ) (hd : ∀ e, 0 < d e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e, δ ≤ d e := by
  classical
  have hne : (insert 1 (Finset.univ.image d)).Nonempty := Finset.insert_nonempty _ _
  refine ⟨(insert 1 (Finset.univ.image d)).min' hne, ?_, fun e => ?_⟩
  · rw [Finset.lt_min'_iff]
    intro y hy
    rw [Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | ⟨e, -, rfl⟩
    exacts [one_pos, hd e]
  · exact Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ e)))

/-- The commutators of two families of series without constant term converge if the
coefficients of the shorter words do. -/
theorem tendsto_wordBracket {ι : Type*} {l : Filter ι} {x y : ι → List (Fin m) → ℂ}
    {x₀ y₀ : List (Fin m) → ℂ} (hx : ∀ i, x i [] = 0) (hy : ∀ i, y i [] = 0) (hx₀ : x₀ [] = 0)
    (hy₀ : y₀ [] = 0) {w : List (Fin m)}
    (h : ∀ u : List (Fin m), u.length < w.length →
      Tendsto (fun i => x i u) l (𝓝 (x₀ u)) ∧ Tendsto (fun i => y i u) l (𝓝 (y₀ u))) :
    Tendsto (fun i => wordBracket (x i) (y i) w) l (𝓝 (wordBracket x₀ y₀ w)) := by
  simp only [wordBracket_eq_sum_Ioo (hx _) (hy _), wordBracket_eq_sum_Ioo hx₀ hy₀]
  refine tendsto_finsetSum _ fun i hi => ?_
  obtain ⟨⟨-, h1⟩, -, h2⟩ := length_take_drop_of_mem_Ioo hi
  exact ((h _ h1).1.mul (h _ h2).2).sub ((h _ h1).2.mul (h _ h2).1)

namespace StringPicture

open Invariance

variable {M : StringPicture m} {h : ℝ} {p : Fin m → ℂ}

/-! ### The cut-off pictures -/

/-- Cutting off nothing does not change the picture. -/
theorem trunc_zero (M : StringPicture m) : M.trunc 0 = M := by
  obtain ⟨⟨c, up, lo, hi, pos⟩, strand⟩ := M
  simp [trunc]

/-- The heights of an edge of a cut-off picture. -/
theorem alive_trunc_iff (M : StringPicture m) (η : ℝ) (e : Fin M.c) (s : ℝ) :
    (M.trunc η).Alive e s ↔ M.lo e + η < s ∧ s < M.hi e - η :=
  Iff.rfl

/-- A height of an edge of a cut-off picture is a height of the edge. -/
theorem alive_of_alive_trunc {η : ℝ} (hη : 0 ≤ η) {e : Fin M.c} {s : ℝ}
    (hs : (M.trunc η).Alive e s) : M.Alive e s := by
  rw [alive_trunc_iff] at hs
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- The level of a critical point of a cut-off picture. -/
theorem tipLevel_trunc (M : StringPicture m) (η : ℝ) (e : Fin M.c) :
    (M.trunc η).tipLevel e = if M.up e then M.hi e - η else M.lo e + η :=
  rfl

/-- The start of an edge of a cut-off picture. -/
theorem startLevel_trunc (M : StringPicture m) (η : ℝ) (e : Fin M.c) :
    (M.trunc η).startLevel e = if M.up e then M.lo e + η else M.hi e - η :=
  rfl

/-- The heights between the lower end of an edge and the lower end of the cut-off edge are not
heights of the cut-off edge. -/
theorem not_alive_trunc_of_mem_uIoc_lo {η : ℝ} (hη : 0 ≤ η) {e : Fin M.c} {s : ℝ}
    (hs : s ∈ Ι (M.lo e) (M.lo e + η)) : ¬ (M.trunc η).Alive e s := by
  rw [uIoc_of_le (by linarith)] at hs
  rw [alive_trunc_iff]
  exact fun h' => not_lt.2 hs.2 h'.1

/-- The heights between the upper end of an edge and the upper end of the cut-off edge are not
heights of the cut-off edge. -/
theorem not_alive_trunc_of_mem_uIoc_hi {η : ℝ} (hη : 0 ≤ η) {e : Fin M.c} {s : ℝ}
    (hs : s ∈ Ι (M.hi e) (M.hi e - η)) : ¬ (M.trunc η).Alive e s := by
  rw [uIoc_of_ge (by linarith)] at hs
  rw [alive_trunc_iff]
  exact fun h' => not_lt.2 h'.2.le hs.1

/-- The heights between the start of an edge and the start of the cut-off edge are not heights
of the cut-off edge. -/
theorem not_alive_trunc_of_mem_uIoc_startLevel {η : ℝ} (hη : 0 ≤ η) {e : Fin M.c} {s : ℝ}
    (hs : s ∈ Ι (M.startLevel e) ((M.trunc η).startLevel e)) : ¬ (M.trunc η).Alive e s := by
  rw [startLevel_trunc] at hs
  unfold startLevel at hs
  split_ifs at hs
  · exact not_alive_trunc_of_mem_uIoc_lo hη hs
  · exact not_alive_trunc_of_mem_uIoc_hi hη hs

/-- The heights between the level of a critical point and its level in the cut-off picture are
not heights of the cut-off edge. -/
theorem not_alive_trunc_of_mem_uIoc_tipLevel {η : ℝ} (hη : 0 ≤ η) {e : Fin M.c} {s : ℝ}
    (hs : s ∈ Ι (M.tipLevel e) ((M.trunc η).tipLevel e)) : ¬ (M.trunc η).Alive e s := by
  rw [tipLevel_trunc] at hs
  unfold tipLevel Picture.tipLevel at hs
  split_ifs at hs
  · exact not_alive_trunc_of_mem_uIoc_hi hη hs
  · exact not_alive_trunc_of_mem_uIoc_lo hη hs

/-- The edge after the edge after an edge is not that edge. -/
theorem IsTip.ne_next_next {e : Fin M.c} (he : M.IsTip e) :
    ¬ (M.IsTip (M.next e) ∧ e = M.next (M.next e)) := by
  rintro ⟨h1, h2⟩
  have h3 := congrArg Fin.val h2
  rw [h1.val_next, he.val_next] at h3
  omega

/-- The picture of a Morse string link with bounded forms, cut off at the distance `η ≥ 0` from
the ends of its edges, is tame with respect to the end weight of the picture, with constants
that do not depend on `η`. -/
theorem IsMorseLike.isTame_trunc (hM : M.IsMorseLike h p) {C : ℝ} (hC : M.HasFormBound C)
    {η : ℝ} (hη : 0 ≤ η) (hη' : ∀ e, 2 * η ≤ M.hi e - M.lo e) :
    (M.trunc η).IsTame M.endWeight (max C 0 * (2 * Real.sqrt h + 2)) (8 * M.c) h := by
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hCle : C ≤ max C 0 := le_max_left _ _
  have hbox := hM.lo_nonneg_and_hi_le
  have hsq := Real.sqrt_nonneg h
  have hstart : ∀ e : Fin M.c, M.IsTip e →
      (M.trunc η).startLevel (M.next e) = (M.trunc η).tipLevel e := by
    intro e he
    have h1 := hM.up_next e he
    have h2 := hM.hi_next e he
    have h3 := hM.lo_next e he
    rw [startLevel_trunc, tipLevel_trunc, h1]
    cases hu : M.up e
    · simp [h3 hu]
    · simp [h2 hu]
  have hlohi : ∀ e : Fin M.c, M.lo e + η ≤ M.hi e - η := fun e => by linarith [hη' e]
  have hlen : ∀ e : Fin M.c, M.hi e - η - (M.lo e + η) ≤ h := fun e => by
    linarith [(hbox e).1, (hbox e).2]
  have hedge : ∀ (e f : Fin M.c) (s : ℝ), M.Alive e s → M.Alive f s →
      C * (M.edgeWeight e s + M.edgeWeight f s) ≤ max C 0 * (2 * M.endWeight s) := by
    intro e f s hes hfs
    have hwe := M.edgeWeight_le_endWeight hes
    have hwf := M.edgeWeight_le_endWeight hfs
    have hwe0 := M.edgeWeight_nonneg e s
    have hwf0 := M.edgeWeight_nonneg f s
    exact (mul_le_mul_of_nonneg_right hCle (add_nonneg hwe0 hwf0)).trans
      (mul_le_mul_of_nonneg_left (by linarith) hC0)
  have hform : ∀ (e f : Fin M.c) (s : ℝ), e ≠ f → (M.trunc η).Alive e s →
      (M.trunc η).Alive f s → ¬ (M.IsTip e ∧ f = M.next e) → ¬ (M.IsTip f ∧ e = M.next f) →
      ‖M.form (e, f) s‖ ≤ max C 0 * (2 * Real.sqrt h + 2) * M.endWeight s := by
    intro e f s hef hes hfs h1 h2
    have hes' := alive_of_alive_trunc hη hes
    have hfs' := alive_of_alive_trunc hη hfs
    have hb := hC e f s hef hes' hfs'
    rw [if_neg h1, if_neg h2, add_zero, add_zero] at hb
    have hW := M.endWeight_nonneg s
    have h3 := hedge e f s hes' hfs'
    nlinarith [mul_nonneg hC0 hW, mul_nonneg (mul_nonneg hC0 hW) hsq]
  have htip : ∀ (e : Fin M.c) (s : ℝ), M.IsTip e → (M.trunc η).Alive e s →
      (M.trunc η).Alive (M.next e) s →
      ‖M.form (e, M.next e) s‖ * Real.sqrt |s - (M.trunc η).tipLevel e| ≤
        max C 0 * (2 * Real.sqrt h + 2) * M.endWeight s := by
    intro e s he hes hfs
    have hes' := alive_of_alive_trunc hη hes
    have hfs' := alive_of_alive_trunc hη hfs
    have hb := hC e (M.next e) s he.next_ne.symm hes' hfs'
    rw [if_pos ⟨he, rfl⟩, if_neg he.ne_next_next, add_zero] at hb
    have hW := M.endWeight_nonneg s
    have htw := M.inv_sqrt_abs_sub_tipLevel_le e s
    -- the distances to the critical level and to the cut-off critical level
    have hab : |s - (M.trunc η).tipLevel e| ≤ |s - M.tipLevel e| ∧
        |s - (M.trunc η).tipLevel e| ≤ h := by
      rw [alive_trunc_iff] at hes
      rw [tipLevel_trunc]
      unfold tipLevel Picture.tipLevel
      split_ifs
      · rw [abs_sub_comm, abs_of_nonneg (by linarith [hes.2]), abs_sub_comm s,
          abs_of_nonneg (by linarith [hes.2])]
        exact ⟨by linarith, by linarith [(hbox e).1, (hbox e).2, hes.1]⟩
      · rw [abs_of_nonneg (by linarith [hes.1]), abs_of_nonneg (by linarith [hes.1])]
        exact ⟨by linarith, by linarith [(hbox e).1, (hbox e).2, hes.2]⟩
    have ha0 : 0 ≤ |s - M.tipLevel e| := abs_nonneg _
    have h1 : Real.sqrt |s - (M.trunc η).tipLevel e| ≤ Real.sqrt |s - M.tipLevel e| :=
      Real.sqrt_le_sqrt hab.1
    have h2 : Real.sqrt |s - (M.trunc η).tipLevel e| ≤ Real.sqrt h := Real.sqrt_le_sqrt hab.2
    have h3 : max C 0 / |s - M.tipLevel e| * Real.sqrt |s - (M.trunc η).tipLevel e| ≤
        max C 0 * M.endWeight s := by
      calc max C 0 / |s - M.tipLevel e| * Real.sqrt |s - (M.trunc η).tipLevel e|
          ≤ max C 0 / |s - M.tipLevel e| * Real.sqrt |s - M.tipLevel e| :=
            mul_le_mul_of_nonneg_left h1 (div_nonneg hC0 ha0)
        _ = max C 0 * (Real.sqrt |s - M.tipLevel e|)⁻¹ := by
            rw [div_mul_eq_mul_div, mul_div_assoc, Real.sqrt_div_self]
        _ ≤ max C 0 * M.endWeight s := mul_le_mul_of_nonneg_left htw hC0
    have h4 : C / |s - M.tipLevel e| ≤ max C 0 / |s - M.tipLevel e| :=
      div_le_div_of_nonneg_right hCle ha0
    have h5 : ‖M.form (e, M.next e) s‖ ≤
        max C 0 * (2 * M.endWeight s) + max C 0 / |s - M.tipLevel e| := by
      have := hedge e (M.next e) s hes' hfs'
      linarith
    calc ‖M.form (e, M.next e) s‖ * Real.sqrt |s - (M.trunc η).tipLevel e|
        ≤ (max C 0 * (2 * M.endWeight s) + max C 0 / |s - M.tipLevel e|) *
            Real.sqrt |s - (M.trunc η).tipLevel e| :=
          mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _)
      _ = max C 0 * (2 * M.endWeight s) * Real.sqrt |s - (M.trunc η).tipLevel e| +
            max C 0 / |s - M.tipLevel e| * Real.sqrt |s - (M.trunc η).tipLevel e| := by ring
      _ ≤ max C 0 * (2 * M.endWeight s) * Real.sqrt h + max C 0 * M.endWeight s :=
          add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity)) h3
      _ ≤ max C 0 * (2 * Real.sqrt h + 2) * M.endWeight s := by
          nlinarith [mul_nonneg hC0 hW]
  exact
    { strand_mono := hM.strand_mono
      first_down := fun e he => (hM.first e he).1
      start_next := hstart
      lo_le_hi := hlohi
      length_le := hlen
      weight_nonneg := M.endWeight_nonneg
      intervalIntegrable_weight := M.intervalIntegrable_endWeight
      integral_weight_le := M.abs_integral_endWeight_le
      const_nonneg := by positivity
      continuousOn_form := fun e f hef => (hM.continuousOn_form hef).mono fun t ht =>
        ⟨alive_of_alive_trunc hη ht.1, alive_of_alive_trunc hη ht.2⟩
      norm_form_le := hform
      norm_form_tip_le := htip }

/-! ### Convergence of the cut-off solutions -/

/-- A height of an edge is a height of the cut-off edge when the cut-off is small, and the other
heights never are. -/
theorem eventually_alive_trunc_iff (M : StringPicture m) (s : ℝ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ f : Fin M.c, ((M.trunc η).Alive f s ↔ M.Alive f s) := by
  refine eventually_all.2 fun f => ?_
  by_cases hf : M.Alive f s
  · have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < s - M.lo f :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (sub_pos.2 hf.1))
    have h2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < M.hi f - s :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (sub_pos.2 hf.2))
    filter_upwards [h1, h2] with η h1 h2
    exact iff_of_true ((alive_trunc_iff M η f s).2 ⟨by linarith, by linarith⟩) hf
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact iff_of_false (fun h' => hf (alive_of_alive_trunc (le_of_lt hη) h')) hf

/-- The right-hand sides of the cut-off systems at the cut-off solutions converge at every
height, on a word for whose proper cuts the cut-off solutions converge. -/
theorem tendsto_solRate_trunc (M : StringPicture m) {w : List (Fin m)}
    (hcut : ∀ u : List (Fin m), u.length < w.length → ∀ (e : Fin M.c) (s : ℝ),
      Tendsto (fun η => (M.trunc η).kzSol e s u) (𝓝[>] 0) (𝓝 (M.kzSol e s u)))
    (e : Fin M.c) (s : ℝ) :
    Tendsto (fun η => (M.trunc η).solRate (M.trunc η).kzSol e s w) (𝓝[>] 0)
      (𝓝 (M.solRate M.kzSol e s w)) := by
  classical
  have hG : Tendsto (fun η : ℝ => if M.Alive e s then (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∑ f : Fin M.c, (if f ≠ e ∧ M.Alive f s then M.dir f * M.form (e, f) s *
        wordBracket ((M.trunc η).kzSol e s) ((M.trunc η).kzSol f s) w else 0) else 0)
      (𝓝[>] 0) (𝓝 (M.solRate M.kzSol e s w)) := by
    unfold solRate kzRate
    by_cases he : M.Alive e s
    · simp only [if_pos he]
      refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun f _ => ?_)
      by_cases hf : f ≠ e ∧ M.Alive f s
      · simp only [if_pos hf]
        exact tendsto_const_nhds.mul (tendsto_wordBracket (fun _ => kzSol_nil _ _)
          (fun _ => kzSol_nil _ _) (kzSol_nil _ _) (kzSol_nil _ _)
          fun u hu => ⟨hcut u hu e s, hcut u hu f s⟩)
      · simp only [if_neg hf]
        exact tendsto_const_nhds
    · simp only [if_neg he]
      exact tendsto_const_nhds
  refine hG.congr' ?_
  filter_upwards [eventually_alive_trunc_iff M s] with η hη
  have h1 : ∀ f : Fin M.c, (f ≠ e ∧ (M.trunc η).Alive f s) ↔ (f ≠ e ∧ M.Alive f s) :=
    fun f => and_congr_right fun _ => hη f
  exact (if_congr (hη e) (congrArg _ (Finset.sum_congr rfl fun f _ => if_congr (h1 f) rfl rfl))
    rfl).symm

namespace IsMorseLike

section

variable (hM : M.IsMorseLike h p) {C : ℝ} (hC : M.HasFormBound C) {η₀ : ℝ} (hη₀ : 0 < η₀)
  (hη₀' : ∀ e, 2 * η₀ ≤ M.hi e - M.lo e)
include hM hC hη₀ hη₀'

/-- The integrals of the right-hand sides of the cut-off systems at the cut-off solutions
converge, on a word for whose proper cuts the cut-off solutions converge: dominated
convergence. -/
theorem tendsto_integral_solRate_trunc {w : List (Fin m)}
    (hcut : ∀ u : List (Fin m), u.length < w.length → ∀ (e : Fin M.c) (s : ℝ),
      Tendsto (fun η => (M.trunc η).kzSol e s u) (𝓝[>] 0) (𝓝 (M.kzSol e s u)))
    (e : Fin M.c) (a b : ℝ) :
    Tendsto (fun η => ∫ s in a..b, (M.trunc η).solRate (M.trunc η).kzSol e s w) (𝓝[>] 0)
      (𝓝 (∫ s in a..b, M.solRate M.kzSol e s w)) := by
  have hmem : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo 0 η₀ := Ioo_mem_nhdsGT hη₀
  have htame : ∀ η ∈ Ioo 0 η₀, (M.trunc η).IsTame M.endWeight
      (max C 0 * (2 * Real.sqrt h + 2)) (8 * M.c) h := fun η hη =>
    hM.isTame_trunc hC hη.1.le fun e => by linarith [hη.2, hη₀' e]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun s => rateConst M.c (max C 0 * (2 * Real.sqrt h + 2))
      (solConst M.c (max C 0 * (2 * Real.sqrt h + 2)) (8 * M.c) h w.length) w.length *
        M.endWeight s) ?_ ?_ ?_ ?_
  · filter_upwards [hmem] with η hη
    exact ((htame η hη).measurable_solRate_apply (fun e t w => kzStep_kzSol e t w)
      e w).aestronglyMeasurable
  · filter_upwards [hmem] with η hη
    exact Eventually.of_forall fun s _ =>
      (htame η hη).norm_solRate_le (fun e t w => kzStep_kzSol e t w) e s w
  · exact (M.intervalIntegrable_endWeight a b).const_mul _
  · exact Eventually.of_forall fun s _ => tendsto_solRate_trunc M hcut e s

/-- The cut-off solutions converge to the solution of the picture, at heights that may move
with the cut-off across heights that are not heights of the cut-off edge. -/
theorem tendsto_kzSol_trunc_of_not_alive : ∀ (n : ℕ) (w : List (Fin m)), w.length = n →
    ∀ (e : Fin M.c) (τ : ℝ → ℝ) (t : ℝ),
      (∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ s ∈ Ι t (τ η), ¬ (M.trunc η).Alive e s) →
      Tendsto (fun η => (M.trunc η).kzSol e (τ η) w) (𝓝[>] 0) (𝓝 (M.kzSol e t w)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw e τ t hτ
    have hmem : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo 0 η₀ := Ioo_mem_nhdsGT hη₀
    have htame : ∀ η ∈ Ioo 0 η₀, (M.trunc η).IsTame M.endWeight
        (max C 0 * (2 * Real.sqrt h + 2)) (8 * M.c) h := fun η hη =>
      hM.isTame_trunc hC hη.1.le fun e => by linarith [hη.2, hη₀' e]
    have hcut : ∀ u : List (Fin m), u.length < w.length → ∀ (e : Fin M.c) (s : ℝ),
        Tendsto (fun η => (M.trunc η).kzSol e s u) (𝓝[>] 0) (𝓝 (M.kzSol e s u)) :=
      fun u hu e s => ih u.length (hw ▸ hu) u rfl e (fun _ => s) s
        (Eventually.of_forall fun η s' hs' => by simp at hs')
    have hDC := hM.tendsto_integral_solRate_trunc hC hη₀ hη₀' hcut
    have hlim : Tendsto (fun η => wordGen (M.strand e) w
        + (∑ e' ∈ M.before e, ∫ s in M.startLevel e'..M.tipLevel e',
            (M.trunc η).solRate (M.trunc η).kzSol e' s w)
        + ∫ s in M.startLevel e..t, (M.trunc η).solRate (M.trunc η).kzSol e s w) (𝓝[>] 0)
        (𝓝 (M.kzSol e t w)) := by
      rw [← kzStep_kzSol (N := M) e t w]
      exact (tendsto_const_nhds.add (tendsto_finsetSum _ fun e' _ => hDC e' _ _)).add
        (hDC e _ _)
    refine hlim.congr' ?_
    filter_upwards [hmem, hτ] with η hη hτη
    have hint := fun e' => (htame η hη).intervalIntegrable_solRate
      (fun e t w => kzStep_kzSol e t w) e' w
    rw [← kzStep_kzSol (N := M.trunc η) e (τ η) w]
    change _ = wordGen (M.strand e) w
        + (∑ e' ∈ M.before e, ∫ s in (M.trunc η).startLevel e'..(M.trunc η).tipLevel e',
            (M.trunc η).solRate (M.trunc η).kzSol e' s w)
        + ∫ s in (M.trunc η).startLevel e..τ η, (M.trunc η).solRate (M.trunc η).kzSol e s w
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun e' _ => ?_
      exact (integral_eq_of_eq_zero (hint e')
        (fun s hs => if_neg (not_alive_trunc_of_mem_uIoc_startLevel hη.1.le hs))
        (fun s hs => if_neg (not_alive_trunc_of_mem_uIoc_tipLevel hη.1.le hs))).symm
    · exact (integral_eq_of_eq_zero (hint e)
        (fun s hs => if_neg (not_alive_trunc_of_mem_uIoc_startLevel hη.1.le hs))
        (fun s hs => if_neg (hτη s hs))).symm

/-- The values of the cut-off solutions at the lower ends of the cut-off edges converge to the
value of the solution of the picture at the lower end of the edge. -/
theorem tendsto_kzSol_trunc_lo (e : Fin M.c) (w : List (Fin m)) :
    Tendsto (fun η => (M.trunc η).kzSol e (M.lo e + η) w) (𝓝[>] 0)
      (𝓝 (M.kzSol e (M.lo e) w)) := by
  refine hM.tendsto_kzSol_trunc_of_not_alive hC hη₀ hη₀' w.length w rfl e
    (fun η => M.lo e + η) (M.lo e) ?_
  filter_upwards [self_mem_nhdsWithin] with η hη s hs
  exact not_alive_trunc_of_mem_uIoc_lo (le_of_lt hη) hs

end

end IsMorseLike

/-- **Existence of the solutions of the Wirtinger–KZ system.**  The Wirtinger–KZ system of the
picture of a Morse string link with bounded forms has a solution, and so have the systems of
the pictures cut off at small distances `η` from the ends of the edges, in such a way that the
values of the cut-off solutions at the bottom ends of the strings converge, when `η` tends to
zero, to the values of the solution of the picture. -/
theorem exists_wirtingerKZ (hM : M.IsMorseLike h p) {C : ℝ} (hC : M.HasFormBound C) :
    ∃ (Θ : Fin M.c → ℝ → List (Fin m) → ℂ) (Θc : ℝ → Fin M.c → ℝ → List (Fin m) → ℂ)
      (η₀ : ℝ), 0 < η₀ ∧ M.IsWirtingerKZ Θ ∧
      (∀ η ∈ Ioo 0 η₀, (M.trunc η).IsWirtingerKZ (Θc η)) ∧
      ∀ e, ¬ M.IsTip e → ∀ w,
        Tendsto (fun η => Θc η e (M.lo e + η) w) (𝓝[>] 0) (𝓝 (Θ e (M.lo e) w)) := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_forall_le (fun e => M.hi e - M.lo e)
    fun e => sub_pos.2 (hM.lo_lt_hi e)
  have hη₀' : ∀ e, 2 * (δ / 2) ≤ M.hi e - M.lo e := fun e => by linarith [hδ' e]
  have h0 : M.IsTame M.endWeight (max C 0 * (2 * Real.sqrt h + 2)) (8 * M.c) h := by
    have h1 := hM.isTame_trunc hC (le_refl 0) fun e => by linarith [hδ' e]
    rwa [trunc_zero] at h1
  exact ⟨M.kzSol, fun η => (M.trunc η).kzSol, δ / 2, by positivity,
    h0.isWirtingerKZ fun e t w => kzStep_kzSol e t w,
    fun η hη => (hM.isTame_trunc hC hη.1.le fun e => by linarith [hη.2, hδ' e]).isWirtingerKZ
      fun e t w => kzStep_kzSol e t w,
    fun e _ w => hM.tendsto_kzSol_trunc_lo hC (by positivity) hη₀' e w⟩

end StringPicture

end Milnor

end Kontsevich

end
