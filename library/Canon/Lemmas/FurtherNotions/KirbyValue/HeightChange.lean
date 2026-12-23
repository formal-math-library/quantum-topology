/-
Changes of the heights of a ribbon diagram which rescale the heights near its bottom and its top.
-/
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.RibbonGraph.Deformation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Changes of heights

A ribbon diagram is deformed by every increasing change of heights which fixes the heights `0`
and `1`.  There is a smooth family of such changes which rescale the heights near the bottom and
near the top by all factors up to a given bound.

## Main results

* `FurtherNotions.KirbyValue.isDeformableTo_mapHeight`: a change of heights deforms a diagram.
* `FurtherNotions.KirbyValue.exists_rescaling`: the family of changes of heights.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherNotions.KirbyValue

/-- There is a smooth increasing step from `0` to `1` whose slope is nearly at most `1`. -/
theorem exists_flat_step {δ : ℝ} (hδ : 0 < δ) : ∃ (q : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ ContDiff ℝ ∞ q ∧
    (∀ y, 0 ≤ deriv q y ∧ deriv q y ≤ 1 + δ) ∧ (∀ y ≤ ε, q y = 0) ∧ ∀ y, 1 - ε ≤ y → q y = 1 := by
  set ε := δ / (8 * (1 + δ)) with hεdef
  have hε : 0 < ε := by positivity
  have hε4 : 4 * ε * (1 + δ) = δ / 2 := by
    rw [hεdef]
    field_simp
    ring
  have hε1 : 8 * ε < 1 := by nlinarith
  set b : ℝ → ℝ := fun x => smoothStep ε (2 * ε) x * smoothStep ε (2 * ε) (1 - x) with hb
  have hbc : ContDiff ℝ ∞ b := (contDiff_smoothStep _ _).mul
    ((contDiff_smoothStep _ _).comp (contDiff_const.sub contDiff_id))
  have hb0 : ∀ x, 0 ≤ b x := fun x => mul_nonneg (smoothStep_nonneg _ _ _) (smoothStep_nonneg _ _ _)
  have hb1 : ∀ x, b x ≤ 1 := fun x =>
    mul_le_one₀ (smoothStep_le_one _ _ _) (smoothStep_nonneg _ _ _) (smoothStep_le_one _ _ _)
  have hbi : ∀ x y, IntervalIntegrable b MeasureTheory.volume x y := fun x y =>
    hbc.continuous.intervalIntegrable x y
  set B := ∫ x in (0 : ℝ)..1, b x with hB
  have hB1 : 1 - 4 * ε ≤ B := by
    have h1 : ∫ x in (2 * ε)..(1 - 2 * ε), b x = 1 - 4 * ε := by
      rw [intervalIntegral.integral_congr (g := fun _ => 1), intervalIntegral.integral_const]
      · simp
        ring
      · intro x hx
        rw [uIcc_of_le (by linarith)] at hx
        simp only [hb]
        rw [smoothStep_of_ge (by linarith) hx.1,
          smoothStep_of_ge (by linarith) (by linarith [hx.2]), mul_one]
    rw [← h1]
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall hb0) (hbi _ _)
  have hBpos : 0 < B := by linarith
  have hd : ∀ y, HasDerivAt (fun y => (∫ x in (0 : ℝ)..y, b x) / B) (b y / B) y := fun y =>
    (intervalIntegral.integral_hasDerivAt_right (hbi _ _)
      hbc.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      hbc.continuous.continuousAt).div_const B
  refine ⟨fun y => (∫ x in (0 : ℝ)..y, b x) / B, ε, hε, ?_, fun y => ?_, fun y hy => ?_,
    fun y hy => ?_⟩
  · refine contDiff_infty_iff_deriv.2 ⟨fun y => (hd y).differentiableAt, ?_⟩
    rw [show deriv (fun y => (∫ x in (0 : ℝ)..y, b x) / B) = fun y => b y / B from
      funext fun y => (hd y).deriv]
    exact hbc.div_const B
  · rw [(hd y).deriv]
    refine ⟨div_nonneg (hb0 y) hBpos.le, (div_le_iff₀ hBpos).2 ((hb1 y).trans ?_)⟩
    nlinarith
  · have h : ∫ x in (0 : ℝ)..y, b x = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
      intro x hx
      have hx' : x ≤ ε := (le_sup_iff.1 hx.2).elim (fun h => h.trans hε.le) fun h => h.trans hy
      exact mul_eq_zero_of_left (smoothStep_of_le (by linarith) hx') _
    beta_reduce
    rw [h, zero_div]
  · have h : ∫ x in (1 : ℝ)..y, b x = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
      intro x hx
      have hx' : 1 - ε ≤ x := (inf_le_iff.1 hx.1).elim (fun h => by linarith) fun h => hy.trans h
      exact mul_eq_zero_of_right _ (smoothStep_of_le (by linarith) (by linarith))
    beta_reduce
    rw [← intervalIntegral.integral_add_adjacent_intervals (hbi 0 1) (hbi 1 y), h, add_zero,
      div_self hBpos.ne']

/-- **Rescaling the heights near the bottom and the top.**  There is a smooth family of changes of
heights, starting at the identity, which for every factor `ρ` up to a given bound is increasing, and
multiplies the distances from the bottom and from the top by `ρ` near them. -/
theorem exists_rescaling (b : ℝ) : ∃ (W : ℝ → ℝ → ℝ) (ε : ℝ), 0 < ε ∧
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => W z.1 z.2) ∧ (∀ y, W 1 y = y) ∧
    (∀ ρ, 0 < ρ → ρ ≤ b → ∀ y, 0 < deriv (W ρ) y) ∧ (∀ ρ, ∀ y ≤ ε, W ρ y = ρ * y) ∧
    ∀ ρ y, 1 - ε ≤ y → W ρ y = 1 - ρ * (1 - y) := by
  obtain ⟨q, ε, hε, hq, hqd, hq0, hq1⟩ := exists_flat_step (δ := 1 / (1 + |b|)) (by positivity)
  refine ⟨fun ρ y => y + (ρ - 1) * (y - q y), ε, hε, ?_, fun y => by ring, fun ρ hρ hρb y => ?_,
    fun ρ y hy => ?_, fun ρ y hy => ?_⟩
  · exact contDiff_snd.add ((contDiff_fst.sub contDiff_const).mul
      (contDiff_snd.sub (hq.comp contDiff_snd)))
  · have hd := (hasDerivAt_id' y).fun_add
      (((hasDerivAt_id' y).fun_sub (hq.differentiable (by simp) y).hasDerivAt).const_mul (ρ - 1))
    rw [hd.deriv]
    obtain ⟨h1, h2⟩ := hqd y
    rcases le_total ρ 1 with h | h
    · nlinarith
    · have h3 : ρ - 1 < 1 + |b| := by linarith [le_abs_self b]
      have h4 : (ρ - 1) * (1 / (1 + |b|)) < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]
        exact h3
      nlinarith
  · beta_reduce
    rw [hq0 y hy]
    ring
  · beta_reduce
    rw [hq1 y hy]
    ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- **Changes of heights deform a diagram.**  A diagram can be deformed into its image under an
increasing change of heights which fixes the heights `0` and `1`. -/
theorem isDeformableTo_mapHeight (D : Diagram A B) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hd : ∀ z, 0 < deriv w z) (h0 : w 0 = 0) (h1 : w 1 = 1) :
    D.IsDeformableTo (D.mapHeight hw hd h0 h1) := by
  have hwd : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.1 hw).2
  have ht : ∀ t z, HasDerivAt (fun z => z + t * (w z - z)) (1 + t * (deriv w z - 1)) z := fun t z =>
    (hasDerivAt_id' z).fun_add
      (((hw.differentiable (by simp) z).hasDerivAt.fun_sub (hasDerivAt_id' z)).const_mul t)
  have htc : ∀ t, ContDiff ℝ ∞ fun z => z + t * (w z - z) := fun t =>
    contDiff_id.add (contDiff_const.mul (hw.sub contDiff_id))
  have htp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, 0 < deriv (fun z => z + t * (w z - z)) z := fun t ht' z => by
    rw [(ht t z).deriv]
    rcases ht'.1.eq_or_lt with h | h
    · rw [← h]
      norm_num
    · nlinarith [mul_pos h (hd z), ht'.2]
  refine Relation.EqvGen.rel _ _ (Or.inr
    ⟨fun r z => heightMap (fun x => x + z.1 * (w x - x)) (D.strand r z.2),
      fun r z => heightLin (1 + z.1 * (deriv w (D.strand r z.2).2.2 - 1)) (D.framing r z.2),
      fun c z => heightMap (fun x => x + z.1 * (w x - x)) (D.plaque c z.2),
      fun r => ?_, fun r => ?_, fun c => ?_, fun t ht' => ?_, ?_, ?_⟩)
  · have hs := (D.strand_contDiff r).comp (contDiff_snd (E := ℝ) (F := ℝ))
    exact (hs.fst.prodMk (hs.snd.fst.prodMk (hs.snd.snd.add
      (contDiff_fst.mul ((hw.comp hs.snd.snd).sub hs.snd.snd))))).contDiffOn
  · have hs := (D.strand_contDiff r).comp (contDiff_snd (E := ℝ) (F := ℝ))
    have hf := (D.framing_contDiff r).comp (contDiff_snd (E := ℝ) (F := ℝ))
    exact (hf.fst.prodMk (hf.snd.fst.prodMk ((contDiff_const.add
      (contDiff_fst.mul ((hwd.comp hs.snd.snd).sub contDiff_const))).mul hf.snd.snd))).contDiffOn
  · have hs := (D.plaque_contDiff c).comp (contDiff_snd (E := ℝ) (F := ℝ × ℝ))
    exact (hs.fst.prodMk (hs.snd.fst.prodMk (hs.snd.snd.add
      (contDiff_fst.mul ((hw.comp hs.snd.snd).sub hs.snd.snd))))).contDiffOn
  · refine ⟨D.mapHeight (htc t) (htp t ht') (by simp [h0]) (by simp [h1]), ?_⟩
    simp only [Diagram.data, Diagram.mapHeight, (ht t _).deriv]
  · simp [Diagram.data, heightMap, heightLin_apply]
  · simp [Diagram.data, Diagram.mapHeight, heightMap]

end FurtherNotions.KirbyValue

end
