/-
The rims of the bands over the axes.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SplittingBands
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SplittingSurface

/-!
# The loops completed by the cores

A loop less the crossing goes in the surface of the splitting to the top of its band and its two
ends along the wall; the bottom of the band is the core of its handle.

## Main results

* `FloerTheory.BorderedUniqueness.SplittingSetup.endMap_loop_union_core`: **the completed loop is
  the rim of the band**.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Function Topology BorderedFloer BorderedFloer.PointedMatchedCircle
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness

theorem norm_axisPoint (s : Fin 2) (t : ℝ) : ‖axisPoint s t‖ = |t| := by
  fin_cases s <;> simp [axisPoint, Prod.norm_def, Real.norm_eq_abs]

theorem smul_axisPoint (k : ℝ) (s : Fin 2) (t : ℝ) : k • axisPoint s t = axisPoint s (k * t) := by
  fin_cases s <;> simp [axisPoint]

theorem axisPoint_eq_add (s : Fin 2) (t : ℝ) (n : ℤ) :
    ∃ i j : ℤ, axisPoint s (t + n) = axisPoint s t + ((i : ℝ), (j : ℝ)) := by
  fin_cases s
  · exact ⟨0, n, by simp [axisPoint]⟩
  · exact ⟨n, 0, by simp [axisPoint]⟩

namespace SplittingSetup

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {φ : ℝ × ℝ → M} {g : ℕ} {C U : Set M} {a : Fin g → Circle → M}
  {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M} (d : SplittingSetup φ C U a b l)

/-- The crossing is under the centre of the tube. -/
theorem point_zero_one : d.point 0 1 = l 0 1 := by
  have h := d.isCompressionBody.apply_axis 0 0
  rw [mul_zero, Circle.exp_zero] at h
  rw [point, squareMap_zero, ← h]
  simp [axisPoint]
  rfl

theorem prod_axis_add (s : Fin 2) (t : ℝ) (n : ℤ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    d.prod (axisPoint s (t + n), r) = d.prod (axisPoint s t, r) := by
  obtain ⟨i, j, h⟩ := axisPoint_eq_add s t n
  exact (d.prod_eq_iff hr hr).2 ⟨rfl, i, j, h⟩

/-- Near the crossing the loop goes along the wall. -/
theorem endMap_axis (s : Fin 2) {τ : ℝ} (h0 : τ ≠ 0) (hτ : 2 * |τ| < d.σ) :
    d.endMap (d.prod (axisPoint s τ, 1)) =
      d.prod (axisPoint s (tubeRadius d.σ (2 * |τ| / d.σ) / (2 * |τ|) * τ), 2 * |τ| / d.σ) := by
  have hz : ‖squareMap.symm (axisPoint s τ)‖ = 2 * |τ| := by
    have h := norm_squareMap (squareMap.symm (axisPoint s τ))
    rw [squareMap.apply_symm_apply, norm_axisPoint] at h
    linarith
  have hpos : 0 < 2 * |τ| := by positivity
  have hk : 0 ≤ tubeRadius d.σ (2 * |τ| / d.σ) / (2 * |τ|) := div_nonneg
    (d.σ_pos.le.trans (tubeRadius_mem (by linarith [d.σ_lt] : d.σ ≤ 1 / 2)
      ⟨div_nonneg hpos.le d.σ_pos.le, (div_le_one d.σ_pos).2 hτ.le⟩).1) hpos.le
  have h := d.endMap_point (z := squareMap.symm (axisPoint s τ)) (hz.trans_lt hτ)
  rw [point, squareMap.apply_symm_apply, hz, point, squareMap_smul hk,
    squareMap.apply_symm_apply, smul_axisPoint] at h
  exact h

/-- **The completed loop is the rim of the band.** -/
theorem endMap_loop_union_core [T2Space M] (s : Fin 2) :
    d.endMap '' (range (l s) \ {l 0 1}) ∪
        torusParametrisation φ '' Surface.handleCore torusCircle s =
      (fun q : ℝ × ℝ => d.bandMap s q.1 q.2 0) ''
        {q | |q.1| ≤ 1 ∧ q.2 ∈ Icc (0 : ℝ) 1 ∧ (|q.1| = 1 ∨ q.2 = 0 ∨ q.2 = 1)} := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hB := d.isCompressionBody
  have hσ := d.σ_pos
  have hσ' := d.σ_lt
  have hT : IsTorusPair φ (torusParametrisation φ) :=
    ⟨d.isBorderedStructure.apply_eq_iff, fun x => torusParametrisation_mk d.isBorderedStructure x,
      (isEmbedding_torusParametrisation d.isBorderedStructure).injective⟩
  have hband : ∀ h r, d.bandMap s h r 0 =
      d.prod (axisPoint s (1 / 2 + h * d.halfWidth r), r) := fun h r => by
    rw [bandMap, mul_zero, bandPoint_zero]
  have hfix : ∀ t ∈ Icc (d.σ / 2) (1 - d.σ / 2),
      d.endMap (d.prod (axisPoint s t, 1)) = d.prod (axisPoint s t, 1) := by
    intro t ht
    refine d.endMap_of_notMem fun hm => ?_
    have hmem : d.prod (axisPoint s t, 1) ∈ C ∩ U := by
      refine ⟨d.prod_mem h1, ?_⟩
      rcases (hB.top_iff (axisPoint s t) 1 h1).2 rfl with h | ⟨i, w, -, hw⟩
      · exact h
      · exact absurd ⟨_, (hB.apply_axis s t).symm⟩
          (disjoint_left.1 (hB.slab_loop i s) ⟨w, hw⟩)
    obtain ⟨z, hz, e⟩ := d.exists_of_mem_openTube hmem hm
    obtain ⟨-, i, j, hij⟩ := (d.prod_eq_iff h1 h1).1 e
    have hn := (norm_squareMap z).trans_lt (by linarith : ‖z‖ / 2 < d.σ / 2)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff, abs_lt, abs_lt] at hn
    have key : ∀ (n : ℤ) (x : ℝ), t = x + n → -(d.σ / 2) < x → x < d.σ / 2 → False :=
      fun n x e h2 h3 => by
        have e1 : (0 : ℝ) < n := by linarith [ht.1]
        have e2 : (n : ℝ) < 1 := by linarith [ht.2]
        have e1' : 0 < n := by exact_mod_cast e1
        have e2' : n < 1 := by exact_mod_cast e2
        omega
    fin_cases s <;> simp [axisPoint, Prod.ext_iff] at hij
    · exact key j _ hij.2 hn.2.1 hn.2.2
    · exact key i _ hij.1 hn.1.1 hn.1.2
  have hwall : ∀ τ : ℝ, τ ≠ 0 → 2 * |τ| < d.σ →
      ∃ h : ℝ, |h| = 1 ∧
        d.bandMap s h (2 * |τ| / d.σ) 0 = d.endMap (d.prod (axisPoint s τ, 1)) := by
    intro τ hτ0 hτ
    have hr : 2 * |τ| / d.σ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by positivity) hσ.le, (div_le_one hσ).2 hτ.le⟩
    rw [d.endMap_axis s hτ0 hτ]
    rcases hτ0.lt_or_gt with h | h
    · refine ⟨1, abs_one, ?_⟩
      rw [hband]
      refine Eq.trans ?_ (d.prod_axis_add s _ 1 hr)
      congr 3
      rw [abs_of_neg h, halfWidth]
      push_cast
      field_simp [h.ne]
      ring
    · refine ⟨-1, by norm_num, ?_⟩
      rw [hband]
      congr 3
      rw [abs_of_pos h, halfWidth]
      field_simp [h.ne']
      ring
  ext x
  constructor
  · rintro (⟨y, ⟨⟨u, rfl⟩, hy0⟩, rfl⟩ | hx)
    · obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      set t := Int.fract (θ / (2 * π)) with ht
      have hyt : l s (Circle.exp θ) = d.prod (axisPoint s t, 1) := by
        rw [← d.prod_axis_add s t ⌊θ / (2 * π)⌋ h1, ht, add_comm (Int.fract _), Int.floor_add_fract,
          hB.apply_axis]
        congr 2
        field_simp
      have ht0 : t ≠ 0 := fun h => by
        refine hy0 ?_
        rw [mem_singleton_iff, hyt, h, ← d.point_zero_one, point, squareMap_zero]
        congr 2
        fin_cases s <;> simp [axisPoint]
      have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      rw [hyt]
      rcases lt_or_ge t (d.σ / 2) with ha | ha
      · obtain ⟨h, hh, e⟩ := hwall t ht0 (by rw [abs_of_nonneg ht'.1]; linarith)
        exact ⟨(h, _), ⟨hh.le, ⟨div_nonneg (by positivity) hσ.le,
          (div_le_one hσ).2 (by rw [abs_of_nonneg ht'.1]; linarith)⟩, .inl hh⟩, e⟩
      rcases lt_or_ge (1 - d.σ / 2) t with hb | hb
      · have hneg : |t - 1| = 1 - t := by rw [abs_of_neg (by linarith [ht'.2])]; ring
        obtain ⟨h, hh, e⟩ := hwall (t - 1) (by linarith [ht'.2]) (by rw [hneg]; linarith)
        refine ⟨(h, _), ⟨hh.le, ⟨div_nonneg (by positivity) hσ.le,
          (div_le_one hσ).2 (by rw [hneg]; linarith)⟩, .inl hh⟩, e.trans ?_⟩
        rw [← d.prod_axis_add s (t - 1) 1 h1, Int.cast_one, sub_add_cancel]
      · have hm : d.halfWidth 1 = (1 - d.σ) / 2 := by rw [halfWidth, tubeRadius_one]
        have hm0 : 0 < (1 - d.σ) / 2 := by linarith
        refine ⟨((t - 1 / 2) / ((1 - d.σ) / 2), 1), ⟨?_, h1, .inr (.inr rfl)⟩, ?_⟩
        · rw [abs_le, le_div_iff₀ hm0, div_le_iff₀ hm0]
          constructor <;> linarith
        · simp only [hband, hm, div_mul_cancel₀ _ hm0.ne', add_sub_cancel, hfix t ⟨ha, hb⟩]
    · obtain ⟨t, ht, rfl⟩ := (hT.mem_core_iff s x).1 hx
      have hm : d.halfWidth 0 = 1 / 4 := by rw [halfWidth, tubeRadius_zero]; norm_num
      refine ⟨(4 * (t - 1 / 2), 0), ⟨?_, h0, .inr (.inl rfl)⟩, ?_⟩
      · rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      · simp only [hband, hm, d.prod_zero]
        congr 2
        ring
  · rintro ⟨⟨h, r⟩, ⟨hh, hr, hq⟩, rfl⟩
    simp only at hh hr hq ⊢
    have hm := d.halfWidth_mem hr
    have hv : |h * d.halfWidth r| ≤ d.halfWidth r := by
      rw [abs_mul, abs_of_pos (by linarith [hm.1] : 0 < d.halfWidth r)]
      exact mul_le_of_le_one_left (by linarith [hm.1]) hh
    rw [abs_le] at hv
    rcases eq_or_ne r 0 with rfl | hr0
    · refine .inr ((hT.mem_core_iff s _).2 ⟨1 / 2 + h * d.halfWidth 0, ?_, ?_⟩)
      · rw [halfWidth, tubeRadius_zero] at hv ⊢
        constructor <;> linarith [hv.1, hv.2]
      · rw [hband, d.prod_zero]
    have hrp : 0 < r := hr.1.lt_of_ne' hr0
    refine .inl ?_
    rcases eq_or_ne r 1 with rfl | hr1
    · set t := 1 / 2 + h * d.halfWidth 1
      have ht : t ∈ Icc (d.σ / 2) (1 - d.σ / 2) := by
        constructor <;> simp only [t] <;> linarith [hm.2, hv.1, hv.2]
      refine ⟨d.prod (axisPoint s t, 1), ⟨⟨_, (hB.apply_axis s t).symm⟩, ?_⟩, ?_⟩
      · rintro (e : _ = _)
        rw [← d.point_zero_one, point, squareMap_zero, d.prod_eq_iff h1 h1] at e
        obtain ⟨-, i, j, hij⟩ := e
        have key : ∀ n : ℤ, t = n → False := fun n e => by
          have e1 : (0 : ℝ) < n := by linarith [ht.1]
          have e2 : (n : ℝ) < 1 := by linarith [ht.2]
          have e1' : 0 < n := by exact_mod_cast e1
          have e2' : n < 1 := by exact_mod_cast e2
          omega
        fin_cases s <;> simp [axisPoint, Prod.ext_iff] at hij
        · exact key j hij.2
        · exact key i hij.1
      · rw [hfix t ht, hband]
    have hr1' : r < 1 := hr.2.lt_of_ne hr1
    have hh1 : |h| = 1 := (hq.resolve_right fun h' => h'.elim hr0 hr1)
    -- the preimage on the loop
    set τ := -h * (r * d.σ / 2) with hτ
    have hτa : 2 * |τ| = r * d.σ := by
      rw [hτ, abs_mul, abs_neg, hh1, abs_of_pos (by positivity)]; ring
    have hτ0 : τ ≠ 0 := fun e => by
      rw [e, abs_zero, mul_zero] at hτa
      exact (mul_pos hrp hσ).ne hτa
    have hτσ : 2 * |τ| < d.σ := by rw [hτa]; exact mul_lt_of_lt_one_left hσ hr1'
    refine ⟨d.prod (axisPoint s τ, 1), ⟨⟨_, (hB.apply_axis s τ).symm⟩, ?_⟩, ?_⟩
    · rintro (e : _ = _)
      rw [← d.point_zero_one, point, squareMap_zero] at e
      have hlt : |τ| < 1 := by linarith
      obtain ⟨h2, -⟩ := d.eq_of_prod_eq h1 h1 (x := 0) (y := axisPoint s τ) (by simp)
        (by rw [norm_axisPoint]; linarith) e.symm
      exact hτ0 (abs_eq_zero.1 (by rw [← norm_axisPoint s, ← h2, norm_zero]))
    · rw [d.endMap_axis s hτ0 hτσ, hband, hτa, mul_div_cancel_right₀ _ hσ.ne']
      rcases (abs_eq zero_le_one).1 hh1 with rfl | rfl
      · refine Eq.trans (d.prod_axis_add s _ 1 hr).symm ?_
        congr 3
        rw [hτ, halfWidth]
        push_cast
        field_simp
        ring
      · congr 3
        rw [hτ, halfWidth]
        field_simp
        ring

end SplittingSetup

end FloerTheory.BorderedUniqueness

end
