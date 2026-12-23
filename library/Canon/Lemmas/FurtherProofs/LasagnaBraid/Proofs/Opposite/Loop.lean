/-
A loop in the plane round the feet and the places of a cap.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A loop round a cap

The loop starts at `-1/2`, runs to the right along the graph of a function `Q` up to the real part
`X₂`, rises by `A`, runs back to the real part `-1/2` and on to `X₁`, descends and returns along
the graph.  It meets only points with real part in `[X₁, X₂]` that lie, unless their real part is
an end, on the graph or on the graph raised by `A`.  So it avoids a compact set that lies strictly
between these graphs.

## Main definitions and results

* `FurtherProofs.LasagnaBraid.Opposite.leg`, `FurtherProofs.LasagnaBraid.Opposite.loopRe`,
  `FurtherProofs.LasagnaBraid.Opposite.loopRise`: the six legs of the loop.
* `FurtherProofs.LasagnaBraid.Opposite.loopPlace`: the loop.
* `FurtherProofs.LasagnaBraid.Opposite.loopPlace_cases`: the points it meets.
* `FurtherProofs.LasagnaBraid.Opposite.bottomArc`, `FurtherProofs.LasagnaBraid.Opposite.exists_mul_lt_of_compact`:
  the function `Q` and how small it is taken.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace FurtherProofs.LasagnaBraid.Opposite

/-- The progress along the `j`-th of the six legs of the loop. -/
def leg (j : ℕ) (u : ℝ) : ℝ := Real.smoothTransition (6 * u - j)

/-- The real part of the loop. -/
def loopRe (X₁ X₂ u : ℝ) : ℝ :=
  -(1 / 2) + (X₂ + 1 / 2) * (leg 0 u - leg 2 u) + (X₁ + 1 / 2) * (leg 3 u - leg 5 u)

/-- How far the loop is raised. -/
def loopRise (u : ℝ) : ℝ := leg 1 u - leg 4 u

/-- The loop over the graph of `Q`, raised by `A` on its way back. -/
def loopPlace (X₁ X₂ : ℝ) (Q : ℝ → ℝ) (A u : ℝ) : ℂ :=
  ⟨loopRe X₁ X₂ u, Q (loopRe X₁ X₂ u) + A * loopRise u⟩

/-- A parabola through the base point, negative at the feet of the cap. -/
def bottomArc (ν x : ℝ) : ℝ := (x + 1 / 2) * (ν - x)

/-- A leg is zero up to its start. -/
theorem leg_eq_zero {j : ℕ} {u : ℝ} (h : 6 * u ≤ j) : leg j u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- A leg is one from its end. -/
theorem leg_eq_one {j : ℕ} {u : ℝ} (h : (j : ℝ) + 1 ≤ 6 * u) : leg j u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- A leg lies in the unit interval. -/
theorem leg_mem (j : ℕ) (u : ℝ) : leg j u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Later legs are smaller. -/
theorem leg_le {i j : ℕ} (h : i ≤ j) (u : ℝ) : leg j u ≤ leg i u :=
  Real.smoothTransition.monotone (by
    have : (i : ℝ) ≤ j := by exact_mod_cast h
    linarith)

/-- A leg is smooth. -/
theorem contDiff_leg (j : ℕ) : ContDiff ℝ ∞ (leg j) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The real part of the loop is smooth. -/
theorem contDiff_loopRe (X₁ X₂ : ℝ) : ContDiff ℝ ∞ (loopRe X₁ X₂) :=
  (contDiff_const.add (contDiff_const.mul ((contDiff_leg 0).sub (contDiff_leg 2)))).add
    (contDiff_const.mul ((contDiff_leg 3).sub (contDiff_leg 5)))

/-- The rise of the loop is smooth. -/
theorem contDiff_loopRise : ContDiff ℝ ∞ loopRise := (contDiff_leg 1).sub (contDiff_leg 4)

/-- The rise lies in the unit interval. -/
theorem loopRise_mem (u : ℝ) : loopRise u ∈ Icc (0 : ℝ) 1 := by
  have h1 := leg_mem 1 u
  have h4 := leg_mem 4 u
  have := leg_le (show 1 ≤ 4 by norm_num) u
  constructor <;> simp only [loopRise] <;> linarith [h1.2, h4.1]

/-- Outside the unit interval the loop is at `-1/2`. -/
theorem loopPlace_of_le {X₁ X₂ : ℝ} {Q : ℝ → ℝ} (hQ : Q (-(1 / 2)) = 0) (A : ℝ) {u : ℝ}
    (hu : u ≤ 0 ∨ 1 ≤ u) : loopPlace X₁ X₂ Q A u = -(1 / 2) := by
  have hre : loopRe X₁ X₂ u = -(1 / 2) ∧ loopRise u = 0 := by
    rcases hu with hu | hu
    · have h : ∀ j : ℕ, leg j u = 0 := fun j => leg_eq_zero (by
        have : (0 : ℝ) ≤ j := by positivity
        linarith)
      simp [loopRe, loopRise, h]
    · have h : ∀ j : ℕ, j ≤ 5 → leg j u = 1 := fun j hj => leg_eq_one (by
        have : (j : ℝ) ≤ 5 := by exact_mod_cast hj
        linarith)
      simp [loopRe, loopRise, h]
  simp only [loopPlace, hre.1, hre.2, hQ, mul_zero, add_zero]
  apply Complex.ext <;> norm_num

variable {X₁ X₂ : ℝ} (h₁ : X₁ ≤ -(1 / 2)) (h₂ : -(1 / 2) ≤ X₂)

include h₁ h₂ in
/-- The legs: on the graph, at an end, or raised. -/
theorem loop_cases (u : ℝ) : loopRe X₁ X₂ u ∈ Icc X₁ X₂ ∧
    (loopRise u = 0 ∨ loopRe X₁ X₂ u = X₁ ∨ loopRe X₁ X₂ u = X₂ ∨ loopRise u = 1) := by
  have m0 := leg_mem 0 u
  have m2 := leg_mem 2 u
  have m3 := leg_mem 3 u
  have m5 := leg_mem 5 u
  have e02 := leg_le (show 0 ≤ 2 by norm_num) u
  have e35 := leg_le (show 3 ≤ 5 by norm_num) u
  have a : 0 ≤ X₂ + 1 / 2 := by linarith
  have b : X₁ + 1 / 2 ≤ 0 := by linarith
  rcases le_total (6 * u) 3 with h | h
  · have z : ∀ j : ℕ, 3 ≤ j → leg j u = 0 := fun j hj => leg_eq_zero (by
      have : (3 : ℝ) ≤ j := by exact_mod_cast hj
      linarith)
    refine ⟨?_, ?_⟩
    · simp only [loopRe, z 3 le_rfl, z 5 (by norm_num)]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left
        (show leg 0 u - leg 2 u ≤ 1 by linarith [m0.2, m2.1]) a]
    · rcases le_total (6 * u) 1 with h' | h'
      · left
        simp [loopRise, z 4 (by norm_num), leg_eq_zero (j := 1) (by simpa using h')]
      · rcases le_total (6 * u) 2 with h'' | h''
        · right; right; left
          simp [loopRe, z 3 le_rfl, z 5 (by norm_num), leg_eq_one (j := 0) (by simpa using h'),
            leg_eq_zero (j := 2) (by simpa using h'')]
        · right; right; right
          simp [loopRise, z 4 (by norm_num), leg_eq_one (j := 1) (by norm_num; linarith)]
  · have o : ∀ j : ℕ, j ≤ 2 → leg j u = 1 := fun j hj => leg_eq_one (by
      have : (j : ℝ) ≤ 2 := by exact_mod_cast hj
      linarith)
    refine ⟨?_, ?_⟩
    · simp only [loopRe, o 0 (by norm_num), o 2 le_rfl]
      constructor <;> nlinarith [mul_le_mul_of_nonpos_left
        (show leg 3 u - leg 5 u ≤ 1 by linarith [m3.2, m5.1]) b]
    · rcases le_total (6 * u) 4 with h' | h'
      · right; right; right
        simp [loopRise, o 1 (by norm_num), leg_eq_zero (j := 4) (by simpa using h')]
      · rcases le_total (6 * u) 5 with h'' | h''
        · right; left
          simp [loopRe, o 0 (by norm_num), o 2 le_rfl, leg_eq_one (j := 3) (by norm_num; linarith),
            leg_eq_zero (j := 5) (by simpa using h'')]
        · left
          simp [loopRise, o 1 (by norm_num), leg_eq_one (j := 4) (by norm_num; linarith)]

include h₁ h₂ in
/-- **The points of the loop.** -/
theorem loopPlace_cases {Q : ℝ → ℝ} {A u : ℝ} {z : ℂ} (h : loopPlace X₁ X₂ Q A u = z) :
    z.re ∈ Icc X₁ X₂ ∧
      (z.re ∈ Ioo X₁ X₂ → z.im = Q z.re ∨ z.im = Q z.re + A) := by
  subst h
  obtain ⟨hre, hc⟩ := loop_cases h₁ h₂ u
  refine ⟨hre, fun h => ?_⟩
  simp only [loopPlace, mem_Ioo] at h ⊢
  rcases hc with e | e | e | e
  · exact .inl (by rw [e]; ring)
  · linarith [h.1]
  · linarith [h.2]
  · exact .inr (by rw [e]; ring)

/-- The parabola is continuous. -/
theorem continuous_bottomArc (ν : ℝ) : Continuous (bottomArc ν) :=
  (continuous_id.add continuous_const).mul (continuous_const.sub continuous_id)

/-- The parabola is smooth. -/
theorem contDiff_bottomArc (ν : ℝ) : ContDiff ℝ ∞ (bottomArc ν) :=
  (contDiff_id.add contDiff_const).mul (contDiff_const.sub contDiff_id)

/-- On the disc the parabola is at most `3` in absolute value. -/
theorem abs_bottomArc_le {ν x : ℝ} (hν : ν ∈ Icc (-1 : ℝ) 1) (hx : x ∈ Icc (-1 : ℝ) 1) :
    |bottomArc ν x| ≤ 3 := by
  rw [bottomArc, abs_mul]
  have h1 : |x + 1 / 2| ≤ 3 / 2 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h2 : |ν - x| ≤ 2 := abs_le.2 ⟨by linarith [hν.1, hx.2], by linarith [hν.2, hx.1]⟩
  calc |x + 1 / 2| * |ν - x| ≤ 3 / 2 * 2 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    _ = 3 := by norm_num

/-- Small multiples of `g` lie below a nonnegative `f` whose zeros have negative `g`. -/
theorem exists_mul_lt_of_compact {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f g : X → ℝ} (hf : ContinuousOn f K) (hg : Continuous g) (h0 : ∀ z ∈ K, 0 ≤ f z)
    (hz : ∀ z ∈ K, f z = 0 → g z < 0) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ z ∈ K, δ * g z < f z := by
  have hK' : IsCompact (K ∩ {z | 0 ≤ g z}) := hK.inter_right (isClosed_le continuous_const hg)
  obtain ⟨μ, hμ, hμf⟩ := hK'.exists_forall_le' (a := 0) (hf.mono inter_subset_left) fun z hz' =>
    (h0 z hz'.1).lt_of_ne fun e => not_lt.2 hz'.2 (hz z hz'.1 e.symm)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨μ / (|M| + 1), by positivity, fun δ hδ z hzK => ?_⟩
  by_cases h : 0 ≤ g z
  · have h1 : g z < |M| + 1 := by
      linarith [(Real.norm_eq_abs (g z) ▸ hM z hzK), le_abs_self M, le_abs_self (g z)]
    have h2 : δ * (|M| + 1) ≤ μ := (le_div_iff₀ (by positivity)).1 hδ.2
    linarith [hμf z ⟨hzK, h⟩, mul_lt_mul_of_pos_left h1 hδ.1]
  · exact (mul_neg_of_pos_of_neg hδ.1 (not_le.1 h)).trans_le (h0 z hzK)

end FurtherProofs.LasagnaBraid.Opposite

end
