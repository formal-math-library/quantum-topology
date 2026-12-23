/-
The half-twisted band in strip coordinates.
-/
import Canon.Lemmas.Knot.BandChart
import Canon.Lemmas.Knot.CrossingBand.Level

/-!
# The half-twisted band in strip coordinates

In the world coordinates of a surface in band position (`Knot.IsBandPosition`) the half-twisted
band `Knot.bandChart '' (Knot.crossingBand σ ∩ Skein.standardBall)` is swept out by the points
`Knot.stripPoint σ s τ = (-(s τ), s / smoothAbs (s τ), σ τ hill s)`: the coordinate `s` runs
along the band and `τ ∈ [-1, 1]` across it.  The points of the band inside the ball are those
with `|τ| ≤ 1` and `|s| (1 + |τ|) ≤ 6`; the band is flat, and lies in the surface, exactly where
`smoothAbs (s τ) ≤ |s|`, and conversely the points of the surface in the cube of half-side `7`
are points of the band.

## Main definitions

* `Knot.stripPoint σ s τ`: the point of the band with the strip coordinates `(s, τ)`.
* `Knot.cocoreCompl X`: the complement in `X` of the co-core `x = 0`, `y = 0`, `|z| ≤ 1` of the
  band.

## Main results

* `Knot.stripPoint_eq_bandChart`, `Knot.stripPoint_mem_image`, `Knot.exists_eq_stripPoint`: the band
  inside the ball, in strip coordinates.
* `Knot.stripPoint_one_mul_smoothAbs`, `Knot.neg_stripPoint_zero_div`,
  `Knot.stripPoint_two_div_hill`: the strip coordinates of a point.
* `Knot.IsBandPosition.stripPoint_mem_iff`, `Knot.IsBandPosition.exists_eq_stripPoint_of_mem`: the
  surface in band position, in strip coordinates.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Knot

open Skein

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {i j : Fin n}

/-- The point of the half-twisted band with the strip coordinates `(s, τ)`, in the world: `s`
runs along the band and `τ ∈ [-1, 1]` across it.  It is the image under `Knot.bandChart` of the
point with `x + y = -(s τ)`, `y - x = s`, `z = σ τ hill s` of `Knot.crossingBand σ`. -/
def stripPoint (σ s τ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(s * τ), s / Skein.smoothAbs (s * τ), σ * τ * Skein.hill s]

/-- The first coordinate of a point of the band. -/
theorem stripPoint_zero (σ s τ : ℝ) : stripPoint σ s τ 0 = -(s * τ) := rfl

/-- The second coordinate of a point of the band. -/
theorem stripPoint_one (σ s τ : ℝ) : stripPoint σ s τ 1 = s / smoothAbs (s * τ) := rfl

/-- The third coordinate of a point of the band. -/
theorem stripPoint_two (σ s τ : ℝ) : stripPoint σ s τ 2 = σ * τ * hill s := rfl

/-- The model point of the band with the strip coordinates `(s, τ)` is the point of the ruling
`Knot.bandRuling σ s τ`. -/
theorem bandRuling_eq (σ s τ : ℝ) :
    bandRuling σ s τ = !₂[-(s * τ + s) / 2, (s - s * τ) / 2, σ * τ * Skein.hill s] := by
  ext k
  fin_cases k
  · change -s * (1 + τ) / 2 = -(s * τ + s) / 2
    ring
  · change s * (1 - τ) / 2 = (s - s * τ) / 2
    ring
  · change σ * hill s * τ = σ * τ * hill s
    ring

/-- The point of the band as an image under the chart. -/
theorem stripPoint_eq_bandChart (σ s τ : ℝ) :
    stripPoint σ s τ =
      bandChart !₂[-(s * τ + s) / 2, (s - s * τ) / 2, σ * τ * Skein.hill s] := by
  have hu : -(s * τ + s) / 2 + (s - s * τ) / 2 = -(s * τ) := by ring
  have hv : (s - s * τ) / 2 - -(s * τ + s) / 2 = s := by ring
  ext k
  fin_cases k
  · exact hu.symm
  · change s / smoothAbs (s * τ) =
      ((s - s * τ) / 2 - -(s * τ + s) / 2) / smoothAbs (-(s * τ + s) / 2 + (s - s * τ) / 2)
    rw [hu, hv, smoothAbs_neg]
  · rfl

/-- The points with `|τ| ≤ 1` and `|s| (1 + |τ|) ≤ 6` lie in the band inside the
ball. -/
theorem stripPoint_mem_image {σ s τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : |τ| ≤ 1)
    (hs : |s| * (1 + |τ|) ≤ 6) :
    stripPoint σ s τ ∈ bandChart '' (crossingBand σ ∩ Skein.standardBall) := by
  refine ⟨_, ⟨?_, ?_⟩, (stripPoint_eq_bandChart σ s τ).symm⟩
  · rw [← bandRuling_eq]
    exact bandRuling_mem_crossingBand (sq_eq_one_of_eq_or hσ) s hτ
  · have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have h1 : |s * τ| = |s| * |τ| := abs_mul s τ
    have hsτ := abs_le.1 (le_of_eq h1)
    have hs' := abs_le.1 (le_refl |s|)
    have hs0 := abs_nonneg s
    have hτ0 := abs_nonneg τ
    intro k
    fin_cases k
    · change |-(s * τ + s) / 2| ≤ 3
      rw [abs_le]
      constructor <;> nlinarith
    · change |(s - s * τ) / 2| ≤ 3
      rw [abs_le]
      constructor <;> nlinarith
    · change |σ * τ * hill s| ≤ 3
      rw [abs_mul, abs_mul, hσabs, one_mul, abs_of_nonneg (hill_nonneg s)]
      have := mul_le_one₀ hτ (hill_nonneg s) (hill_le_one s)
      linarith

/-- Every point of the band inside the ball has strip coordinates. -/
theorem exists_eq_stripPoint {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ bandChart '' (crossingBand σ ∩ Skein.standardBall)) :
    ∃ s τ : ℝ, |τ| ≤ 1 ∧ |s| * (1 + |τ|) ≤ 6 ∧ p = stripPoint σ s τ := by
  obtain ⟨q, ⟨hq, hqB⟩, rfl⟩ := hp
  obtain ⟨τ, hτ, hqτ⟩ := exists_eq_bandRuling (sq_eq_one_of_eq_or hσ) hq
  refine ⟨q 1 - q 0, τ, hτ, ?_, ?_⟩
  · have h0 := abs_le.1 (hqB 0)
    have h1 := abs_le.1 (hqB 1)
    have e0 : q 0 = -(q 1 - q 0) * (1 + τ) / 2 := congrFun (congrArg (fun x => x.ofLp) hqτ) 0
    have e1 : q 1 = (q 1 - q 0) * (1 - τ) / 2 := congrFun (congrArg (fun x => x.ofLp) hqτ) 1
    have hτ' := abs_le.1 hτ
    rcases abs_cases (q 1 - q 0) with ⟨hv, -⟩ | ⟨hv, -⟩ <;>
      rcases abs_cases τ with ⟨ht, -⟩ | ⟨ht, -⟩ <;> rw [hv, ht] <;> nlinarith
  · rw [stripPoint_eq_bandChart, ← bandRuling_eq, ← hqτ]

/-- The coordinate `s` of a point of the band: `y smoothAbs x`. -/
theorem stripPoint_one_mul_smoothAbs (σ s τ : ℝ) :
    stripPoint σ s τ 1 * Skein.smoothAbs (stripPoint σ s τ 0) = s := by
  rw [stripPoint_one, stripPoint_zero, smoothAbs_neg, div_mul_cancel₀ _ (smoothAbs_pos _).ne']

/-- The coordinate `τ` of a point of the band off the co-core. -/
theorem neg_stripPoint_zero_div {σ s τ : ℝ} (hs : s ≠ 0) : -(stripPoint σ s τ 0) / s = τ := by
  rw [stripPoint_zero, neg_neg, mul_div_cancel_left₀ _ hs]

/-- The coordinate `τ` of a point of the twisted part of the band. -/
theorem stripPoint_two_div_hill {σ s τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hs : |s| < 1) :
    σ * stripPoint σ s τ 2 / Skein.hill s = τ := by
  have hh : hill s ≠ 0 := (hill_pos_iff.2 hs).ne'
  have hσ' := sq_eq_one_of_eq_or hσ
  rw [stripPoint_two, div_eq_iff hh]
  linear_combination (τ * hill s) * hσ'

/-- Far enough along the band it is flat and lies in the half-planes. -/
theorem smoothAbs_mul_le_of_two_le {s τ : ℝ} (hτ : |τ| ≤ 1) (hs : 2 ≤ |s|) :
    Skein.smoothAbs (s * τ) ≤ |s| := by
  rw [mul_self_le_mul_self_iff (smoothAbs_pos _).le (abs_nonneg s), smoothAbs_mul_self,
    abs_mul_abs_self]
  have hτ2 : τ * τ ≤ 1 := abs_le_one_iff_mul_self_le_one.1 hτ
  have hs2 : 4 ≤ s * s := by
    rw [← abs_mul_abs_self]
    nlinarith
  by_cases h : 2 ≤ s * τ * (s * τ)
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]
    nlinarith [mul_self_nonneg s]
  · have := Real.smoothTransition.le_one (2 - s * τ * (s * τ))
    nlinarith

/-- The flat part of the band is closed under moving outwards along the band. -/
theorem smoothAbs_mul_le_of_abs_le {s s' τ : ℝ} (hτ : |τ| ≤ 1)
    (h : Skein.smoothAbs (s * τ) ≤ |s|) (hs : |s| ≤ |s'|) :
    Skein.smoothAbs (s' * τ) ≤ |s'| := by
  rw [mul_self_le_mul_self_iff (smoothAbs_pos _).le (abs_nonneg _), smoothAbs_mul_self,
    abs_mul_abs_self] at h ⊢
  have hτ2 : τ * τ ≤ 1 := abs_le_one_iff_mul_self_le_one.1 hτ
  have hs2 : s * s ≤ s' * s' := by
    rw [← abs_mul_abs_self s, ← abs_mul_abs_self s']
    exact mul_self_le_mul_self (abs_nonneg s) hs
  have hmono : Real.smoothTransition (2 - s' * τ * (s' * τ)) ≤
      Real.smoothTransition (2 - s * τ * (s * τ)) :=
    Real.smoothTransition.monotone (by nlinarith [mul_self_nonneg τ])
  nlinarith [mul_self_nonneg τ]

/-- The points of the band inside the ball lie in the cube of half-side `7`. -/
theorem abs_stripPoint_le {σ s τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : |τ| ≤ 1)
    (hs : |s| * (1 + |τ|) ≤ 6) (k : Fin 3) : |stripPoint σ s τ k| ≤ 7 := by
  obtain ⟨q, ⟨-, hqB⟩, hq⟩ := stripPoint_mem_image hσ hτ hs
  rw [← hq]
  exact (bandChart_image_standardBall_subset ⟨q, hqB, rfl⟩ k).trans (by norm_num)

/-- Which points of the band inside the ball lie in the old surface. -/
theorem IsBandPosition.stripPoint_mem_iff (hpos : IsBandPosition L F i j) {σ s τ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hτ : |τ| ≤ 1) (hs : |s| * (1 + |τ|) ≤ 6) :
    stripPoint σ s τ ∈ F ↔ Skein.smoothAbs (s * τ) ≤ |s| := by
  have hcube : stripPoint σ s τ ∈ {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| ≤ 7} :=
    abs_stripPoint_le hσ hτ hs
  have hk := smoothAbs_pos (s * τ)
  have h1 : |stripPoint σ s τ 1| = |s| / smoothAbs (s * τ) := by
    rw [stripPoint_one, abs_div, abs_of_pos hk]
  constructor
  · intro hF
    have hmem : stripPoint σ s τ ∈ F ∩ {p | ∀ k, |p k| ≤ 7} := ⟨hF, hcube⟩
    rw [hpos.surface] at hmem
    have := hmem.2.1
    rwa [h1, le_div_iff₀ hk, one_mul] at this
  · intro hle
    have hmem : stripPoint σ s τ ∈ F ∩ {p | ∀ k, |p k| ≤ 7} := by
      rw [hpos.surface]
      refine ⟨?_, ?_, hcube⟩
      · rw [stripPoint_two, hill_of_one_le ((one_le_smoothAbs _).trans hle), mul_zero]
      · rwa [h1, le_div_iff₀ hk, one_mul]
    exact hmem.1

/-- The old surface does not meet the co-core of the band, nor the open slab
`|y| < 1` inside the cube. -/
theorem IsBandPosition.one_le_abs_of_mem (hpos : IsBandPosition L F i j)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F) (hcube : ∀ k, |p k| ≤ 7) : 1 ≤ |p 1| := by
  have hmem : p ∈ F ∩ {p | ∀ k, |p k| ≤ 7} := ⟨hp, hcube⟩
  rw [hpos.surface] at hmem
  exact hmem.2.1

/-- The points of the old surface inside the cube are points of the band, for both
signs. -/
theorem IsBandPosition.exists_eq_stripPoint_of_mem (hpos : IsBandPosition L F i j) (σ : ℝ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F) (hcube : ∀ k, |p k| ≤ 7) :
    ∃ s τ : ℝ, |τ| ≤ 1 ∧ Skein.smoothAbs (s * τ) ≤ |s| ∧ p = stripPoint σ s τ := by
  have hmem : p ∈ F ∩ {p | ∀ k, |p k| ≤ 7} := ⟨hp, hcube⟩
  rw [hpos.surface] at hmem
  obtain ⟨hz, hy, -⟩ := hmem
  have hk := smoothAbs_pos (p 0)
  have hk1 := one_le_smoothAbs (p 0)
  have hs0 : p 1 * smoothAbs (p 0) ≠ 0 := by
    refine mul_ne_zero (fun h => ?_) hk.ne'
    rw [h, abs_zero] at hy
    norm_num at hy
  have hsτ : p 1 * smoothAbs (p 0) * (-p 0 / (p 1 * smoothAbs (p 0))) = -p 0 :=
    mul_div_cancel₀ _ hs0
  have habs : |p 1 * smoothAbs (p 0)| = |p 1| * smoothAbs (p 0) := by
    rw [abs_mul, abs_of_pos hk]
  have hle : smoothAbs (p 0) ≤ |p 1 * smoothAbs (p 0)| := by
    rw [habs]
    nlinarith
  refine ⟨p 1 * smoothAbs (p 0), -p 0 / (p 1 * smoothAbs (p 0)), ?_, ?_, ?_⟩
  · rw [abs_div, div_le_one (abs_pos.2 hs0), abs_neg]
    exact (abs_le_smoothAbs (p 0)).trans hle
  · rw [hsτ, smoothAbs_neg]
    exact hle
  · ext k
    fin_cases k
    · change p 0 = -(p 1 * smoothAbs (p 0) * (-p 0 / (p 1 * smoothAbs (p 0))))
      rw [hsτ, neg_neg]
    · change p 1 = p 1 * smoothAbs (p 0) /
        smoothAbs (p 1 * smoothAbs (p 0) * (-p 0 / (p 1 * smoothAbs (p 0))))
      rw [hsτ, smoothAbs_neg, mul_div_cancel_right₀ _ hk.ne']
    · change p 2 = σ * (-p 0 / (p 1 * smoothAbs (p 0))) * hill (p 1 * smoothAbs (p 0))
      rw [hz, hill_of_one_le (hk1.trans hle), mul_zero]

/-- The points of the co-core of the band: the strip coordinate along the band vanishes. -/
theorem stripPoint_zero_left (σ τ : ℝ) : stripPoint σ 0 τ = !₂[0, 0, σ * τ] := by
  ext k
  fin_cases k
  · change -(0 * τ) = 0
    ring
  · change 0 / smoothAbs (0 * τ) = 0
    rw [zero_div]
  · change σ * τ * hill 0 = σ * τ
    rw [hill_zero, mul_one]

/-- The second world coordinate of a point of the band vanishes only on the co-core. -/
theorem stripPoint_one_eq_zero_iff {σ s τ : ℝ} : stripPoint σ s τ 1 = 0 ↔ s = 0 := by
  rw [stripPoint_one, div_eq_zero_iff]
  exact or_iff_left (smoothAbs_pos _).ne'

/-- The complement of the co-core of the band in a surface: the points that do not lie on the
segment `x = 0`, `y = 0`, `|z| ≤ 1`. -/
def cocoreCompl (X : Set (EuclideanSpace ℝ (Fin 3))) : Set ↥X :=
  {x | ¬ ((x : EuclideanSpace ℝ (Fin 3)) 0 = 0 ∧ (x : EuclideanSpace ℝ (Fin 3)) 1 = 0 ∧
    |(x : EuclideanSpace ℝ (Fin 3)) 2| ≤ 1)}

/-- The complement of the co-core is open in the surface. -/
theorem isOpen_cocoreCompl (X : Set (EuclideanSpace ℝ (Fin 3))) : IsOpen (cocoreCompl X) := by
  have hc : ∀ k : Fin 3, Continuous fun x : X => (x : EuclideanSpace ℝ (Fin 3)) k := fun k =>
    (EuclideanSpace.proj k).continuous.comp continuous_subtype_val
  have hclosed : IsClosed {x : X | (x : EuclideanSpace ℝ (Fin 3)) 0 = 0 ∧
      (x : EuclideanSpace ℝ (Fin 3)) 1 = 0 ∧ |(x : EuclideanSpace ℝ (Fin 3)) 2| ≤ 1} :=
    (isClosed_eq (hc 0) continuous_const).inter
      ((isClosed_eq (hc 1) continuous_const).inter (isClosed_le (hc 2).abs continuous_const))
  exact hclosed.isOpen_compl

/-- The point of the band depends continuously on its strip coordinates. -/
theorem continuous_stripPoint (σ : ℝ) : Continuous fun q : ℝ × ℝ => stripPoint σ q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  fin_cases k
  · exact (continuous_fst.mul continuous_snd).neg
  · exact continuous_fst.div (Skein.contDiff_smoothAbs.continuous.comp
      (continuous_fst.mul continuous_snd)) fun q => (Skein.smoothAbs_pos _).ne'
  · exact (continuous_const.mul continuous_snd).mul
      (Skein.contDiff_hill.continuous.comp continuous_fst)

end Knot
