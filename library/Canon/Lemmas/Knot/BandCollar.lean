/-
The collar of the co-core of the half-twisted band glued to a Seifert surface.
-/
import Canon.Lemmas.Knot.BandStrip

/-!
# The collar of the co-core of the band

Let `F` be a surface in band position and `Knot.bandSurface F σ` the surface with the
half-twisted band of sign `σ = ± 1` glued in.  The twisted part of the band, the points
`Knot.stripPoint σ s τ` with `|s| < 1`, is an open subset of the surface with the band, and the
strip coordinates identify it with `[-1, 1] × (-1, 1)`.  Reparametrising the second factor by the
line, `s = -(h / (1 + |h|))`, gives an open embedding of `[-1, 1] × ℝ`: a two-sided collar of
the co-core `s = 0` of the band, which is the segment `x = 0`, `y = 0`, `|z| ≤ 1`.

## Main results

* `Knot.IsBandPosition.exists_collar`: the collar.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace Knot

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {i j : Fin n}

/-- The reparametrisation `h ↦ h / (1 + |h|)` of the line takes its values in `(-1, 1)`. -/
theorem abs_div_one_add_abs_lt (h : ℝ) : |h / (1 + |h|)| < 1 := by
  have h1 : 0 < 1 + |h| := by positivity
  rw [abs_div, abs_of_pos h1, div_lt_one h1]
  linarith

/-- The height `h` is recovered from `s = -(h / (1 + |h|))` as `-s / (1 - |s|)`. -/
theorem neg_div_one_sub_abs_neg_div (h : ℝ) :
    -(-(h / (1 + |h|))) / (1 - |(-(h / (1 + |h|)))|) = h := by
  have h1 : 0 < 1 + |h| := by positivity
  rw [neg_neg, abs_neg, abs_div, abs_of_pos h1]
  have h2 : (1 : ℝ) - |h| / (1 + |h|) = 1 / (1 + |h|) := by
    field_simp
    ring
  rw [h2]
  field_simp

/-- Conversely `s` is recovered from `h = -s / (1 - |s|)` as `-(h / (1 + |h|))`, for
`|s| < 1`. -/
theorem neg_div_one_add_abs_neg_div {s : ℝ} (hs : |s| < 1) :
    -((-s / (1 - |s|)) / (1 + |(-s / (1 - |s|))|)) = s := by
  have h1 : 0 < 1 - |s| := by linarith
  rw [abs_div, abs_neg, abs_of_pos h1]
  have h2 : (1 : ℝ) + |s| / (1 - |s|) = 1 / (1 - |s|) := by
    field_simp
    ring
  rw [h2]
  field_simp

/-- **The collar of the co-core.**  The band is a two-sided collar of its co-core: the map
`(τ, h) ↦ stripPoint σ (-(h / (1 + |h|))) τ` is an open embedding of `[-1, 1] × ℝ` into the
surface with the band, and the co-core is the image of the height `0`. -/
theorem IsBandPosition.exists_collar (hpos : IsBandPosition L F i j) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    ∃ Φ : Icc (-1 : ℝ) 1 × ℝ → ↥(bandSurface F σ),
      IsOpenEmbedding Φ ∧
      (∀ z, (Φ z : EuclideanSpace ℝ (Fin 3)) = stripPoint σ (-(z.2 / (1 + |z.2|))) z.1) ∧
      (cocoreCompl (bandSurface F σ))ᶜ = Φ '' {z | z.2 = 0} := by
  have h11 : (-1 : ℝ) ≤ 1 := by norm_num
  -- the points of the twisted part lie in the band inside the ball
  have hband : ∀ z : Icc (-1 : ℝ) 1 × ℝ, stripPoint σ (-(z.2 / (1 + |z.2|))) z.1 ∈
      bandChart '' (crossingBand σ ∩ Skein.standardBall) := by
    intro z
    have h1 := abs_div_one_add_abs_lt z.2
    have h2 : |(z.1 : ℝ)| ≤ 1 := abs_le.2 z.1.2
    refine stripPoint_mem_image hσ h2 ?_
    rw [abs_neg]
    nlinarith [abs_nonneg (z.2 / (1 + |z.2|)), abs_nonneg (z.1 : ℝ)]
  -- the strip coordinates of the points of the twisted part
  have hstrip : ∀ x : ↥(bandSurface F σ),
      |x.1 1 * Skein.smoothAbs (x.1 0)| < 1 → |x.1 0| < 7 → |x.1 1| < 7 → |x.1 2| < 7 →
      ∃ s τ : ℝ, |τ| ≤ 1 ∧ |s| < 1 ∧ x.1 = stripPoint σ s τ := by
    intro x hs h0 h1 h2
    rcases x.2 with hF | hB
    · exfalso
      have hcube : ∀ k, |x.1 k| ≤ 7 := by
        intro k
        fin_cases k
        · exact h0.le
        · exact h1.le
        · exact h2.le
      have hy := hpos.one_le_abs_of_mem hF hcube
      have hk := Skein.one_le_smoothAbs (x.1 0)
      rw [abs_mul, abs_of_pos (Skein.smoothAbs_pos _)] at hs
      nlinarith [abs_nonneg (x.1 1)]
    · obtain ⟨s, τ, hτ, -, hx⟩ := exists_eq_stripPoint hσ hB
      refine ⟨s, τ, hτ, ?_, hx⟩
      rw [hx, stripPoint_one_mul_smoothAbs] at hs
      exact hs
  -- the open set of the twisted part
  have hc : ∀ k : Fin 3, Continuous fun x : ↥(bandSurface F σ) => x.1 k := fun k =>
    (EuclideanSpace.proj k).continuous.comp continuous_subtype_val
  have hcs : Continuous fun x : ↥(bandSurface F σ) => x.1 1 * Skein.smoothAbs (x.1 0) :=
    (hc 1).mul (Skein.contDiff_smoothAbs.continuous.comp (hc 0))
  have hWo : IsOpen {x : ↥(bandSurface F σ) | |x.1 1 * Skein.smoothAbs (x.1 0)| < 1 ∧
      |x.1 0| < 7 ∧ |x.1 1| < 7 ∧ |x.1 2| < 7} :=
    (isOpen_lt hcs.abs continuous_const).and ((isOpen_lt (hc 0).abs continuous_const).and
      ((isOpen_lt (hc 1).abs continuous_const).and (isOpen_lt (hc 2).abs continuous_const)))
  -- the homeomorphism onto the twisted part
  let e : Icc (-1 : ℝ) 1 × ℝ ≃ₜ {x : ↥(bandSurface F σ) |
      |x.1 1 * Skein.smoothAbs (x.1 0)| < 1 ∧ |x.1 0| < 7 ∧ |x.1 1| < 7 ∧ |x.1 2| < 7} :=
    { toFun := fun z => ⟨⟨stripPoint σ (-(z.2 / (1 + |z.2|))) z.1, Or.inr (hband z)⟩, by
        obtain ⟨q, ⟨-, hqB⟩, hq⟩ := hband z
        have h6 := bandChart_image_standardBall_subset ⟨q, hqB, rfl⟩
        rw [hq] at h6
        refine ⟨?_, (h6 0).trans_lt (by norm_num), (h6 1).trans_lt (by norm_num),
          (h6 2).trans_lt (by norm_num)⟩
        show |stripPoint σ (-(z.2 / (1 + |z.2|))) z.1 1 *
          Skein.smoothAbs (stripPoint σ (-(z.2 / (1 + |z.2|))) z.1 0)| < 1
        rw [stripPoint_one_mul_smoothAbs, abs_neg]
        exact abs_div_one_add_abs_lt z.2⟩
      invFun := fun x =>
        (projIcc (-1) 1 h11
          (σ * x.1.1 2 / Skein.hill (x.1.1 1 * Skein.smoothAbs (x.1.1 0))),
          -(x.1.1 1 * Skein.smoothAbs (x.1.1 0)) / (1 - |x.1.1 1 * Skein.smoothAbs (x.1.1 0)|))
      left_inv := by
        intro z
        have hs : |(-(z.2 / (1 + |z.2|)))| < 1 := by
          rw [abs_neg]
          exact abs_div_one_add_abs_lt z.2
        refine Prod.ext ?_ ?_
        · show projIcc (-1) 1 h11 (σ * stripPoint σ (-(z.2 / (1 + |z.2|))) z.1 2 /
            Skein.hill (stripPoint σ (-(z.2 / (1 + |z.2|))) z.1 1 *
              Skein.smoothAbs (stripPoint σ (-(z.2 / (1 + |z.2|))) z.1 0))) = z.1
          rw [stripPoint_one_mul_smoothAbs, stripPoint_two_div_hill hσ hs]
          exact projIcc_of_mem h11 z.1.2
        · show -(stripPoint σ (-(z.2 / (1 + |z.2|))) z.1 1 *
            Skein.smoothAbs (stripPoint σ (-(z.2 / (1 + |z.2|))) z.1 0)) /
            (1 - |stripPoint σ (-(z.2 / (1 + |z.2|))) z.1 1 *
              Skein.smoothAbs (stripPoint σ (-(z.2 / (1 + |z.2|))) z.1 0)|) = z.2
          rw [stripPoint_one_mul_smoothAbs]
          exact neg_div_one_sub_abs_neg_div z.2
      right_inv := by
        rintro ⟨x, hxs, hx0, hx1, hx2⟩
        obtain ⟨s, τ, hτ, hs, hx⟩ := hstrip x hxs hx0 hx1 hx2
        refine Subtype.ext (Subtype.ext ?_)
        show stripPoint σ (-((-(x.1 1 * Skein.smoothAbs (x.1 0)) /
            (1 - |x.1 1 * Skein.smoothAbs (x.1 0)|)) /
            (1 + |(-(x.1 1 * Skein.smoothAbs (x.1 0)) /
              (1 - |x.1 1 * Skein.smoothAbs (x.1 0)|))|)))
          (projIcc (-1) 1 h11
            (σ * x.1 2 / Skein.hill (x.1 1 * Skein.smoothAbs (x.1 0))) : ℝ) = x.1
        rw [hx, stripPoint_one_mul_smoothAbs, stripPoint_two_div_hill hσ hs,
          neg_div_one_add_abs_neg_div hs, projIcc_of_mem h11 (abs_le.1 hτ)]
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        have h1 : Continuous fun z : Icc (-1 : ℝ) 1 × ℝ =>
            ((-(z.2 / (1 + |z.2|)), (z.1 : ℝ)) : ℝ × ℝ) := by
          refine Continuous.prodMk (Continuous.neg (continuous_snd.div
            (continuous_const.add continuous_snd.abs) fun z => ?_))
            (continuous_subtype_val.comp continuous_fst)
          positivity
        exact (continuous_stripPoint σ).comp h1
      continuous_invFun := by
        have hcW : ∀ k : Fin 3, Continuous fun x : {x : ↥(bandSurface F σ) |
            |x.1 1 * Skein.smoothAbs (x.1 0)| < 1 ∧ |x.1 0| < 7 ∧ |x.1 1| < 7 ∧
              |x.1 2| < 7} => x.1.1 k := fun k => (hc k).comp continuous_subtype_val
        have hcsW : Continuous fun x : {x : ↥(bandSurface F σ) |
            |x.1 1 * Skein.smoothAbs (x.1 0)| < 1 ∧ |x.1 0| < 7 ∧ |x.1 1| < 7 ∧
              |x.1 2| < 7} => x.1.1 1 * Skein.smoothAbs (x.1.1 0) :=
          hcs.comp continuous_subtype_val
        refine Continuous.prodMk (continuous_projIcc.comp ((continuous_const.mul (hcW 2)).div
          (Skein.contDiff_hill.continuous.comp hcsW) fun x => ?_))
          (hcsW.neg.div (continuous_const.sub hcsW.abs) fun x => ?_)
        · exact (Skein.hill_pos_iff.2 x.2.1).ne'
        · have := x.2.1
          linarith }
  refine ⟨fun z => (e z : ↥(bandSurface F σ)),
    hWo.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, fun z => rfl, ?_⟩
  ext x
  constructor
  · intro hx
    have hx' : x.1 0 = 0 ∧ x.1 1 = 0 ∧ |x.1 2| ≤ 1 := not_not.1 hx
    rcases x.2 with hF | hB
    · exfalso
      have hcube : ∀ k, |x.1 k| ≤ 7 := by
        intro k
        fin_cases k
        · simp [hx'.1]
        · simp [hx'.2.1]
        · exact hx'.2.2.trans (by norm_num)
      have hy := hpos.one_le_abs_of_mem hF hcube
      rw [hx'.2.1, abs_zero] at hy
      linarith
    · obtain ⟨s, τ, hτ, -, hxs⟩ := exists_eq_stripPoint hσ hB
      have hs : s = 0 := by
        have h1 := hx'.2.1
        rw [hxs] at h1
        exact stripPoint_one_eq_zero_iff.1 h1
      refine ⟨(⟨τ, abs_le.1 hτ⟩, 0), rfl, Subtype.ext ?_⟩
      show stripPoint σ (-((0 : ℝ) / (1 + |(0 : ℝ)|))) τ = x.1
      rw [hxs, hs, zero_div, neg_zero]
  · rintro ⟨z, hz, rfl⟩
    have hz0 : z.2 = 0 := hz
    have hval : ((e z : ↥(bandSurface F σ)) : EuclideanSpace ℝ (Fin 3)) =
        !₂[0, 0, σ * (z.1 : ℝ)] := by
      show stripPoint σ (-(z.2 / (1 + |z.2|))) z.1 = _
      rw [hz0, zero_div, neg_zero, stripPoint_zero_left]
    refine not_not.2 ⟨?_, ?_, ?_⟩
    · rw [hval]
      rfl
    · rw [hval]
      rfl
    · rw [hval]
      show |σ * (z.1 : ℝ)| ≤ 1
      have h2 : |(z.1 : ℝ)| ≤ 1 := abs_le.2 z.1.2
      have hσ1 : |σ| = 1 := by
        rcases hσ with rfl | rfl <;> simp
      rw [abs_mul, hσ1, one_mul]
      exact h2

end Knot
