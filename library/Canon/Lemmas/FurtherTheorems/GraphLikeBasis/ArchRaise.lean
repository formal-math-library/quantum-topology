/-
A strip round a hole raised beside the hole.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ArchGraph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The strip round a hole, raised beside the hole

A vertical diffeomorphism of the plane fixes the line `y = 4` and all points over the middle of the
hole and carries the axis, beside the hole, to the line `y = 1`.  A chart at the rim composed with
it is again one, so the loop round the new hole may be taken with its ends at this line.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.archRaise`: the diffeomorphism.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsArchSite.comp_archRaise`: the new chart.
* `FurtherTheorems.GraphLikeBasis.archRaise_mem_of_archDisc`,
  `FurtherTheorems.GraphLikeBasis.archRaise_mem_of_archStrip`: where the disc and the strip go.
-/

open scoped Manifold ContDiff
open Set Function Real

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- The height to which the axis is raised: `0` over the hole and `1` beside it. -/
def archStep (x : ℝ) : ℝ := smoothTransition (25 * ((x - 3) ^ 2 - 53 / 50))

theorem archStep_mem (x : ℝ) : archStep x ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem archStep_eq_zero {x : ℝ} (hx : (x - 3) ^ 2 ≤ 53 / 50) : archStep x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem archStep_eq_one {x : ℝ} (hx : 11 / 10 ≤ (x - 3) ^ 2) : archStep x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem contDiff_archStep : ContDiff ℝ ∞ archStep :=
  smoothTransition.contDiff.comp (by fun_prop)

/-- The plane raised beside the hole. -/
def archRaise : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) where
  toFun p := (p.1, p.2 + archStep p.1 * (4 - p.2) / 4)
  invFun p := (p.1, 4 - (4 - p.2) / (1 - archStep p.1 / 4))
  left_inv p := Prod.ext rfl (by
    have := (archStep_mem p.1).2
    show 4 - (4 - (p.2 + archStep p.1 * (4 - p.2) / 4)) / (1 - archStep p.1 / 4) = p.2
    rw [show 4 - (p.2 + archStep p.1 * (4 - p.2) / 4) = (4 - p.2) * (1 - archStep p.1 / 4) by ring,
      mul_div_cancel_right₀ _ (by linarith), sub_sub_cancel])
  right_inv p := Prod.ext rfl (by
    have h := div_mul_cancel₀ (4 - p.2) (b := 1 - archStep p.1 / 4)
      (by linarith [(archStep_mem p.1).2])
    show 4 - (4 - p.2) / (1 - archStep p.1 / 4) +
      archStep p.1 * (4 - (4 - (4 - p.2) / (1 - archStep p.1 / 4))) / 4 = p.2
    linear_combination -h)
  contMDiff_toFun := ContDiff.contMDiff (contDiff_fst.prodMk (contDiff_snd.add
    (((contDiff_archStep.comp contDiff_fst).mul (contDiff_const.sub contDiff_snd)).div_const _)))
  contMDiff_invFun := ContDiff.contMDiff (contDiff_fst.prodMk (contDiff_const.sub
    ((contDiff_const.sub contDiff_snd).div (contDiff_const.sub
      ((contDiff_archStep.comp contDiff_fst).div_const _)) fun p => by
        have := (archStep_mem p.1).2
        show 1 - archStep p.1 / 4 ≠ 0
        linarith)))

theorem archRaise_apply (p : ℝ × ℝ) :
    archRaise p = (p.1, p.2 + archStep p.1 * (4 - p.2) / 4) := rfl

@[simp]
theorem archRaise_four (x : ℝ) : archRaise (x, 4) = (x, 4) := by
  simp [archRaise_apply]

/-- The hole keeps its middle. -/
theorem archRaise_centre : archRaise (3, 0) = (3, 0) := by
  simp [archRaise_apply, archStep_eq_zero (show ((3 : ℝ) - 3) ^ 2 ≤ 53 / 50 by norm_num)]

/-- The height of a point outside the hole and nearly over its middle. -/
theorem le_of_le_sq_add_sq {x y : ℝ} (hy : 0 ≤ y) (hx : x ^ 2 < 11 / 10)
    (h : 25 / 16 ≤ x ^ 2 + y ^ 2) : 17 / 25 ≤ y := by
  nlinarith

/-- The disc goes above the line `y = 1` beside the hole and stays above the hole. -/
theorem archRaise_mem_of_archDisc {p : ℝ × ℝ} (hp : p ∈ archDisc) :
    |(archRaise p).1 - 3| ≤ 3 / 2 ∧
      (archRaise p).2 ∈ Icc ((1 + archStep (archRaise p).1) / 2) 4 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  obtain ⟨hb0, hb1⟩ := archStep_mem p.1
  simp only [archRaise_apply]
  refine ⟨by linarith, ?_, by nlinarith⟩
  rcases le_or_gt (11 / 10) ((p.1 - 3) ^ 2) with h | h
  · rw [archStep_eq_one h]
    linarith
  · have := le_of_le_sq_add_sq h1 h h4
    nlinarith

/-- The strip goes below the line `y = 1` beside the hole and stays below the hole. -/
theorem archRaise_mem_of_archStrip {p : ℝ × ℝ}
    (hp : p ∈ archStrip '' (Icc 0 1 ×ˢ Icc (-1) 1)) :
    |(archRaise p).1 - 3| ≤ 11 / 8 ∧
      (archRaise p).2 ∈ Icc (-(3 / 2)) (-(1 / 2) + 3 * archStep (archRaise p).1 / 2) := by
  rw [image_archStrip] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨hb0, hb1⟩ := archStep_mem p.1
  simp only [archRaise_apply]
  have h4 : -(11 / 8) ≤ p.2 := by nlinarith [sq_nonneg (p.1 - 3)]
  refine ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) (by norm_num), by nlinarith, ?_⟩
  rcases le_or_gt (11 / 10) ((p.1 - 3) ^ 2) with h | h
  · rw [archStep_eq_one h]
    linarith
  · have := le_of_le_sq_add_sq (neg_nonneg.2 h1) h (by rwa [neg_sq])
    nlinarith

/-- The strip and the disc stay outside the hole. -/
theorem le_archRaise {p : ℝ × ℝ} (hp : 25 / 16 ≤ (p.1 - 3) ^ 2 + p.2 ^ 2) :
    53 / 50 ≤ ((archRaise p).1 - 3) ^ 2 + (archRaise p).2 ^ 2 := by
  simp only [archRaise_apply]
  rcases le_or_gt (53 / 50) ((p.1 - 3) ^ 2) with h | h
  · linarith [sq_nonneg (p.2 + archStep p.1 * (4 - p.2) / 4)]
  · rw [archStep_eq_zero h.le]
    norm_num
    linarith

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : Skein.StripGraph F nV nE} {h : Fin nE × Bool} {ρ : F → ℝ} {X : ℝ × ℝ → F}

/-- A chart at the rim, raised beside the hole, is a chart at the rim. -/
theorem IsRimChart.comp_archRaise (hX : IsRimChart ρ X) : IsRimChart ρ (X ∘ archRaise) where
  isLocalDiffeomorph x := IsLocalDiffeomorphAt.comp _ _ (hg := hX.isLocalDiffeomorph _)
    (hf := archRaise.isLocalDiffeomorph x)
  injective := hX.injective.comp archRaise.injective
  eq_zero x := by rw [comp_apply, archRaise_four, hX.eq_zero]
  deriv_pos x y := by
    have h1 := (archStep_mem x).2
    have h2 := hX.deriv_pos x (y + archStep x * (4 - y) / 4)
    have h3 : HasDerivAt (fun y => y + archStep x * (4 - y) / 4) (1 + archStep x * -1 / 4) y :=
      (hasDerivAt_id' y).add ((((hasDerivAt_id' y).const_sub 4).const_mul _).div_const 4)
    have h4 := ((differentiableAt_of_deriv_ne_zero h2.ne').hasDerivAt.comp y h3).deriv
    exact h4 ▸ mul_pos h2 (by linarith)

/-- The site of the new loop with its ends raised beside the hole. -/
theorem IsArchSite.comp_archRaise (hs : IsArchSite G h ρ X) :
    IsArchSite G h ρ (X ∘ archRaise) where
  isRimChart := hs.isRimChart.comp_archRaise
  card_eq_one_iff := hs.card_eq_one_iff
  nonneg := hs.nonneg
  end_eq := by simpa using hs.end_eq
  le_of_mem x hx := hs.le_of_mem x (by simpa using hx)

end FurtherTheorems.GraphLikeBasis
