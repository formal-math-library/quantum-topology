/-
The band carried to the straight born annulus.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Twist
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Ends.SheetPoints

/-!
# The straightened band

A map that moves the parallels over the born arc by the profile of the band carries the band
beside the strand onto the straight born annulus, with the parallel field.

## Main results

* `Lasagna.TwistModel.image_band`: **the band becomes the straight annulus**.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet BornSphere

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {T : Knot.Tube L} {a : Strand k} {Φ : ℂ → ℂ} {p₀ q₀ : ℤ}

theorem bandProfile_three_fifths : bandProfile (3 / 5) = 3 / 5 := by
  rw [bandProfile_eq_growth le_rfl (by norm_num), bornGrowth_of_le le_rfl]

/-- The lane points of the band. -/
theorem mem_window_bandFn {ρ t x : ℝ} (hρ : ρ ∈ Icc (1 / 2 : ℝ) 1) :
    lanePoint ρ a.direction t x ∈ window bandFn ↔ 3 / 5 ≤ ρ ∧ x ∈ Icc (0 : ℝ) 1 ∧
      Real.sin (Real.pi * pairArg a.direction x) = bornBend (4 * (1 - bornGrowth ρ)) := by
  have hn := norm_lanePoint (show ρ ≤ 2 by linarith [hρ.2]) a.direction t x
  have hlag : bornLag (‖(lanePoint ρ a.direction t x).1‖ ^ 2) =
      bornBend (4 * (1 - bornGrowth ρ)) := by
    rw [bornLag, hn, root_of_le (by nlinarith [hρ.2]), Real.sqrt_sq (by linarith [hρ.2]),
      sub_sub_cancel]
  have hl : 0 ≤ bornBend (4 * (1 - bornGrowth ρ)) := bornBend_nonneg _
  rw [sin_pairArg a.direction_eq]
  have hD : (0 : ℝ) < 1 - 2 * (x * (1 - x)) := by nlinarith [sq_nonneg (x - 1 / 2)]
  constructor
  · rintro ⟨h0, -⟩
    obtain ⟨h1, hx, -, he⟩ := bandFn_eq_zero h0
    rw [hlag] at he
    change x * (1 - x) = _ at he
    rw [hn] at h1
    refine ⟨by linarith, hx, ?_⟩
    rw [div_eq_iff hD.ne', he]
    set l := bornBend (4 * (1 - bornGrowth ρ))
    have : 1 + l ≠ 0 := by linarith
    field_simp
    ring
  · rintro ⟨h1, hx, he⟩
    refine ⟨bandFn_of_depth (by rw [hn]; linarith) ?_,
      (lane_iff a.direction_eq).2 ⟨t, ρ, hρ, rfl⟩⟩
    rw [hlag]
    show x * (1 - x) = _
    rw [div_eq_iff hD.ne'] at he
    rw [eq_div_iff (by positivity)]
    linear_combination he

/-- **The band becomes the straight annulus.** -/
theorem image_band (hΦ : IsPairChart a Φ) {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hF : ∀ x ∈ Icc (0 : ℝ) 1, MovesBy T F bandProfile a.1 (Φ x)) :
    F '' (endPiece a Φ p₀ q₀ bandFn).points T = straightAnnulus T k a.1 ∧
      tangentMap (𝓡 4) (𝓡 4) F '' (endPiece a Φ p₀ q₀ bandFn).normal T =
        straightField T k a.1 := by
  set P := endPiece a Φ p₀ q₀ bandFn
  have hpoint : ∀ ρ t x, ρ ≤ 1 →
      sheetMap T P.idx P.dir P.coord (lift (lanePoint ρ a.direction t x)) =
        ρ • (T a.1 (t, Φ x) : EuclideanSpace ℝ (Fin 4)) := fun ρ t x h =>
    sheetMap_lanePoint (P := P) a.direction_eq (by linarith) t x
  have hfield : ∀ ρ t x, ρ ∈ Icc (1 / 2 : ℝ) 1 → x ∈ Icc (0 : ℝ) 1 →
      P.fieldAt T (lanePoint ρ a.direction t x) =
        radialField ρ (T.parallelField (Φ x) Complex.I a.1 t) := fun ρ t x hρ hx => by
    have hv : P.field (lanePoint ρ P.dir t x) = (0, laneVec Φ x) := by
      show cutBaseField Φ p₀ q₀ (lanePoint ρ a.direction t x) = _
      rw [cutBaseField, show (lanePoint ρ a.direction t x).2 = x from rfl,
        rise_eq_one (a := -(3 / 4)) (by norm_num) (by linarith [hx.1])]
      simp
    refine (Piece.fieldAt_lanePoint (P := P) a.direction_eq hΦ.contDiff (by linarith [hρ.1])
      (by linarith [hρ.2]) hv).trans ?_
    rw [show P.coord = Φ from rfl, show P.idx = a.1 from rfl, fderiv_laneVec hΦ.det_ne x]
  have harc : ∀ x ∈ Icc (0 : ℝ) 1, Φ x = bornArc k a.1 (pairArg a.direction x) := hΦ.apply_ofReal
  -- the two directions
  have hfwd : ∀ q ∈ window bandFn, ∃ t, ∃ ρ ∈ Icc (1 / 2 : ℝ) 1, ∃ x ∈ Icc (0 : ℝ) 1,
      q = lanePoint ρ a.direction t x ∧ bandProfile ρ ∈ Icc (3 / 4 : ℝ) 1 ∧
        Real.sin (Real.pi * pairArg a.direction x) = bornBend (4 * (1 - bandProfile ρ)) :=
    fun q hq => by
    obtain ⟨t, ρ, hρ, e⟩ := (lane_iff a.direction_eq).1 hq.2
    rw [e] at hq
    obtain ⟨h1, hx, hs⟩ := (mem_window_bandFn hρ).1 hq
    rw [← bornBend_bandProfile h1 hρ.2] at hs
    have hm : StrictMono bandProfile := strictMono_of_deriv_pos deriv_bandProfile_pos
    refine ⟨t, ρ, hρ, q.2, hx, e, ⟨?_, ?_⟩, hs⟩
    · by_contra hc
      rw [not_le] at hc
      have h := Real.sin_le_one (Real.pi * pairArg a.direction q.2)
      rw [hs, bornBend_eq_self (by linarith)] at h
      linarith
    · rw [← isBallProfile_bandProfile.one]
      exact hm.monotone hρ.2
  have hbwd : ∀ ρ' ∈ Icc (3 / 4 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      Real.sin (Real.pi * s) = bornBend (4 * (1 - ρ')) → ∀ t,
      ∃ ρ ∈ Icc (1 / 2 : ℝ) 1, ∃ x ∈ Icc (0 : ℝ) 1, lanePoint ρ a.direction t x ∈ window bandFn ∧
        bandProfile ρ = ρ' ∧ pairArg a.direction x = s := fun ρ' hρ' s hs hsin t => by
    obtain ⟨ρ, hρ, rfl⟩ := intermediate_value_Icc (show (3 / 5 : ℝ) ≤ 1 by norm_num)
      contDiff_bandProfile.continuous.continuousOn (show ρ' ∈ Icc (bandProfile (3 / 5))
        (bandProfile 1) by
          rw [bandProfile_three_fifths, isBallProfile_bandProfile.one]
          exact ⟨by linarith [hρ'.1], hρ'.2⟩)
    obtain ⟨x, hx, rfl⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1)
      (contDiff_pairArg (d := a.direction)).continuous.continuousOn
      (show s ∈ uIcc (pairArg a.direction 0) (pairArg a.direction 1) by
        rcases a.direction_eq with h | h <;> simp [pairArg_zero, pairArg_one, h, uIcc_of_le,
          uIcc_of_ge] <;> exact hs)
    rw [uIcc_of_le zero_le_one] at hx
    have hρI : ρ ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hρ.1], hρ.2⟩
    exact ⟨ρ, hρI, x, hx, (mem_window_bandFn hρI).2 ⟨hρ.1, hx,
      by rw [← bornBend_bandProfile hρ.1 hρ.2]; exact hsin⟩, rfl, rfl⟩
  constructor
  · ext y
    simp only [Piece.points, mem_image, exists_exists_and_eq_and, straightAnnulus, mem_ofPred_eq]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨t, ρ, hρ, x, hx, rfl, hρ', hs⟩ := hfwd q hq
      refine ⟨t, _, hρ', _, pairArg_mem_Icc a.direction_eq hx.1 hx.2, hs, ?_⟩
      rw [hpoint ρ t x hρ.2, (hF x hx t 0 ρ (by linarith [hρ.1])).1, harc x hx]
    · rintro ⟨t, ρ', hρ', s, hs, hsin, rfl⟩
      obtain ⟨ρ, hρ, x, hx, hq, rfl, rfl⟩ := hbwd ρ' hρ' s hs hsin t
      refine ⟨_, hq, ?_⟩
      rw [hpoint ρ t x hρ.2, (hF x hx t 0 ρ (by linarith [hρ.1])).1, harc x hx]
  · ext y
    simp only [Piece.normal, mem_image, exists_exists_and_eq_and, straightField, mem_ofPred_eq]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨t, ρ, hρ, x, hx, rfl, hρ', hs⟩ := hfwd q hq
      refine ⟨t, _, hρ', _, pairArg_mem_Icc a.direction_eq hx.1 hx.2, hs, ?_⟩
      rw [hfield ρ t x hρ hx, (hF x hx t Complex.I ρ (by linarith [hρ.1])).2, harc x hx]
    · rintro ⟨t, ρ', hρ', s, hs, hsin, rfl⟩
      obtain ⟨ρ, hρ, x, hx, hq, rfl, rfl⟩ := hbwd ρ' hρ' s hs hsin t
      refine ⟨_, hq, ?_⟩
      rw [hfield ρ t x hρ hx, (hF x hx t Complex.I ρ (by linarith [hρ.1])).2, harc x hx]

end Lasagna.TwistModel

end
