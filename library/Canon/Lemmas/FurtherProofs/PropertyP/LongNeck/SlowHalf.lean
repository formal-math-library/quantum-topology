/-
The map which stops on the neck of a half.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Half

/-!
# The neck of a half is contracted

A smooth map of a half to itself contracts its neck to a slice.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_slowMap`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- **The neck is contracted** to the slice at the time `1 / 2`. -/
theorem exists_slowMap (L : TwistedHalf f A c) : ∃ κ : L.toPiece → L.toPiece,
    ContMDiff (𝓡 4) (𝓡 4) ∞ κ ∧ (∀ (g : Fin 2 → ℤˣ) x, κ (g • x) = g • κ x) ∧
      (∀ x, L.neckTime x ≤ 1 / 4 → κ x = x) ∧
        ∀ t y, 1 / 2 ≤ t → κ (L.neck (t, y)) = L.neck (1 / 2, y) := by
  classical
  have hL := L.isProductEnd
  have hs := L.isNeckTimeFunction.contMDiff
  let h (t : ℝ) : ℝ := t + (1 / 2 - t) * Real.smoothTransition (4 * t - 1)
  have hh : ContDiff ℝ ∞ h := contDiff_id.add ((contDiff_const.sub contDiff_id).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have h0 {t : ℝ} (ht : 0 < t) : 0 < h t := by
    have h1 := Real.smoothTransition.nonneg (4 * t - 1)
    have h2 := Real.smoothTransition.le_one (4 * t - 1)
    rcases h2.lt_or_eq with h2 | h2
    · simp only [h]
      nlinarith
    · simp only [h, h2]
      linarith
  have h1 {t : ℝ} (ht : t ≤ 1 / 4) : h t = t := by
    simp only [h, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * t - 1 ≤ 0), mul_zero,
      add_zero]
  have h2 {t : ℝ} (ht : 1 / 2 ≤ t) : h t = 1 / 2 := by
    simp only [h, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * t - 1)]
    ring
  let κ (x : L.toPiece) : L.toPiece :=
    if 0 < L.neckTime x then L.neck (h (L.neckTime x), (L.neck.symm x).2) else x
  have hκ {t : ℝ} (ht : 0 < t) (y) : κ (L.neck (t, y)) = L.neck (h t, y) := by
    have h3 : L.neckTime (L.neck (t, y)) = t := hL.height (t, y) ht
    simp only [κ, h3, if_pos ht, L.neck.left_inv (hL.mem_source (p := (t, y)) ht)]
  have hκ1 (x) (hx : L.neckTime x ≤ 1 / 4) : κ x = x := by
    rcases le_or_gt (L.neckTime x) 0 with h3 | h3
    · exact if_neg h3.not_gt
    · obtain ⟨y, hy⟩ := hL.isNeckEnd.exists_eq x h3
      rw [← hy, hκ h3, h1 hx]
  refine ⟨κ, fun x => ?_, fun g x => ?_, hκ1, fun t y ht => ?_⟩
  · rcases le_or_gt (L.neckTime x) 0 with h3 | h3
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hs.continuous.continuousAt.eventually (gt_mem_nhds (h3.trans_lt
        (by norm_num : (0 : ℝ) < 1 / 4)))] with y hy using hκ1 y hy.le
    · have hx : x ∈ L.neck.target := hL.target_eq.superset h3
      have h4 := hL.contMDiffOn_symm.contMDiffAt (L.neck.open_target.mem_nhds hx)
      refine ((hL.contMDiffAt (p := (h (L.neckTime x), (L.neck.symm x).2)) (h0 h3)).comp x
        ((hh.contMDiff.contMDiffAt.comp x hs.contMDiffAt).prodMk
          (contMDiffAt_snd.comp x h4))).congr_of_eventuallyEq ?_
      filter_upwards [hs.continuous.continuousAt.eventually (lt_mem_nhds h3)] with y hy
        using if_pos hy
  · rcases le_or_gt (L.neckTime x) 0 with h3 | h3
    · rw [hκ1 x (h3.trans (by norm_num)), hκ1 _ ((L.isNeckTimeFunction.smul g x).trans_le
        (h3.trans (by norm_num)))]
    · obtain ⟨y, hy⟩ := hL.isNeckEnd.exists_eq x h3
      rw [← hy, ← hL.smul g _ y h3, hκ h3, hκ h3, hL.smul g _ y (h0 h3)]
  · rw [hκ (by linarith), h2 ht]

end FurtherProofs.PropertyP.TwistedHalf
