/-
Curves near the maps of framed pieces.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndWeight
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Family
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Pairs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarMap

/-!
# Curves of pieces

If the linearised equation of a map is invertible with given bounds and the map is nearly
holomorphic, there is a holomorphic curve near it on which the added equations are zero.

## Main results

* `KnotContact.Gluing.exists_isNearCurve`: these curves exist.
-/

open MeasureTheory Set

namespace KnotContact.Gluing

open Compactness (Target IsFamily IsLagrangianCone)
open ScaledHalfPlane (area)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase}

/-- **Framed pieces that are nearly holomorphic have curves near them.** -/
theorem exists_isNearCurve {U Q : Type} [Fintype U] [DecidableEq U] [Fintype Q] (h𝒯 : IsFamily 𝒯)
    (hL : IsLagrangianCone L) (hN : IsRetraction L N) (n : ℕ) (C M : ℝ) {δ ε : ℝ} (hδ : 0 ≤ δ)
    (hε : 0 < ε) : ∃ s > 0, ∀ P : Piece U Q, P.IsFramed 𝒯 L N n C M (endWeight P.marks δ δ) →
      -Complex.I ∈ P.marks → eLpNorm (defect N P.target.acs P.marks P.map) 4
        (area P.marks (endWeight P.marks δ δ)) ≤ ENNReal.ofReal s →
      ∃ v q g, P.IsNearCurve L N ε v q g := by
  have hκ : 0 < (2 * (1 + ‖-Complex.I‖))⁻¹ ^ δ := by positivity
  obtain ⟨ρ, hρ, s, hs, M', hfam⟩ := exists_family (U := U) (Q := Q) h𝒯 hL hN n hκ C M
  obtain ⟨ρ₁, hρ₁, hcurve⟩ := exists_isCurve_of_isNearby h𝒯 hL hN C hκ
  refine ⟨min s (min ε ρ₁ / (|M'| + 1)), by positivity, fun P hP hI hdef => ?_⟩
  have hM' : M' * min s (min ε ρ₁ / (|M'| + 1)) ≤ min ε ρ₁ := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self M') (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg M')).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [lt_min hε hρ₁]
  have hw : ∀ z ∈ upperHalf \ P.marks, (2 * (1 + ‖-Complex.I‖))⁻¹ ^ δ ≤ endWeight P.marks δ δ z :=
    fun z hz => le_endWeight hI hδ hz.2
  obtain ⟨v, q, hvq, -⟩ := hfam P.target hP.mem P.marks P.punctures _ P.map P.motion P.form
    hP.isAdmissible hP.isInvertible hP.isBoundedMap hw hP.isMotion (fun a ha =>
      Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, Complex.ofReal_im a⟩, Complex.ofReal_re a⟩)
    hP.norm_part_le hP.eLpNorm_part_le (hdef.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  obtain ⟨h1, h2, -, h3⟩ := hvq 0 (by simpa using hs.le)
  obtain ⟨h4, h5⟩ := h3 _ (by rw [norm_zero]; positivity) hdef
  obtain ⟨g, h6, h7, h8, h9⟩ := hcurve P.target hP.mem P.marks P.punctures _ P.map P.motion (v 0)
    (q 0) hP.isAdmissible.isMarking hP.isAdmissible.isWeight hw hP.isBoundedMap hP.isMotion
    { h1 with
      norm_le := fun z hz => (h4 z hz).trans (hM'.trans (min_le_right _ _))
      norm_part_le := fun z => (h5 z).trans (hM'.trans (min_le_right _ _)) }
  exact ⟨v 0, q 0, g, {
    norm_le := fun z hz => (h4 z hz).trans (hM'.trans (min_le_left _ _))
    norm_part_le := fun z => (h5 z).trans (hM'.trans (min_le_left _ _))
    form_eq_zero := h2
    map_eq := h6
    isCurve := h7
    tendsto := h8
    tendsto_top := h9 }⟩

end KnotContact.Gluing
