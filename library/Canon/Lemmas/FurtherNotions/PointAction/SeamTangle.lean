/-
The two halves of a framed link that crosses the seam of a gluing in straight strips.
-/
import Canon.Lemmas.FurtherNotions.PointAction.SideTangle
import Canon.Lemmas.Skein.CableInvariance
import Canon.Lemmas.WRT.PointStateSpace.TangleGluing

/-!
# Cutting a framed link at a seam

A framed link of a gluing of two bordisms, which crosses the seam in the straight strands of the
cables of banded points with the same face up, is the union of two tangles at these points.  This is
the converse of `WRT.BandedPoints.IsTangle.exists_framedLink_union`.

## Main definitions

* `FurtherNotions.PointAction.RunsThrough P B J`: the framed link `J` runs through the banded points `P`
  of the surface at the height zero of `B` in straight strips.

## Main results

* `FurtherNotions.PointAction.RunsThrough.isTangle_left`,
  `FurtherNotions.PointAction.RunsThrough.isTangle_right`: the two halves.
-/

open scoped Manifold ContDiff
open BordismB Function Manifold Set Skein WRT

noncomputable section

namespace FurtherNotions.PointAction

/-- The framed link `J` *runs through* the banded points `P` of the surface at the height zero of
the map `B`: near this height it consists of the straight strands of the cables of `P`, and every
strand is a lengthwise piece of a band, all bands having the same face up. -/
def RunsThrough {S : ExtendedSurface} (P : BandedPoints S) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (B : ℝ × S.surface.carrier → X) (J : Set X) :
    Prop :=
  ∃ ε : ℝ, 0 < ε ∧ (∀ x, |x| < ε → ∀ y, B (x, y) ∈ J ↔ y ∈ P.cableSet) ∧
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → X), IsBandFamily (𝓡∂ (2 + 1)) b ∧ J = bandSet b ∧
      ∀ k, ∃ i τ v g, 0 < v * g ∧ |g| = 1 ∧ ∀ x ∈ Icc (-ε) ε, ∀ s ∈ Icc (-1 : ℝ) 1,
        b i (τ + v * x, g * s) = B (x, P.cable k s)

variable {S : ExtendedSurface} {P : BandedPoints S} {M R : ClosedOrientedManifold 2}
  {W₁ : BordismB M S.surface} {W₂ : BordismB S.surface R} {X : BordismB M R}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} {J : Set X.carrier}

/-- **The half before the seam is a tangle.** -/
theorem RunsThrough.isTangle_left (hJ : RunsThrough P (bicollar W₁ W₂ j₁ j₂) J)
    (h : IsGluing W₁ W₂ X j₁ j₂) : P.IsTangle W₁.outCollar (j₁ ⁻¹' J) := by
  obtain ⟨ε, hε, hJε, n, b, hb, rfl, hstrip⟩ := hJ
  choose i τ v g hvg hg hb' using hstrip
  have h0I : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hc : CrossesSeam j₁ W₁.outCollar P.cable b i τ (fun k => -v k) g ε := by
    refine ⟨hε, fun k => ?_, hg, fun k x hx s hs => ?_, fun k x hx => ?_, fun i' x t ht y hy => ?_⟩
    · rw [neg_mul]
      exact neg_neg_of_pos (hvg k)
    · rw [neg_mul, ← mul_neg, hb' k _ ⟨neg_le_neg hx.2, by linarith [hx.1]⟩ s hs,
        IsGluing.bicollar_of_nonpos (neg_nonpos.2 hx.1), neg_neg]
    · have h1 := hb' k x ⟨by linarith [hx.1], hx.2⟩ 0 h0I
      rw [mul_zero, h.bicollar_of_nonneg hx.1.le] at h1
      rw [neg_mul, sub_neg_eq_add, h1]
      rintro ⟨w, hw⟩
      obtain ⟨y, -, hy⟩ := (h.eq_iff _ _).1 hw
      have h2 := congrArg (fun q => halfLineCoord q.1) (W₂.injective_inCollar hy)
      simp only [halfLineCoord_mk_of_nonneg hx.1.le, halfLineCoord_mk_of_nonneg le_rfl] at h2
      exact hx.1.ne' h2
    · refine (hJε 0 (by simpa using hε) y).1 ?_
      rw [IsGluing.bicollar_of_nonpos le_rfl, neg_zero, ← hy]
      exact ⟨i', x, t, ht, rfl⟩
  refine .of_outCollar (hc.isRelLink_preimage hb P.contMDiffOn_cable
    (fun _ _ _ ht _ ht' => BandedPoints.cable_eq_cable ht ht') h.injective_left h.contMDiff_left
    (isCompact_range h.contMDiff_left.continuous).isClosed W₁.isCollarMap_outCollar
    h.isLocalDiffeomorphAt_left h.left_mem_boundary_iff) hε fun q hq => ?_
  have h1 := hJε (-halfLineCoord q.1) (by rwa [abs_neg, abs_of_nonneg (halfLineCoord_nonneg _)]) q.2
  rwa [IsGluing.bicollar_of_nonpos (neg_nonpos.2 (halfLineCoord_nonneg _)), neg_neg,
    halfLineMk_coord] at h1

/-- **The half after the seam is a tangle.** -/
theorem RunsThrough.isTangle_right (hJ : RunsThrough P (bicollar W₁ W₂ j₁ j₂) J)
    (h : IsGluing W₁ W₂ X j₁ j₂) : P.IsTangle W₂.inCollar (j₂ ⁻¹' J) := by
  obtain ⟨ε, hε, hJε, n, b, hb, rfl, hstrip⟩ := hJ
  choose i τ v g hvg hg hb' using hstrip
  have h0I : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hset : bandSet (fun i p => b i (p.1, -1 * p.2)) = bandSet b := by
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, -1 * t, by simpa using ht, rfl⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, -1 * t, by simpa using ht, by simp⟩
  have hc : CrossesSeam j₂ W₂.inCollar P.cable (fun i p => b i (p.1, -1 * p.2)) i τ v
      (fun k => -g k) ε := by
    refine ⟨hε, fun k => ?_, fun k => (abs_neg _).trans (hg k), fun k x hx s hs => ?_,
      fun k x hx => ?_, fun i' x t ht y hy => ?_⟩
    · rw [mul_neg]
      exact neg_neg_of_pos (hvg k)
    · rw [neg_mul, neg_one_mul, neg_neg, hb' k _ ⟨by linarith [hx.1, hε], hx.2⟩ s hs,
        h.bicollar_of_nonneg hx.1]
    · have h1 := hb' k (-x) ⟨neg_le_neg hx.2, by linarith [hx.1]⟩ 0 h0I
      rw [mul_zero, IsGluing.bicollar_of_nonpos (neg_nonpos.2 hx.1.le), neg_neg, mul_neg,
        ← sub_eq_add_neg] at h1
      rw [mul_zero, h1]
      rintro ⟨w, hw⟩
      obtain ⟨y, hy, -⟩ := (h.eq_iff _ _).1 hw.symm
      have h2 := congrArg (fun q => halfLineCoord q.1) (W₁.injective_outCollar hy)
      simp only [halfLineCoord_mk_of_nonneg hx.1.le, halfLineCoord_mk_of_nonneg le_rfl] at h2
      exact hx.1.ne' h2
    · refine (hJε 0 (by simpa using hε) y).1 ?_
      rw [h.bicollar_of_nonneg le_rfl, ← hy]
      exact ⟨i', x, -1 * t, by simpa using ht, rfl⟩
  refine .of_inCollar (hset ▸ hc.isRelLink_preimage (hb.comp_sign fun _ => Or.inr rfl)
    P.contMDiffOn_cable (fun _ _ _ ht _ ht' => BandedPoints.cable_eq_cable ht ht')
    h.injective_right h.contMDiff_right
    (isCompact_range h.contMDiff_right.continuous).isClosed W₂.isCollarMap_inCollar
    h.isLocalDiffeomorphAt_right h.right_mem_boundary_iff) hε fun q hq => ?_
  have h1 := hJε (halfLineCoord q.1) (by rwa [abs_of_nonneg (halfLineCoord_nonneg _)]) q.2
  rwa [h.bicollar_of_nonneg (halfLineCoord_nonneg _), halfLineMk_coord] at h1

end FurtherNotions.PointAction
