/-
The sporadic knots of types IX and X on the surface of genus two.
-/
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Knots
import Canon.Lemmas.FloerLinks.Greene.Sporadic.LineWindings

/-!
# The two sporadic families

The lines of the two models twisted `j` times along their braids are surface knots, with the
slopes and classes of Berge's types IX and X.

## Main results

* `FloerLinks.Greene.Sporadic.exists_isSurfaceKnot_sporadicIX`: type IX.
* `FloerLinks.Greene.Sporadic.exists_isSurfaceKnot_sporadicX`: type X.
-/

open Set Manifold3 Manifold3.TunnelOne
open scoped Manifold Real

noncomputable section

namespace FloerLinks.Greene.Sporadic

open SolidTorusBraid
open Knot.SphereTunnel (S3)

namespace Model

variable {M : Model}

/-- The line on both sides. -/
def IsLine.lineInter (h : M.IsLine) (h0 : |(0 : ℝ)| ≤ M.slant) :
    C(ℝ, ↥(sideOne ∩ sideTwo)) :=
  ⟨fun t => ⟨h.lineKnot h0 0 t, isSmoothHeegaardSplitting_sides.inter_eq_frontier_fst.symm ▸
    h.lineKnot_mem_frontier h0 t⟩, ((h.lineKnot h0).contMDiff 0).continuous.subtype_mk _⟩

/-- The hypotheses of the windings of the line: its path in the chart closes after a turn of the
meridian and runs along the curve. -/
theorem IsLine.lineInter_spec (h : M.IsLine) (h0 : |(0 : ℝ)| ≤ M.slant) :
    (h.linePoint h0 (2 + M.line.length)).1 = ((h.linePoint h0 2).1.1 + 2 * π,
        (h.linePoint h0 2).1.2 + ((M.line.length : ℤ) : ℝ)) ∧
      h.lineInter h0 (2 * π) = h.lineInter h0 0 ∧
      ∀ s : unitInterval, (h.lineInter h0 (2 * π * s) : S3) =
        chartMap (h.linePath h0 2 (2 + M.line.length) s) := by
  refine ⟨Prod.ext ?_ (by simp [linePoint]),
    Subtype.ext (by simpa [lineInter] using (h.lineKnot h0).periodic 0 0), fun s => ?_⟩
  · have := h.lineAngle_add 2 1
    simpa [linePoint] using this
  · show h.lineKnot h0 0 (2 * π * s) =
      chartMap (h.linePoint h0 (Path.segment 2 (2 + (M.line.length : ℝ)) s)).1
    rw [h.lineKnot_apply, Path.segment_apply, AffineMap.lineMap_apply_ring,
      show M.lineTurns (2 * π * s) = (1 - (s : ℝ)) * 2 + s * (2 + M.line.length) by
        rw [lineTurns]; field_simp; ring]
    rfl

end Model

/-- **Type IX.** -/
theorem exists_isSurfaceKnot_sporadicIX (j : ℤ) {p : ℕ}
    (hp : (p : ℤ) = (1 + 5 * j) * (1 + 4 * j) + j * (2 * j)) :
    ∃ k : Knot.Link (𝓡 3) S3 1,
      IsSurfaceKnot sideOne sideTwo k p (-(5 * (1 + 4 * j) + 2 * j)) := by
  have h := modelIX_isLine
  have h0 : |(0 : ℝ)| ≤ modelIX.slant := by simpa using h.slant_spec.1.le
  have hn : modelIX.IsNode 13200 := by decide
  have hl : ∀ (lam : ℝ) (hlam : |lam| ≤ modelIX.slant),
      chartReading (h.linePath hlam 2 (2 + modelIX.line.length)) = outerIX.line :=
        fun lam hlam => by
    rw [show (2 : ℝ) + modelIX.line.length = 3 by norm_num [modelIX]]
    exact chartReading_linePath_modelIX hlam
  obtain ⟨k, η, hthin, hk, hkF, ⟨p₁, s₁⟩, p₂, s₂⟩ := h.exists_twistedKnot hn (by decide)
    (fun b hb => connect_IX hb) (by decide) isGood_innerIX isGood_outerIX rfl
    (by rw [longitudeTurns_modelIX]; rfl) hl chartReading_braidLoop_modelIX
    (hasOffLoop_IX₁ hn) (hasOffLoop_IX₂ hn) j h0
  have hkS : ∀ t, k 0 t ∈ sideOne ∩ sideTwo := fun t => by
    rw [isSmoothHeegaardSplitting_sides.inter_eq_frontier_fst]; exact hkF t
  obtain ⟨hQ, hper, hc⟩ := h.lineInter_spec h0
  obtain ⟨w₀, w₁, wL, wR⟩ := hasWindings_lineIX hQ hper hc (hl 0 h0)
  obtain ⟨hfr, hcore⟩ := framing_core_sporadicIX (k := k) (hk := hkS) (c := h.lineInter h0) (j := j)
    (fun f d e => hthin.hasWinding modelIX.period_pos f hk hkS (fun _ => rfl) d e) w₀ w₁ wL wR
  exact ⟨k, isSmoothHeegaardSplitting_sides, hkF, p₁, p₂, s₁, s₂,
    fun U hU hU' => ⟨_, by rw [← hp, Int.natAbs_neg, Int.natAbs_natCast], hfr U hU hU'⟩, hcore⟩

/-- **Type X.** -/
theorem exists_isSurfaceKnot_sporadicX (j : ℤ) {p : ℕ}
    (hp : (p : ℤ) = (1 + 3 * j) * (2 + 6 * j) + j * (1 + 4 * j)) :
    ∃ k : Knot.Link (𝓡 3) S3 1,
      IsSurfaceKnot sideOne sideTwo k p (-(3 * (2 + 6 * j) + (1 + 4 * j))) := by
  have h := modelX_isLine
  have h0 : |(0 : ℝ)| ≤ modelX.slant := by simpa using h.slant_spec.1.le
  have hn : modelX.IsNode 1290 := by decide
  have hl : ∀ (lam : ℝ) (hlam : |lam| ≤ modelX.slant),
      chartReading (h.linePath hlam 2 (2 + modelX.line.length)) = outerX.line := fun lam hlam => by
    rw [show (2 : ℝ) + modelX.line.length = 4 by norm_num [modelX]]
    exact chartReading_linePath_modelX hlam
  obtain ⟨k, η, hthin, hk, hkF, ⟨p₁, s₁⟩, p₂, s₂⟩ := h.exists_twistedKnot hn (by decide)
    (fun b hb => connect_X hb) (by decide) isGood_innerX isGood_outerX
    rfl (by rw [longitudeTurns_modelX]; rfl) hl chartReading_braidLoop_modelX
    (hasOffLoop_X₁ hn) (hasOffLoop_X₂ hn) j h0
  have hkS : ∀ t, k 0 t ∈ sideOne ∩ sideTwo := fun t => by
    rw [isSmoothHeegaardSplitting_sides.inter_eq_frontier_fst]; exact hkF t
  obtain ⟨hQ, hper, hc⟩ := h.lineInter_spec h0
  obtain ⟨w₀, w₁, wL, wR⟩ := hasWindings_lineX hQ hper hc (hl 0 h0)
  obtain ⟨hfr, hcore⟩ := framing_core_sporadicX (k := k) (hk := hkS) (c := h.lineInter h0) (j := j)
    (fun f d e => hthin.hasWinding modelX.period_pos f hk hkS (fun _ => rfl) d e) w₀ w₁ wL wR
  exact ⟨k, isSmoothHeegaardSplitting_sides, hkF, p₁, p₂, s₁, s₂,
    fun U hU hU' => ⟨_, by rw [← hp, Int.natAbs_neg, Int.natAbs_natCast], hfr U hU hU'⟩, hcore⟩

end FloerLinks.Greene.Sporadic

end
