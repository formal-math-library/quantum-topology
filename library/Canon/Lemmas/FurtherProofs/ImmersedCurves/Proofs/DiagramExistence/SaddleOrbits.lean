/-
Every saddle of a middle flow has an orbit through the middle level.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.TopColumns
import Canon.Lemmas.Sutured.DiagramOfField.Circle

/-!
# Saddles and the middle level

From every saddle below the middle level an orbit rises to it, and into every saddle above it an
orbit runs from it.  So a height with a saddle gives a diagram with a circle.

## Main results

* `BorderedFloer.IsMiddleFlow.exists_tendsto_low`, `exists_tendsto_high`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open BorderedFloer

namespace FurtherProofs.ImmersedCurves

namespace BorderedFloer

open _root_.Canon

variable {M N : BordismB.ClosedOrientedManifold 2} {W : BordismB M N}
  {f : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q} {δ low high c : ℝ}
  {top : W.carrier} {Θ : ℝ → W.carrier → W.carrier}

namespace IsMiddleFlow

variable (F : IsMiddleFlow W f v δ low high top c v' Θ) {p : W.carrier}

include F

/-- From a saddle below an orbit rises to the middle level. -/
theorem exists_tendsto_low (hp : Canon.IsCriticalPoint (𝓡∂ 3) f p) (hlow : f p = low) :
    ∃ q, f q = c ∧ Tendsto (fun t => Θ t q) atBot (𝓝 p) := by
  obtain ⟨n, s, Φ, -, hΦ, hrange⟩ := F.exists_saddles
  obtain ⟨i, rfl⟩ : p ∈ range s := hrange ▸ ⟨hp, hlow⟩
  obtain ⟨L, -, -, -, hL⟩ := (hΦ i).exists_ascendingCircle F.flow
    (by show f (s i) - c < 0; linarith [F.mem.1]) fun q h1 h2 hv => by
      have h1 : f (s i) - c < f q - c := h1
      have h2 : f q - c ≤ 0 := h2
      have h3 := (F.eq_low_of_zero ⟨by linarith [F.height.pos, F.height.lt_low],
        by linarith [F.mem.2]⟩ hv).2
      linarith
  obtain ⟨-, h1, h2⟩ := hL.subset (mem_range_self 1)
  exact ⟨L 1, sub_eq_zero.1 h1, h2⟩

/-- Into a saddle above an orbit runs from the middle level. -/
theorem exists_tendsto_high (hp : Canon.IsCriticalPoint (𝓡∂ 3) f p) (hhigh : f p = high) :
    ∃ q, f q = c ∧ Tendsto (fun t => Θ t q) atTop (𝓝 p) := by
  obtain ⟨n, s, Φ, -, hΦ, hrange⟩ := F.exists_saddles_upper
  obtain ⟨i, rfl⟩ : p ∈ range s := hrange ▸ ⟨hp, hhigh⟩
  obtain ⟨L, -, -, -, hL⟩ := (hΦ i).exists_ascendingCircle F.flow.neg
    (by show -(f (s i) - c) < 0; linarith [F.mem.2]) fun q h1 h2 hv => by
      have h1 : -(f (s i) - c) < -(f q - c) := h1
      have h2 : -(f q - c) ≤ 0 := h2
      obtain ⟨-, rfl | h | ⟨h, -⟩⟩ := F.critical_of_zero (q := q)
        (by linarith [F.mem.1, F.height.pos, F.height.lt_low]) (neg_eq_zero.1 hv)
      · linarith [F.height.high_lt]
      · linarith [F.mem.1]
      · linarith
  obtain ⟨-, h1, h2⟩ := hL.subset (mem_range_self 1)
  exact ⟨L 1, sub_eq_zero.1 (neg_eq_zero.1 h1), by
    simpa [comp_def] using h2.comp tendsto_neg_atTop_atBot⟩

end IsMiddleFlow

end BorderedFloer

end FurtherProofs.ImmersedCurves
