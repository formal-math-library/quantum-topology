/-
Framed loops inside a part of a thickened surface are links with a normal framing there.
-/
import Canon.Bridge.Proofs.Skein.Marked.Parts
import Canon.Lemmas.Links2.Proofs.FramedLink.NormalFraming

/-!
# Framed loops inside a part of a thickened surface

The proofs on marked surfaces split a system of framed curves of `F × ℝ` into its loops and its
arcs.  The loops lie in a given set `K`.  They are the official links of `F × ℝ` with a normal
framing whose components lie in `K`.

## Main statement

* `Published2.Links.MarkedLoops.isLoopsIn_iff`
-/

open Canon.Skein Skein.MarkedBridge Published2.FramedLinks
open scoped Manifold ContDiff Real

namespace Published2.Links.MarkedLoops

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

/-- **Framed loops in `K` are normally framed links in `K`**, for every subset `K` of the thickened
surface `F × ℝ`: the same maps, after the period is changed from `1` to `2π`. -/
theorem isLoopsIn_iff {K : Set (F × ℝ)} {n : ℕ} {u : Fin n → ℝ → FramedPoint F} :
    IsLoopsIn K u ↔ ∃ L : Knot.Link thickeningModel (F × ℝ) n,
      IsNormalFraming L (fun i t => u i ((2 * π)⁻¹ * t)) ∧ ∀ i t, L i t ∈ K := by
  constructor
  · rintro ⟨h, hK⟩
    obtain ⟨L, hL⟩ := FramedLink.isFramedLinkBand_iff.1 h
    exact ⟨L, hL, fun i t => (hL i).2.2.1 t ▸ hK i _⟩
  · rintro ⟨L, hL, hK⟩
    refine ⟨FramedLink.isFramedLinkBand_iff.2 ⟨L, hL⟩, fun i t => ?_⟩
    have h : (u i ((2 * π)⁻¹ * (2 * π * t))).proj = L i (2 * π * t) := (hL i).2.2.1 _
    rw [inv_mul_cancel_left₀ Real.two_pi_pos.ne'] at h
    exact h ▸ hK i _

end Published2.Links.MarkedLoops
