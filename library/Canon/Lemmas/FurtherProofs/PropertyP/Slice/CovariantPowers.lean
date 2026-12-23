/-
Twisted functions with covariant derivative in `L⁴` lie in `L¹²`.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.SobolevGap

/-!
# Higher exponents for covariant derivatives

In dimension four a twisted function whose covariant derivative is in `L²` and in `L⁴` lies in
`L¹²`.  The constant depends only on the constant of the inequality of Sobolev, not on the
connection, because the length changes at most as fast as the covariant derivative.

## Main results

* `FurtherProofs.PropertyP.IsCovariantJet.eLpNorm_four_le`: the bound in `L⁴`.
* `FurtherProofs.PropertyP.IsCovariantJet.eLpNorm_twelve_le`: the bound in `L¹²`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]} {S : ℝ≥0}
  {η : M → ℍ[ℝ]} {ζ : M → FormSpace}

/-- **The bound in `L⁴`.** -/
theorem IsCovariantJet.eLpNorm_four_le (hη : IsCovariantJet he q A η ζ)
    (hS : IsSobolevPiece I e univ S) (hA : IsConnection I q A) :
    eLpNorm η 4 (frameVolume e) ≤
      (S + 1) * (eLpNorm η 2 (frameVolume e) + 3 * eLpNorm ζ 2 (frameVolume e)) := by
  obtain ⟨φ, hφ, h1, h2⟩ := hη.exists_seq
  exact eLpNorm_four_le_of_isLengthBound hS (fun k => (hφ k).isLengthBound hA) h1 h2

/-- **The bound in `L¹²`.** -/
theorem IsCovariantJet.eLpNorm_twelve_le (hη : IsCovariantJet he q A η ζ)
    (hS : IsSobolevPiece I e univ S) (hA : IsConnection I q A) :
    eLpNorm η 12 (frameVolume e) ≤
      (S + 1) * (eLpNorm η 4 (frameVolume e) + 3 * eLpNorm ζ 4 (frameVolume e)) := by
  obtain ⟨φ, hφ, h1, h2⟩ := hη.exists_seq
  exact eLpNorm_twelve_le_of_isLengthBound hS (fun k => (hφ k).isLengthBound hA) h1 h2

end FurtherProofs.PropertyP
