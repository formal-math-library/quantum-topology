/-
Interior sums of bordisms as connected sums.
-/
import Canon.Lemmas.Bordism.StableInvariance.Sum
import Canon.Lemmas.Manifold3.ConnectedSum.MapsInto

/-!
# Interior sums of bordisms and connected sums

`BordismB.IsSumData o S W W' i₁ i₂ j₁ j₂` names the balls `i₁`, `i₂` and the maps `j₁`, `j₂` by
which the bordism `W'` of dimension four is the sum of the bordism `W` with the closed manifold `S`.

## Main results

* `Published3.Links.isConnectedSum_of_isSumData`: then `W'` is a connected sum of `W` and `S` in the
  sense of `Manifold3.IsConnectedSum`.
* `Published3.Links.isConnectedSum_iff_exists_isSumData`: for bordisms without ends, that is, closed
  manifolds, the connected sums are exactly the manifolds with such data; with ends, the data ask
  besides that `j₁` carries the ends of `W` to those of `W'`.
-/

open scoped Manifold ContDiff
open BordismB

namespace Published3.Links

/-- A bordism with the data of an interior sum is a connected sum of its two parts. -/
theorem isConnectedSum_of_isSumData {A B : ClosedOrientedManifold 3}
    {o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))))}
    {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
    {W W' : BordismB A B} {i₁ : EuclideanSpace ℝ (Fin 4) → W.carrier}
    {i₂ : EuclideanSpace ℝ (Fin 4) → S.carrier} {j₁ : W.carrier → W'.carrier}
    {j₂ : S.carrier → W'.carrier} (h : IsSumData o S W W' i₁ i₂ j₁ j₂) :
    Manifold3.IsConnectedSum W.orientation S.orientation W'.orientation :=
  Manifold3.isConnectedSum_of_mapsInto h.left h.left_inj h.right h.right_inj
    ⟨o, h.preserves, h.reverses⟩ h.smooth₁ h.injOn₁ h.smooth₂ h.injOn₂ h.preserves₁ h.preserves₂
    h.cover h.inter h.glue

/-- For bordisms without ends, that is, closed manifolds of dimension four, `W'` is a connected sum
of `W` and `S` exactly when there are data that exhibit it as an interior sum. -/
theorem isConnectedSum_iff_exists_isSumData
    {S W W' : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)} :
    Manifold3.IsConnectedSum W.orientation S.orientation W'.orientation ↔
      ∃ o i₁ i₂ j₁ j₂, IsSumData o S W W' i₁ i₂ j₁ j₂ := by
  refine ⟨fun h => ?_, fun ⟨_, _, _, _, _, h⟩ => isConnectedSum_of_isSumData h⟩
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, ⟨o, h5, h6⟩, h7, h8, h9, h10, h11, h12, h13, h14,
    h15⟩ := Manifold3.isConnectedSum_iff_mapsInto.1 h
  exact ⟨o, i₁, i₂, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    fun a => isEmptyElim a, fun b => isEmptyElim b⟩

end Published3.Links
