/-
The directions at the ends read from the coordinates of sign one.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Directed
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckEnds.Readings

/-!
# The criterion at the two kinds of ends

In a space of rectangles that is a curve the coordinates of sign one are directed as the ends ask:
by the sign of a bijective linearisation along the height at a neck, and by the sign of an equation
along its value at a vertex.

## Main results

* `FloerTheory.RectangleSigns.IsRectangleSpace.isHeightDirected`: the height.
* `FloerTheory.RectangleSigns.IsRectangleSpace.exists_coordinate_growing`: an equation at a point.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ} {a b c e : Fin d → Circle → S} {J : RectangleFields S d}
  {x y z v : SymmetricProductSpace S d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
  {o : RectangleSignFunction S d}
  (hS : IsRectangleSpace a b c e J x y z v M) (ho : IsRectangleOrientation a b c e J M o)
  (hM : ∀ w : M, ∃ φ : OpenPartialHomeomorph M ℝ, w ∈ φ.source)
include hS ho hM

/-- **The criterion at a neck.** -/
theorem IsRectangleSpace.isHeightDirected :
    IsHeightDirected a b c e J M (positiveRectangleCoordinates a b c e J M o) o := by
  intro q t hh Φ Ψ δ ξ _ hr hb
  obtain ⟨φ, hφ⟩ := hM q
  obtain ⟨-, f, hfm, hqf, hgrow⟩ :=
    hS.exists_positiveRectangleCoordinate_height ho φ hφ hr hb
  exact ⟨f, hfm, hqf, univ, univ_mem, fun w _ w' _ hlt => hgrow w w' hlt⟩

/-- **The criterion at a vertex.**  Near a reading where an equation frames, its value is
continuous and injective, and a coordinate of sign one, times the sign of the equation, grows with
it. -/
theorem IsRectangleSpace.exists_coordinate_growing {q : M} {t : ℝ} {ht : 1 / 5 ≤ t}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {δ : ℝ} {ξ : RectangleW d ht}
    (hr : IsRectangleReading a b c e J q.1 ht Φ Ψ δ ξ) {α : ℝ} {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∈ rectangleStrip t) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hf : IsRectangleFraming (coordinateBorder (heightLinearization J ht Φ δ ξ) α
      (ℓ.comp (rectangleEval ht q₀))) (sliceLinearization J ht Φ δ ξ)) :
    ∃ f ∈ positiveRectangleCoordinates a b c e J M o, q ∈ f.1 ∧ ∃ N ∈ 𝓝 q,
      ContinuousOn (fun n : M => rectangleCoordinate t Ψ α q₀ ℓ n.1) N ∧
      InjOn (fun n : M => rectangleCoordinate t Ψ α q₀ ℓ n.1) N ∧
      ∀ n ∈ N, ∀ n' ∈ N,
        rectangleCoordinate t Ψ α q₀ ℓ n.1 < rectangleCoordinate t Ψ α q₀ ℓ n'.1 →
        (o t ht Φ δ ξ (coordinateBorder (heightLinearization J ht Φ δ ξ) α
            (ℓ.comp (rectangleEval ht q₀))) : ℝ) * f.2 n <
          o t ht Φ δ ξ (coordinateBorder (heightLinearization J ht Φ δ ξ) α
            (ℓ.comp (rectangleEval ht q₀))) * f.2 n' := by
  obtain ⟨φ, hφ⟩ := hM q
  obtain ⟨f, hfm, hqf, N, hN, hc, hi, hord⟩ :=
    hS.exists_positiveRectangleCoordinate_order ho φ hφ hr hq₀ hf
  refine ⟨f, hfm, hqf, N, hN, hc, hi, fun n hn n' hn' hlt => ?_⟩
  have := (hord n' hn' n hn).1 hlt
  push_cast at this
  linarith

end FloerTheory.RectangleSigns

end
