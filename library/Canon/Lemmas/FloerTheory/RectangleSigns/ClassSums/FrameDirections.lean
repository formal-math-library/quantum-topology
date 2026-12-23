/-
The criteria at the ends for coordinates that extend those of a frame.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Growth

/-!
# Directions in a frame

The orientation of a frame lives on the rectangles above the height a fifth, an open piece of the
class.  Coordinates of the class that agree near each of them with the coordinates of sign one of
the frame are directed there as the ends ask: by the sign of a bijective slice along the height at
a neck, and by the sign of an equation along its value at a vertex.

## Main results

* `FloerTheory.RectangleSigns.isOpenEmbedding_high`: the rectangles above a fifth are an open piece.
* `FloerTheory.RectangleSigns.isHeightDirected_of_frame`: the criterion at a neck.
* `FloerTheory.RectangleSigns.exists_coordinate_growing_of_frame`: the criterion at a vertex.
-/

open Set Metric Filter Topology MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

/-- **The rectangles above the height a fifth are an open piece.** -/
theorem isOpenEmbedding_high {X : Type*} [TopologicalSpace X] (M : Set (ℝ × X)) :
    IsOpenEmbedding (inclusion (sep_subset M fun q => 1 / 5 < q.1)) := by
  refine ⟨IsEmbedding.inclusion _, ?_⟩
  rw [Set.range_inclusion]
  have h : IsOpen {q : ↥M | 1 / 5 < q.1.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)
  convert h using 1
  ext q
  simp

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ} {a b c e : Fin d → Circle → S} {J : RectangleFields S d}
  {x y z v : SymmetricProductSpace S d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
  {o : RectangleSignFunction S d} {C : Set (Set M × (M → ℝ))}
  (hS : IsRectangleSpace a b c e J x y z v {q ∈ M | 1 / 5 < q.1})
  (ho : IsRectangleOrientation a b c e J {q ∈ M | 1 / 5 < q.1} o)
  (hM : ∀ w : M, ∃ φ : OpenPartialHomeomorph M ℝ, w ∈ φ.source)
  (hC : ∀ f ∈ positiveRectangleCoordinates a b c e J {q ∈ M | 1 / 5 < q.1} o, ∀ w ∈ f.1,
    ∃ g ∈ C, inclusion (sep_subset M fun q => 1 / 5 < q.1) w ∈ g.1 ∧
      ∀ᶠ n in 𝓝 w, g.2 (inclusion (sep_subset M fun q => 1 / 5 < q.1) n) = f.2 n)

omit [RiemannSurface S] [Nonempty S] [CompactSpace S] [ChartedSpace ℂ S] in
include hM in
/-- The charts restrict to the piece. -/
theorem exists_chart_high (w : ↥{q ∈ M | 1 / 5 < q.1}) :
    ∃ φ : OpenPartialHomeomorph ↥{q ∈ M | 1 / 5 < q.1} ℝ, w ∈ φ.source := by
  obtain ⟨φ, hφ⟩ := hM (inclusion (sep_subset M fun q => 1 / 5 < q.1) w)
  have : Nonempty ↥{q ∈ M | 1 / 5 < q.1} := ⟨w⟩
  exact ⟨((isOpenEmbedding_high M).toOpenPartialHomeomorph _).trans φ, ⟨trivial, hφ⟩⟩

include hS ho hM hC

/-- **The criterion at a neck.** -/
theorem isHeightDirected_of_frame : IsHeightDirected a b c e J M C o := by
  intro q t hh Φ Ψ δ ξ h5 hr hb
  obtain ⟨f, hf, hqf, V, hV, hgrow⟩ := hS.isHeightDirected ho (exists_chart_high hM) ⟨q.1, q.2, h5⟩
    t hh Φ Ψ δ ξ h5 hr hb
  obtain ⟨g, hg, hqg, heq⟩ := hC f hf ⟨q.1, q.2, h5⟩ hqf
  refine ⟨g, hg, hqg, inclusion (sep_subset M fun q => 1 / 5 < q.1) '' (V ∩ _),
    (isOpenEmbedding_high M).isOpenMap.image_mem_nhds (inter_mem hV heq), ?_⟩
  rintro _ ⟨n, hn, rfl⟩ _ ⟨n', hn', rfl⟩ hlt
  rw [hn.2, hn'.2]
  exact hgrow n hn.1 n' hn'.1 hlt

/-- **The criterion at a vertex**, as readings at a vertex ask it. -/
theorem exists_coordinate_growing_of_frame (m : M) (t : ℝ) (ht : 1 / 5 ≤ t)
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
    (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (δ : ℝ) (ξ : RectangleW d ht)
    (q₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) (h5 : 1 / 5 < m.1.1)
    (hr : IsRectangleReading a b c e J m.1 ht Φ Ψ δ ξ) (hq₀ : q₀ ∈ interior strip)
    (hf : IsRectangleFraming (coordinateBorder (heightLinearization J ht Φ δ ξ) 0
      (ℓ.comp (rectangleEval ht q₀))) (sliceLinearization J ht Φ δ ξ)) :
    ∃ g ∈ C, m ∈ g.1 ∧ ∃ N ∈ 𝓝 m,
      ContinuousOn (fun n : M => rectangleCoordinate t Ψ 0 q₀ ℓ n.1) N ∧
      InjOn (fun n : M => rectangleCoordinate t Ψ 0 q₀ ℓ n.1) N ∧
      ∀ n ∈ N, ∀ n' ∈ N,
        rectangleCoordinate t Ψ 0 q₀ ℓ n.1 < rectangleCoordinate t Ψ 0 q₀ ℓ n'.1 →
        (o t ht Φ δ ξ (coordinateBorder (heightLinearization J ht Φ δ ξ) 0
            (ℓ.comp (rectangleEval ht q₀))) : ℝ) * g.2 n <
          o t ht Φ δ ξ (coordinateBorder (heightLinearization J ht Φ δ ξ) 0
            (ℓ.comp (rectangleEval ht q₀))) * g.2 n' := by
  obtain ⟨f, hfm, hwf, V, hV, hc, hi, hgrow⟩ := hS.exists_coordinate_growing ho
    (exists_chart_high hM) (q := ⟨m.1, m.2, h5⟩) hr (mem_rectangleStrip_of_interior hq₀) hf
  obtain ⟨g, hg, hmg, heq⟩ := hC f hfm ⟨m.1, m.2, h5⟩ hwf
  have hemb := isOpenEmbedding_high M
  refine ⟨g, hg, hmg, inclusion (sep_subset M fun q => 1 / 5 < q.1) '' (V ∩ _),
    hemb.isOpenMap.image_mem_nhds (inter_mem hV heq), ?_, ?_, ?_⟩
  · exact hemb.isEmbedding.isInducing.continuousOn_image_iff.2 (hc.mono inter_subset_left)
  · rintro _ ⟨n, hn, rfl⟩ _ ⟨n', hn', rfl⟩ hnn
    exact congrArg _ (hi hn.1 hn'.1 hnn)
  · rintro _ ⟨n, hn, rfl⟩ _ ⟨n', hn', rfl⟩ hlt
    rw [hn.2, hn'.2]
    exact hgrow n hn.1 n' hn'.1 hlt

end FloerTheory.RectangleSigns

end
