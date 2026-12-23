/-
Open books with strips and a threaded knot.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.StripBook
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Knot
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CrossStrips

/-!
# Open books with a threaded knot

An open book with strips, a basepoint on the page of the strips, and a knot that is threaded through
the book off the strips and the basepoint, with a null field that moves it forward.  Half twists
along the chords of the knot lead to an open book with the knot on a page.

## Main definitions

* `ContactClass.IsKnotBook`: the open book with the knot.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n d : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- The knot `K` is threaded through the open book `(L, ρ)` with the strips `F`, with the root
`K ([a, b])` and the chords `c k`, off the strips and off the point `w` of the page of the strips.
No chord has the phase zero, and a null field moves the knot forward. -/
structure IsKnotBook (o : Manifold.Orientation (𝓡 3) M) (T : Knot.Tube L) (ρ : M → ℂ) (δ : ℝ)
    (F : Fin d → ℝ × ℝ → M) (w : M) (K : Knot.Link (𝓡 3) M 1) (a b : ℝ) (φ : M → ℝ) {ι : Type*}
    (S : Finset ι) (c : ι → ℝ → M) (τ : ι → ℝ) : Prop where
  /-- The open book has strips. -/
  isStripBook : IsStripBook o T ρ δ F
  /-- The angle is normalised on the binding. -/
  apply_eq_zero : ∀ x ∈ L.carrier, ρ x = 0
  /-- The point lies in the page of the strips. -/
  mem_openPage : w ∈ openPage L ρ
  /-- The point does not lie in the strips. -/
  notMem_strip : ∀ i, w ∉ F i '' (Icc 0 1 ×ˢ Icc (-1) 1)
  /-- The point does not lie in the knot. -/
  notMem_knot : w ∉ range (K 0)
  /-- The knot misses the strips. -/
  disjoint_strip : ∀ i, Disjoint (range (K 0)) (F i '' (Icc 0 1 ×ˢ Icc (-1) 1))
  /-- The knot is threaded. -/
  exists_isThreadedKnot : ∃ v, IsTurningField L.carrier ρ v ∧
    IsThreadedKnot L.carrier ρ v K a b φ S c τ
  /-- No chord has the phase zero. -/
  phase_ne_zero : ∀ k ∈ S, τ k ≠ 0
  /-- A null field moves the knot forward. -/
  exists_isNullField : ∃ N, IsForward o L.carrier ρ (range (K 0)) φ N ∧ IsNullField K N

end FurtherProofs.ContactClass
