/-
Open books with strips and a threaded set.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.StripBook
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.State
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CrossStrips

/-!
# Open books with a threaded set

An open book with strips, a basepoint on the page of the strips, and a set that is threaded through
the book and meets the strips in its root only.

## Main definitions

* `ContactClass.IsThreadedBook`: the open book with the set.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n d : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- The set `Γ` is threaded through the open book `(L, ρ)` with the strips `F`, with the root `R`
and the chords `c k`, and off its root it misses the strips.  The point `w` lies on the page of the
strips, and no chord has the phase zero. -/
structure IsThreadedBook (o : Manifold.Orientation (𝓡 3) M) (T : Knot.Tube L) (ρ : M → ℂ) (δ : ℝ)
    (F : Fin d → ℝ × ℝ → M) (w : M) (Γ R : Set M) (φ : M → ℝ) {ι : Type*} (S : Finset ι)
    (c : ι → ℝ → M) (τ : ι → ℝ) : Prop where
  /-- The open book has strips. -/
  isStripBook : IsStripBook o T ρ δ F
  /-- The angle is normalised on the binding. -/
  apply_eq_zero : ∀ x ∈ L.carrier, ρ x = 0
  /-- The point lies in the page of the strips. -/
  mem_openPage : w ∈ openPage L ρ
  /-- The point does not lie in the strips. -/
  notMem_strip : ∀ i, w ∉ F i '' (Icc 0 1 ×ˢ Icc (-1) 1)
  /-- The set meets the strips in the root only. -/
  disjoint_strip : ∀ i, Disjoint (Γ \ R) (F i '' (Icc 0 1 ×ˢ Icc (-1) 1))
  /-- The set is threaded. -/
  exists_isThreaded : ∃ v, IsTurningField L.carrier ρ v ∧ IsThreaded L.carrier ρ v Γ R φ S c τ
  /-- No chord has the phase zero. -/
  phase_ne_zero : ∀ k ∈ S, τ k ≠ 0

end FurtherProofs.ContactClass
