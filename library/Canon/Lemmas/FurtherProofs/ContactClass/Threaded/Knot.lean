/-
Knots that are threaded through an open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NullPush
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.State

/-!
# Threaded knots

A knot is threaded through an open book if its image is, with one arc as the root, and if it crosses
the binding transversally.  A field along the knot gives it a framing.  For a knot that bounds a
disc the framing of the disc is that of a *null field*: the knot, pushed along the field, bounds a
disc off itself.

## Main definitions

* `ContactClass.IsThreadedKnot B π v K a b φ S c τ`: the knot `K` is threaded, with the root
  `K ([a, b])` and the chords `c k`.
* `ContactClass.IsNullField K N`: the knot `K`, pushed along `N`, bounds a disc off itself.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The knot `K` is *threaded* through the open book with binding `B` and angle `π`, with the phase
`φ`, the root `K ([a, b])` and the chords `c k` of phases `τ k`, where `k` runs through `S`. -/
structure IsThreadedKnot (B : Set M) (π : M → ℂ) (v : (x : M) → TangentSpace (𝓡 3) x)
    (K : Knot.Link (𝓡 3) M 1) (a b : ℝ) (φ : M → ℝ) {ι : Type*} (S : Finset ι) (c : ι → ℝ → M)
    (τ : ι → ℝ) : Prop where
  /-- The image is threaded. -/
  isThreaded : IsThreaded B π v (range (K 0)) (K 0 '' Icc a b) φ S c τ
  /-- The root is an arc. -/
  lt : a < b
  /-- The root is not the whole knot. -/
  lt_add : b < a + 2 * Real.pi
  /-- The root begins on the binding. -/
  apply_left_mem : K 0 a ∈ B
  /-- The root ends on the binding. -/
  apply_right_mem : K 0 b ∈ B
  /-- Between its ends the root does not meet the binding. -/
  apply_notMem : ∀ u ∈ Ioo a b, K 0 u ∉ B
  /-- The knot is transverse to the binding. -/
  transverse : ∀ u, K 0 u ∈ B → ∃ f, IsAcross π f (K 0 u) ∧
    (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (K 0 u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K 0) u (1 : ℝ))) ≠ 0

/-- The field `N` is a *null field* of the knot `K`: for small times the knot, pushed along `N`,
bounds a disc that misses the knot. -/
def IsNullField (K : Knot.Link (𝓡 3) M 1) (N : (x : M) → TangentSpace (𝓡 3) x) : Prop :=
  ∃ A : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ A ∧ (∀ u s, A (u + 2 * Real.pi, s) = A (u, s)) ∧
    (∀ u, A (u, 0) = K 0 u) ∧ (∀ u, (show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) A (u, 0) ((0 : ℝ), (1 : ℝ))) = N (K 0 u)) ∧ HasNullPush A

end FurtherProofs.ContactClass
