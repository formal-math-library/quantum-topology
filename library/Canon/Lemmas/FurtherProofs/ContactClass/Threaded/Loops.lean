/-
Loops through one point that are threaded through an open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.State

/-!
# Threaded loops

Embedded loops that meet in one point `w` only are threaded through an open book if their union is,
and if the root is the star of `w`: each loop leaves `w` in the page of the root, reaches the
binding, and comes back to `w` in this page from the binding.

## Main definitions

* `FurtherProofs.ContactClass.IsThreadedLoops B π v w K a b φ S c τ`: the loops `K k` at `w` are
  threaded.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The loops `K k` at `w`, with parameters in the unit interval, are *threaded* through the open
book with binding `B` and angle `π`, with the phase `φ` and the chords `c i` of phases `τ i ≠ 0`,
where `i` runs through `S`.  The root consists of the points of `K k` before the time `a k` and
after the time `b k`. -/
structure IsThreadedLoops (B : Set M) (π : M → ℂ) (v : (x : M) → TangentSpace (𝓡 3) x) (w : M)
    {κ : Type*} (K : κ → ℝ → M) (a b : κ → ℝ) (φ : M → ℝ) {ι : Type*} (S : Finset ι) (c : ι → ℝ → M)
    (τ : ι → ℝ) : Prop where
  /-- The union of the loops is threaded. -/
  isThreaded : IsThreaded B π v (⋃ k, K k '' Icc 0 1)
    (⋃ k, K k '' (Icc 0 (a k) ∪ Icc (b k) 1)) φ S c τ
  /-- The chords do not lie in the page of the root. -/
  phase_ne_zero : ∀ i ∈ S, τ i ≠ 0
  /-- The loops are smooth. -/
  contMDiff : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (K k)
  /-- The loops are immersed. -/
  mfderiv_ne_zero : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K k) u ≠ 0
  /-- The loops begin at the point. -/
  apply_zero : ∀ k, K k 0 = w
  /-- The loops end at the point. -/
  apply_one : ∀ k, K k 1 = w
  /-- The loops meet nowhere else. -/
  eq_of_eq : ∀ k l, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, K k u = K l u' → k = l ∧ u = u'
  /-- The times of the root are in order. -/
  lt : ∀ k, 0 < a k ∧ a k < b k ∧ b k < 1
  /-- The loops leave the root through the binding. -/
  apply_left_mem : ∀ k, K k (a k) ∈ B
  /-- They return to the root through the binding. -/
  apply_right_mem : ∀ k, K k (b k) ∈ B
  /-- The root meets the binding nowhere else. -/
  apply_notMem : ∀ k, ∀ u ∈ Ico 0 (a k) ∪ Ioc (b k) 1, K k u ∉ B
  /-- The loops are transverse to the binding. -/
  transverse : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, K k u ∈ B → ∃ f, IsAcross π f (K k u) ∧
    (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (K k u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K k) u (1 : ℝ))) ≠ 0

end FurtherProofs.ContactClass
