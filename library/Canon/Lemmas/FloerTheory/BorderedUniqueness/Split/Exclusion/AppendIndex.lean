/-
The index of the union of two triangles in disjoint open sets.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.PairIndex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.TriangleIndex

/-!
# The index of a union

The frames along two maps of the disc into the tuples of two disjoint open sets give one along
their union, in which boundary and corner angles add.  So the index of the union of two triangles
is the sum of theirs.

## Main results

* `FloerTheory.BorderedUniqueness.hasTriangleIndex_appendTuple`: the index of the union.
-/

open Set Metric Filter SymmetricProductSpace HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d m : ℕ} {U W : Set S} {u₁ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {u₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S m)}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (d + m))}

/-- **The index of a union** of two triangles in two disjoint open sets is the sum of theirs. -/
theorem hasTriangleIndex_appendTuple (hU : IsOpen U) (hW : IsOpen W) (hd : Disjoint U W)
    (hu : ∀ z, u z = Stab.appendTuple (u₁ z, u₂ z))
    (h₁U : ∀ z, ∀ r ∈ points (u₁ z), r ∈ U) (h₂W : ∀ z, ∀ r ∈ points (u₂ z), r ∈ W)
    {a b c : Fin d → Set S} {α β γ : Fin m → Set S} {x₁ y₁ v₁ : SymmetricProductSpace S d}
    {x₂ y₂ v₂ : SymmetricProductSpace S m} {μ₁ μ₂ : ℤ}
    (h₁ : HasTriangleIndex mk a b c x₁ y₁ v₁ u₁ μ₁)
    (h₂ : HasTriangleIndex mk α β γ x₂ y₂ v₂ u₂ μ₂) :
    HasTriangleIndex mk (Fin.append a α) (Fin.append b β) (Fin.append c γ)
      (Stab.appendTuple (x₁, x₂)) (Stab.appendTuple (y₁, y₂)) (Stab.appendTuple (v₁, v₂)) u
      (μ₁ + μ₂) := by
  obtain ⟨Ψ₁, A₁, B₁, C₁, X₁, Y₁, V₁, t₁, a1, a2, a3, a4, a5, a6, hμ₁⟩ := h₁
  obtain ⟨Ψ₂, A₂, B₂, C₂, X₂, Y₂, V₂, t₂, b1, b2, b3, b4, b5, b6, hμ₂⟩ := h₂
  refine ⟨_, _, _, _, _, _, _, isTrivialization_pairFrame hU hW hd hu h₁U h₂W t₁ t₂,
    isBoundaryAngle_pairFrame hU hW hd hu h₁U h₂W a1 b1,
    isBoundaryAngle_pairFrame hU hW hd hu h₁U h₂W a2 b2,
    isBoundaryAngle_pairFrame hU hW hd hu h₁U h₂W a3 b3,
    isCornerAngle_appendTuple a4 b4, isCornerAngle_appendTuple a5 b5,
    isCornerAngle_appendTuple a6 b6, ?_⟩
  push_cast
  linear_combination hμ₁ + hμ₂

end FloerTheory.BorderedUniqueness

end
