/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.ThomInjective
import Canon.Lemmas.KTheory.Spinors.TorusLines

/-!
# Thom homomorphisms of compact connected commutative groups are injective

A representation with spinors of a compact connected commutative group is a sum of lines, so a
twisted class of such a group is determined by its image under the Thom homomorphism of any
spinor module.

## Main results

* `KTheory.CompactOperatorBundle.eq_zero_of_isThomImage_zero_of_commGroup`: the injectivity.
* `KTheory.CompactOperatorBundle.isThomImage_left_unique_of_commGroup`: a class is determined by
  its image.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {T X Y H P : Type*} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]
  [CompactSpace T] [ConnectedSpace T] [TopologicalSpace X] [MulAction T X] [ContinuousSMul T X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction T P] [TopologicalSpace Y] [MulAction T Y] [ContinuousSMul T Y]
  (τ : CompactOperatorBundle T X H P) (f : EquivariantMap T Y X) {V : Type*} [AddCommGroup V]
  [Module ℝ V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  [MulAction T V] [ContinuousSMul T V] {q : V → ℝ} (S : SpinorModule T V q)

/-- **The Thom homomorphism of a compact connected commutative group is injective.** -/
theorem eq_zero_of_isThomImage_zero_of_commGroup {x : equivariantK0 (τ.pullback f).action}
    (h : τ.IsThomImage f S x 0) : x = 0 :=
  have ⟨_, _, e, he, hq⟩ := S.exists_lines
  τ.eq_zero_of_isThomImage_zero f S e he hq h

/-- Classes with the same image under such a Thom homomorphism are equal. -/
theorem isThomImage_left_unique_of_commGroup {x x' : equivariantK0 (τ.pullback f).action}
    {z : equivariantK0 (τ.pullback (compFst (V := V) f)).action}
    (h : τ.IsThomImage f S x z) (h' : τ.IsThomImage f S x' z) : x = x' :=
  have ⟨_, _, e, he, hq⟩ := S.exists_lines
  τ.isThomImage_left_unique f S e he hq h h'

end KTheory.CompactOperatorBundle

end
