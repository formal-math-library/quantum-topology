/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.FiniteConvolution
import Canon.Lemmas.KTheory.FHT.TubeProductIff

/-!
# The Pontryagin product of a finite group

A twisted class of a finite group of unitary matrices, for a twisting by the Hilbert space `ℂ`, has
a rank at each element of the group.  The Pontryagin product is the convolution of the ranks.

## Main results

* `KTheory.ConjugationTwisting.IsPontryaginProduct.rankAt_eq_of_finite`: the ranks of a product.
-/

noncomputable section

open Topology Set
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

open CompactOperatorBundle QuantisationTheory.SurfaceCorrespondence

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [Fintype G] {P : Type*} [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) ℂ P} {μ : MultiplicationIso τ}
  {S : SpinOrientation G 0}

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- **The Pontryagin product of a finite group is the convolution** of the ranks, up to the sign of
the spinors. -/
theorem IsPontryaginProduct.rankAt_eq_of_finite {a b y : τ.TwistedKDegree 0}
    (h : IsPontryaginProduct τ μ S a b y) (k : Fin (2 ^ S.lie.m)) {r s : G → ℂ}
    (ha : ∀ p, (τ.suspension 0).rankAt p a.1 = r p.1.1.1.out)
    (hb : ∀ p, (τ.suspension 0).rankAt p b.1 = s p.1.1.1.out)
    (p : τ.PullbackFrames (EquivariantMap.fst :
      EquivariantMap G (Suspended G (Conjugation G) 0) (Conjugation G))) :
    (τ.suspension 0).rankAt p y.1 =
      (if S.lie.even k then 1 else -1) * ∑ g, r g * s (g⁻¹ * p.1.1.1.out) := by
  obtain ⟨δ, ⟨hδ, h⟩, hpos⟩ := (h.2.2.and self_mem_nhdsWithin).exists
  have := subsingleton_adjointSpace_of_finite (G := G)
  refine rankAt_of_tube_of_finite k (targetMap_mulTube δ) hδ hpos
    (u := fun y => toMatrix G y.1.1.out) (fun y => ?_) (fun q => ?_)
    (τ.isThomImage_thomHom _ S.matrices _) (τ.isThomImage_thomHom _ S.matrices y)
    (τ.isThomImage_thomHom _ S.lie _) h (r := fun g h => r g * s h) (fun q => ?_) p
  · exact IsUnit.of_mul_eq_one _ (Matrix.mem_unitaryGroup_iff.1 y.1.1.out.1.2)
  · change toMatrix G q.1.1.1.out * (1 + (squeeze δ q.2.out - (lieProjection G _).out.out)) = _
    rw [Subsingleton.elim (lieProjection G _) 0]
    exact congrArg (fun A => toMatrix G q.1.1.1.out * (1 + A)) (sub_zero _)
  · exact (Pairing.isProduct_exteriorProduct _ _ a b).rankAt_eq_mul (r₁ := fun q => r q.1.out) ha
      (r₂ := fun q => s q.1.out) hb (q := q.1.1) rfl

end KTheory.ConjugationTwisting
