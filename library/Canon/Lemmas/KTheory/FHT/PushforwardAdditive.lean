/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PushforwardOrigin

/-!
# The push-forward from the identity element is additive

The push-forward from the identity element of a compact group is a homomorphism of the twisted
groups.

## Main results

* `KTheory.ConjugationTwisting.IsFibrePushforward.exists_addMonoidHom`: the homomorphism.
* `KTheory.ConjugationTwisting.IsFibrePushforward.add`: the push-forward of a sum.
-/

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
-- Products and conjugations first: the search through the ambient unitary group is slow.
attribute [local instance high] Prod.mulAction Prod.continuousSMul Conjugation.instMulAction
  Conjugation.instContinuousSMulOfIsTopologicalGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {d : ℕ} {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {S : SpinorModule G (ThomSpace G d) thomForm}
  {c c' : (fibreTwisting τ).twistedK} {x x' : τ.TwistedKDegree d}

/-- **The push-forward from the identity element is a homomorphism**, which is defined as soon as
one class has a push-forward. -/
theorem IsFibrePushforward.exists_addMonoidHom (h : IsFibrePushforward S c x) :
    ∃ Ψ : (fibreTwisting τ).twistedK →+ τ.TwistedKDegree d,
      ∀ c y, IsFibrePushforward S c y ↔ y = Ψ c := by
  refine h.elim fun j h => h.elim fun hj h => h.elim fun κ h => ?_
  refine ⟨τ.tubularPushforward (EquivariantMap.fst : EquivariantMap G
    (Suspended G (Conjugation G) d) (Conjugation G)) j hj κ S, fun c y => ?_⟩
  have hc : IsFibrePushforward S c (τ.tubularPushforward (EquivariantMap.fst :
      EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G)) j hj κ S c) :=
    ⟨j, hj, κ, h.1, h.2.1, rfl⟩
  exact ⟨fun hy => hy.unique hc, fun hy => hy ▸ hc⟩

/-- The push-forward of a sum is the sum of the push-forwards. -/
theorem IsFibrePushforward.add (h : IsFibrePushforward S c x)
    (h' : IsFibrePushforward S c' x') : IsFibrePushforward S (c + c') (x + x') := by
  refine h.exists_addMonoidHom.elim fun Ψ hΨ => (hΨ _ _).2 ?_
  rw [map_add, (hΨ c x).1 h, (hΨ c' x').1 h']

end KTheory.ConjugationTwisting

end
