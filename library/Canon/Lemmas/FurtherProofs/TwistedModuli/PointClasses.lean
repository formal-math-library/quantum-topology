/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass
import Canon.Lemmas.FurtherProofs.TwistedModuli.IrreducibleParts

/-!
# Line bundles on a variety with one complex point

A scheme of finite type over the complex numbers with at most one complex point has at most one
point, so all its line bundles are trivial.

## Main results

* `TwistedModuli.subsingleton_lineClass`
-/

open AlgebraicGeometry CategoryTheory StatementNotions StatementNotions.SchemePoints

namespace TwistedModuli

/-- **Line bundles on a variety with at most one complex point** are trivial. -/
theorem subsingleton_lineClass {X : Over (Spec (CommRingCat.of ℂ))} [LocallyOfFiniteType X.hom]
    [Subsingleton (analyticPoints X)] : Subsingleton X.left.LineClass := by
  have : Subsingleton X.left := by
    refine ⟨fun x y => ?_⟩
    by_contra h
    obtain ⟨U, hU, h⟩ := exists_isOpen_xor_mem h
    obtain ⟨hx, hy⟩ : U.Nonempty ∧ Uᶜ.Nonempty :=
      h.elim (fun h => ⟨⟨x, h.1⟩, ⟨y, h.2⟩⟩) fun h => ⟨⟨y, h.1⟩, ⟨x, h.2⟩⟩
    obtain ⟨p, hp⟩ := exists_basePoint_mem hU.isLocallyClosed hx
    obtain ⟨q, hq⟩ := exists_basePoint_mem hU.isClosed_compl.isLocallyClosed hy
    exact hq (Subsingleton.elim p q ▸ hp)
  exact subsingleton_of_forall_eq 1 Scheme.LineClass.eq_one_of_subsingleton

end TwistedModuli
