/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bimod.Twisted
import Canon.Lemmas.Links2.TwistedBimodule

/-!
# Bimodules twisted by an endomorphism

For an algebra `A` of a monoidal category, the `A`-`A`-bimodules of the proofs are those of
Mathlib. The proofs twist them by endomorphisms of `A` in the same way as
`Published2.twistedBimodule`.

## Main results

* `Published2.Links.TwistedBimodule.twisted_eq`: the twisted bimodules agree.
* `Published2.Links.TwistedBimodule.twistedIdIso_eq`: the isomorphism of a bimodule twisted by the
  identity with the bimodule itself is the equality of the two.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published2.Links.TwistedBimodule

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : Mon C}

/-- **The twisted bimodules agree.** For every endomorphism `σ` of the algebra `A` and every
`A`-`A`-bimodule `N`, the bimodule `BimodCatB.twisted σ N` is `Published2.twistedBimodule`. -/
theorem twisted_eq (σ : A.X ⟶ A.X) [IsMonHom σ] (N : BimodCatB A) :
    BimodCatB.twisted σ N = twistedBimodule (Mon.Hom.mk σ) N :=
  rfl

/-- **Twisting by the identity.** For every `A`-`A`-bimodule `N`, the isomorphism
`BimodCatB.twistedIdIso N` is the equality of `N` with its twist `Published2.twistedBimodule` by
the identity. -/
theorem twistedIdIso_eq (N : BimodCatB A) :
    BimodCatB.twistedIdIso N =
      eqToIso (C := BimodCatB A) ((twisted_eq (𝟙 A.X) N).trans (twistedBimodule_id N)) :=
  Iso.ext <| Bimod.hom_ext _ _ <| Eq.symm <|
    eqToHom_map (BimodCatB.forget A) ((twisted_eq (𝟙 A.X) N).trans (twistedBimodule_id N))

end Published2.Links.TwistedBimodule
