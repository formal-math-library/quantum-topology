/-
Composing a bordism with corners with isomorphisms, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.CornerBordism.Iso
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Reparam
import Canon.Published2.TwoBordism.Composition

/-!
# Bordisms with corners, composed with isomorphisms of their bottom and their top

An isomorphism of bordisms is composed with a bordism with corners by reading the bottom or the top
through it, both in the proofs (`Canon.CornerBordism.precomp`, `Canon.CornerBordism.postcomp`) and
officially (`Published2.TwoBordism.precomp`, `Published2.TwoBordism.postcomp`).  The two operations
are the same.

## Main results

* `Published2.Links.CornerBordism.official_precomp`
* `Published2.Links.CornerBordism.official_postcomp`
-/

noncomputable section

namespace Published2.Links.CornerBordism

variable {m : ℕ} {X Y : Canon.ClosedOrientedManifold m} {W₀ W W' W₁ : Canon.Bordism X Y}

/-- **Isomorphisms at the bottom.**  The composite of an isomorphism with a bordism with corners is
the official composite. -/
theorem official_precomp (φ : Canon.Bordism.Iso W₀ W) (M : Canon.CornerBordism W W') :
    official (M.precomp φ) = Published2.TwoBordism.precomp (isoEquiv φ) (official M) :=
  rfl

/-- **Isomorphisms at the top.**  The composite of a bordism with corners with an isomorphism is the
official composite. -/
theorem official_postcomp (M : Canon.CornerBordism W W') (ψ : Canon.Bordism.Iso W' W₁) :
    official (M.postcomp ψ) = Published2.TwoBordism.postcomp (official M) (isoEquiv ψ) :=
  rfl

end Published2.Links.CornerBordism

end
