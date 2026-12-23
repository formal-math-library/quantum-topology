/-
The algebra structure on an internal Hom from an object to itself.
-/
import Canon.Lemmas.InternalEnd.Basic

/-!
# Internal endomorphisms

An internal Hom from an object `X` to itself is an algebra.  The construction
`TensorCat.InternalHom.toInternalEnd` of the proofs gives the only algebra of internal endomorphisms
in the official sense, `TensorCat.InternalEnd`, that has this internal Hom underneath.

## Main statements

* `Published2.Links.TensorCat.eq_toInternalEnd_iff`
-/

open CategoryTheory MonoidalCategory TensorCat

namespace Published2.Links.TensorCat

/-- **The algebra on an internal Hom**: an official algebra of internal endomorphisms of `X` is the
one that the proofs build from the internal Hom `h` exactly when `h` is its internal Hom.  This
holds for every monoidal category acting on a category. -/
theorem eq_toInternalEnd_iff {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M]
    [MonoidalLeftAction C M] {X : M} (h : InternalHom C X X) (A : InternalEnd C X) :
    A = h.toInternalEnd ↔ A.toInternalHom = h := by
  constructor
  · rintro rfl
    rfl
  · rintro rfl
    obtain ⟨i, m, hm⟩ := A
    have : m = (InternalHom.toInternalEnd i).monObj := by
      ext
      exact hm.1.trans (InternalHom.toInternalEnd i).mul_one_eq.1.symm
    subst this
    rfl

end Published2.Links.TensorCat
