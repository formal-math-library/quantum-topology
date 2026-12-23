/-
The monoidal category of representations of a quasi-bialgebra, in the proofs and officially.
-/
import Canon.Lemmas.QuasiHopf.Monoidal
import Canon.Published2.QuasiHopf.Monoidal

/-!
# The monoidal category of representations of a quasi-bialgebra

The proofs and the official library each make the finite-dimensional representations of a
quasi-bialgebra a monoidal category.  The two structures are equal, with their associativity and
unit constraints.

## Main results

* `Published2.Links.QuasiHopf.monoidalCategory_eq`: the monoidal categories.
* `Published2.Links.QuasiHopf.associator_eq`, `Published2.Links.QuasiHopf.lidIso_eq`: the
  associativity constraint and the left unit constraint.
-/

open CategoryTheory

universe u v

namespace Published2.Links.QuasiHopf

open Hopf.QuasiBialgebra (Rep)

variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H] {Q : Hopf.QuasiBialgebra k H}

/-- **Left unit constraints agree**: the isomorphism of `k ⊗ M` with `M` is that of the official
monoidal category. -/
theorem lidIso_eq (M : Rep Q) :
    Rep.lidIso M = (Published2.QuasiHopf.monoidalCategory Q).leftUnitor M :=
  rfl

/-- **Associativity constraints agree**: the action of the associator, followed by moving the
brackets, is that of the official monoidal category. -/
theorem associator_eq (M N P : Rep Q) :
    Rep.associator M N P = (Published2.QuasiHopf.monoidalCategory Q).associator M N P :=
  Iso.ext (Hopf.FDRep.hom_ext rfl)

variable (Q) in
/-- **Monoidal categories agree**: the two monoidal structures on the representations of a
quasi-bialgebra are equal. -/
theorem monoidalCategory_eq :
    (Rep.instMonoidalCategory : MonoidalCategory (Rep Q)) =
      Published2.QuasiHopf.monoidalCategory Q := by
  have key : ∀ M N : MonoidalCategory (Hopf.FDRep k H),
      M.toMonoidalCategoryStruct = N.toMonoidalCategoryStruct → M = N := by
    rintro ⟨⟩ ⟨⟩ rfl
    rfl
  have h : Rep.associator (Q := Q) = (Published2.QuasiHopf.monoidalCategory Q).associator :=
    funext fun M => funext fun N => funext fun P => associator_eq M N P
  refine key _ _ ?_
  change MonoidalCategoryStruct.mk _ _ _ _ _ Rep.associator _ _ = _
  rw [h]
  rfl

end Published2.Links.QuasiHopf
