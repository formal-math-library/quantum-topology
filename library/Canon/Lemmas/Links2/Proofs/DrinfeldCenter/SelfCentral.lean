/-
The central functor of the category of finite-dimensional representations to itself.
-/
import Canon.Lemmas.CategoryTheory.DeEquivariantization.RepExample

/-!
# Representations as a category over themselves

The proofs make the identity of the category of finite-dimensional representations of a group a
central functor (`Rep.FinDim.selfCentral`). Its functor to the centre is Mathlib's functor from a
braided category to its centre.

## Main statements

* `selfCentral_eq`
-/

universe u

open CategoryTheory

namespace Published2.Links.DrinfeldCenter

/-- **The central functor of the proofs** consists of Mathlib's functor from the braided category of
finite-dimensional representations to its centre and of Mathlib's monoidal structure on it, for
every group and every field. -/
theorem selfCentral_eq (k G : Type u) [Field k] [Group G] :
    ∃ h : (Center.ofBraided (Rep.FinDim k G)).Braided,
      h.toMonoidal = inferInstanceAs (Center.ofBraided (Rep.FinDim k G)).Monoidal ∧
        Rep.FinDim.selfCentral k G = { toCenter := Center.ofBraided (Rep.FinDim k G) } :=
  ⟨(Rep.FinDim.selfCentral k G).braided, rfl, rfl⟩

end Published2.Links.DrinfeldCenter
