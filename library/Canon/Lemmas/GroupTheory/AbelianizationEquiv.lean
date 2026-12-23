/-
Homomorphisms that are the abelianisation followed by an isomorphism.
-/
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Identifications of the abelianisation of a group

A homomorphism from a group `G` to a commutative group `A` is the abelianisation `G → Gᵃᵇ`
followed by an isomorphism `Gᵃᵇ ≃* A` exactly when it is surjective and its kernel is the
commutator subgroup of `G`.
-/

namespace Abelianization

variable {G A : Type*} [Group G] [CommGroup A]

/-- The abelianisation followed by an isomorphism is surjective. -/
theorem surjective_mulEquiv_comp_of (e : Abelianization G ≃* A) :
    Function.Surjective (e.toMonoidHom.comp (Abelianization.of : G →* Abelianization G)) :=
  e.surjective.comp QuotientGroup.mk_surjective

/-- The kernel of the abelianisation followed by an isomorphism is the commutator subgroup. -/
theorem ker_mulEquiv_comp_of (e : Abelianization G ≃* A) :
    (e.toMonoidHom.comp (Abelianization.of : G →* Abelianization G)).ker = commutator G := by
  ext g
  rw [MonoidHom.mem_ker, ← Abelianization.ker_of, MonoidHom.mem_ker, MonoidHom.comp_apply]
  exact e.map_eq_one_iff

/-- A surjective homomorphism to a commutative group whose kernel is the commutator subgroup is
the abelianisation followed by an isomorphism. -/
theorem exists_mulEquiv_comp_of_eq (a : G →* A) (ha : Function.Surjective a)
    (hker : a.ker = commutator G) :
    ∃ e : Abelianization G ≃* A, e.toMonoidHom.comp Abelianization.of = a :=
  ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective a ha), MonoidHom.ext fun _ => rfl⟩

end Abelianization
