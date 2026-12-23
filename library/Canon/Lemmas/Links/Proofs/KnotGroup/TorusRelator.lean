import Canon.Lemmas.FundamentalGroup.VanKampenCyclic
import Canon.Published3.Knot.TorusKnotGroup

/-!
# The relator of a torus knot group

The word `x ^ m * (y ^ n)⁻¹` is defined twice: as `FreeGroup.zpowRelator`, in the theorem of
Seifert and van Kampen for two pieces with infinite cyclic groups, and as the relator
`Published3.TorusKnotGroup.relator` of the group of a torus knot. So the groups that the two present
are the same.
-/

namespace Published.Links.TorusRelator

open Published3 (TorusKnotGroup)

/-- **The relators agree.** The word `FreeGroup.zpowRelator m n` is the word
`Published3.TorusKnotGroup.relator m n`. -/
theorem zpowRelator_eq_relator (m n : ℤ) : FreeGroup.zpowRelator m n = TorusKnotGroup.relator m n :=
  rfl

/-- The group with the relator `FreeGroup.zpowRelator m n` is the group
`Published3.TorusKnotGroup m n`, by an isomorphism that fixes the two generators. -/
theorem exists_presentedGroup_mulEquiv_torusKnotGroup (m n : ℤ) :
    ∃ e : PresentedGroup {FreeGroup.zpowRelator m n} ≃* TorusKnotGroup m n,
      e (.of 0) = TorusKnotGroup.a m n ∧ e (.of 1) = TorusKnotGroup.b m n :=
  ⟨.refl _, rfl, rfl⟩

end Published.Links.TorusRelator
