import Canon.Lemmas.TensorCat.GCrossed.Nondegenerate.Criterion
import Canon.Published2.Equivariantization.RepObjects

/-!
# Equivariant sums of unit objects

The proofs on the equivariantization of a braided `G`-crossed fusion category use the equivariant
objects whose underlying object has no simple constituent other than the unit object. They are the
copy of the representations of `G` in the equivariantization.

## Main results

* `Published2.Links.Equivariantization.isUnitSum_iff`: an object of a fusion category has only the
  unit object as a simple constituent exactly when it is a direct sum of copies of the unit object.
* `Published2.Links.Equivariantization.unitSumObjects_eq`: the two classes of equivariant objects
  agree.
-/

open CategoryTheory Limits MonoidalCategory TensorCat

universe w w' v u

namespace Published2.Links.Equivariantization

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

include k in
/-- In a fusion category the unit object is the only simple constituent of `X` if and only if `X` is
a finite direct sum of copies of the unit object. -/
theorem isUnitSum_iff (X : C) :
    IsUnitSum X ↔
      ∃ (n : ℕ) (b : Bicone fun _ : Fin n ↦ 𝟙_ C), Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  constructor
  · intro hX
    obtain ⟨D⟩ := hX.nonempty_decomposition k
    obtain ⟨b, hb, h⟩ := D.exists_bicone
    exact ⟨D.n, b, h, ⟨eqToIso hb.symm⟩⟩
  · rintro ⟨n, b, ⟨hb⟩, ⟨e⟩⟩
    exact (IsUnitSum.of_total b.ι b.π (IsBilimit.total hb)
      fun _ => isUnitSum_tensorUnit k).of_iso e.symm

variable {k} {G : Type w'} [Group G]

/-- **The representations in an equivariantization.** For every braided `G`-crossed fusion category
the equivariant sums of unit objects of the proofs are the official copy of the representations of
`G` in the equivariantization. -/
theorem unitSumObjects_eq (S : BraidedGCrossed k G C) :
    S.unitSumObjects = Published2.Equivariantization.repObjects S.action :=
  funext fun X => propext (isUnitSum_iff k X.obj)

end Published2.Links.Equivariantization
