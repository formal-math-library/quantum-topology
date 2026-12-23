import Canon.Lemmas.QuantumGroup.SmallFrobenius.WeightFunctional
import Canon.Published.QuantumGroup.PlusMinus

/-!
# The two maps from Lusztig's algebra to the quantum group

For a Cartan datum of finite type, the maps `QuantumGroup.Uq.posFormMap` and
`QuantumGroup.Uq.negFormMap` from Lusztig's algebra to the generic quantum group of the root
lattice are the maps `Published.QuantumGroup.plusHom` and `Published.QuantumGroup.minusHom`, which
are defined for every Cartan datum and every lattice.

## Main results

* `posFormMap_eq_plusHom`, `negFormMap_eq_minusHom`: the maps are equal.
-/

open QuantumGroup

namespace Published.Links.PlusMinus

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hC : C.IsFiniteType)

/-- The map `QuantumGroup.Uq.posFormMap`, with `θ_i ↦ E_i`, is `Published.QuantumGroup.plusHom` for
the parameter `q` and the root lattice. -/
theorem posFormMap_eq_plusHom :
    Uq.posFormMap hC =
      Published.QuantumGroup.plusHom (Or.inl rfl) (RootDatum.rootLattice C) := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨a, rfl⟩ := LusztigAlgebraB.mk_surjective (C := C) x
  exact LusztigAlgebraB.liftOfSerre_mk ..

/-- The map `QuantumGroup.Uq.negFormMap`, with `θ_i ↦ F_i`, is `Published.QuantumGroup.minusHom` for
the parameter `q` and the root lattice. -/
theorem negFormMap_eq_minusHom :
    Uq.negFormMap hC =
      Published.QuantumGroup.minusHom (Or.inl rfl) (RootDatum.rootLattice C) := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨a, rfl⟩ := LusztigAlgebraB.mk_surjective (C := C) x
  exact LusztigAlgebraB.liftOfSerre_mk ..

end Published.Links.PlusMinus
