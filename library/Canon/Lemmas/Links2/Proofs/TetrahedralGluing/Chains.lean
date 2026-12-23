/-
Chains of cells of a gluing of tetrahedra, and the official cells.
-/
import Canon.Lemmas.Links2.Proofs.TetrahedralGluing.Subdivision
import Canon.Lemmas.Topology.TetrahedralGluing.ChainClasses

/-!
# Chains of cells of a gluing of tetrahedra

In the proofs two flags of a gluing have the cells of given dimensions in common if exchanges at the
other dimensions join them.  Officially this says that the flags lie in one orbit under the
involutions with the other numbers.

## Main results

* `Published2.Links.GluingCells.sameChain_iff`: the two descriptions agree.
-/

namespace Published2.Links.GluingCells

/-- **Chains of cells.**  Two flags of a gluing have the cells of the dimensions in `J` in common
exactly if they lie in one official cell for the involutions whose numbers are not in `J`. -/
theorem sameChain_iff {τ : Type} (K : TetrahedralGluing τ) (J : Finset (Fin 4))
    (x y : GluingFlag.Flag τ) : K.SameChain J x y ↔
      GluingFlag.Cell.mk K (J : Set (Fin 4))ᶜ x = GluingFlag.Cell.mk K (J : Set (Fin 4))ᶜ y := by
  refine ⟨fun h => h.invariant _ fun a ha z => GluingFlag.Cell.mk_adjacent ha z, fun h => ?_⟩
  have := GluingFlag.eq_of_mk_eq (f := fun z => K.SameChain J x z)
    (fun a ha z => propext ⟨fun h => h.trans (TetrahedralGluing.SameChain.step ha z).symm,
      fun h => h.trans (TetrahedralGluing.SameChain.step ha z)⟩) h
  exact this.mp (TetrahedralGluing.SameChain.refl x)

end Published2.Links.GluingCells
