import Canon.AlgebraicTopology.Spectrum.Symmetric.Truncation

/-!
# The levelwise product of a family of simplicial sets

`SSet.SymmetricSpectrum.piLevel` is the product in the category of simplicial sets.

## Main results

* `FoundationalLemmas.SymmetricTruncation.nonempty_isLimit_piLevel`: with the evaluations as
  projections, it is a limit fan.
-/

universe u

open CategoryTheory Limits

namespace FoundationalLemmas.SymmetricTruncation

/-- The evaluations make `piLevel ι Y` the product of the family `Y`. -/
theorem nonempty_isLimit_piLevel (ι : Type) (Y : ι → SSet.{u}) :
    Nonempty (IsLimit (Fan.mk (f := Y) (SSet.SymmetricSpectrum.piLevel ι Y) fun i ↦
      { app := fun j ↦ TypeCat.ofHom fun y : (SSet.SymmetricSpectrum.piLevel ι Y).obj j ↦ y i
        naturality := fun _ _ _ ↦ rfl })) :=
  ⟨Fan.IsLimit.mk _
    (fun s ↦
      { app := fun j ↦ TypeCat.ofHom fun x i ↦ (s.proj i).app j x
        naturality := fun _ _ θ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ funext fun i ↦
          NatTrans.naturality_apply (s.proj i) θ x })
    (fun _ _ ↦ rfl)
    fun _ _ h ↦ SSet.hom_ext fun j ↦ ConcreteCategory.hom_ext _ _ fun x ↦ funext fun i ↦
      congrArg (fun g ↦ g.app j x) (h i)⟩

end FoundationalLemmas.SymmetricTruncation
