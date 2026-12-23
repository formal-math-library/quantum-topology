import Canon.InfinityCat.PresentablyMonoidal
import Canon.Lemmas.DerivedGeometry.SimplicialModules.SlotColimits
import Canon.Lemmas.FurtherTheory.InfinityCat.TensorFunctorColimits

/-!
# Tensor products of modules over a simplicial algebra preserve colimits

The transports of pairs with a fixed member preserve colimits, so every tensor product of modules
over a simplicial algebra preserves small colimits in each variable.

## Main results

* `FurtherTheory.SimplicialModules.preservesColimitsInEachVariable_algebraModules`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.SimplicialModuleTuple

namespace FurtherTheory.SimplicialModules

variable {k : Type u} [CommRing k]

/-- **Tensor products of modules over a simplicial algebra preserve small colimits in each
variable.** -/
theorem preservesColimitsInEachVariable_algebraModules (A : SimplicialObject (CommAlgCat.{u} k))
    (hA : IsSymmetricMonoidal (algebraModulesProj A))
    (hco : SSet.IsCocomplete.{u} (underlying (algebraModulesProj A) : SSet.{u + 1}))
    {T : _} (hT : SymmetricMonoidalInfinityCategory.IsTensorProduct ⟨_, algebraModulesProj A, hA⟩ T) :
    PreservesColimitsInEachVariable.{u} T := by
  have := hA.isCoCartesianFibration.1
  have : Quasicategory (underlying (algebraModulesProj A) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  refine preservesColimitsInEachVariable_of_isTensorFunctor ⟨_, algebraModulesProj A, hA⟩ hco
    (fun i V G hG => (preservesSmallColimits_iff _).2 fun K _ => ?_) hT
  obtain ⟨F, ι, hι⟩ := exists_transportFunctor A (FinPtd.fold.{u + 1} 2)
  obtain ⟨l, N, hl, hl'⟩ := exists_localisation_isTensorFunctor ι hι hG
  exact preservesColimitsOfShape_of_slotTransport ι hι N hl hl' K

end FurtherTheory.SimplicialModules
