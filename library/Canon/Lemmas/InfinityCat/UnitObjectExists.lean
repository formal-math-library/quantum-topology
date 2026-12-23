import Canon.InfinityCat.UnitAndTensor
import Canon.Lemmas.InfinityCat.CoCartesianTransport

/-!
# Symmetric monoidal infinity-categories have unit objects

The fibre over the pointed set with no other element is equivalent to a point, so it has an
object, and its image under the functor of the map to the set with one other element is a unit
object.

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.exists_unit_object`.
-/

universe u

open CategoryTheory SSet Simplicial Limits Opposite

namespace InfinityCat.SymmetricMonoidalInfinityCategory

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- The fibre over the pointed set with no other element has an object. -/
theorem nonempty_fibre_zero :
    Nonempty ((fibre C.proj (NFin.pt 0) : SSet.{u}) _⦋0⦌) := by
  obtain ⟨F, -, hF⟩ := C.isSymmetricMonoidal.segal 0
  obtain ⟨-, -, G, -, -⟩ := hF
  exact ⟨((Pi.lift (fun i : Fin 0 => i.elim0) :
      (Δ[0] : SSet.{u}) ⟶ ∏ᶜ fun _ : Fin 0 => (fibre C.proj (NFin.pt 1) : SSet.{u})) ≫ G).app _
    (SSet.stdSimplex.obj₀Equiv.symm 0)⟩

/-- A symmetric monoidal infinity-category has a unit object. -/
theorem exists_unit_object : ∃ x, C.IsUnitObject x := by
  obtain ⟨z⟩ := C.nonempty_fibre_zero
  obtain ⟨F, hF⟩ := C.isSymmetricMonoidal.isCoCartesianFibration.exists_isAssociatedFunctor
    (NFin.fold.{u} 0)
  exact ⟨F.app _ z, F, z, hF, rfl⟩

end InfinityCat.SymmetricMonoidalInfinityCategory
