import Canon.Lemmas.FoundationalLemmas.FixedPoints.Coinduced
import Mathlib.CategoryTheory.Retract

/-!
# A spectrum is a retract of the fixed points of its trivial action

For a spectrum `A` with the trivial action the unit `A ⟶ A^{hG}` has a retraction, the underlying
map of the counit: so homotopy fixed points lose nothing of `A`, as in Freed–Hopkins (6.15).
-/

universe u

open CategoryTheory SequentialSpectrum

namespace FoundationalLemmas.FixedPoints

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- A spectrum is a retract of the homotopy fixed points of its trivial action. -/
theorem nonempty_retract_homotopyFixedPoints_trivial (R : Replacement G)
    (A : HomotopyCategory.{u}) :
    Nonempty (Retract A
      (R.homotopyFixedPoints.obj ((Action.trivialHomotopyFunctor G).obj A))) := by
  let e := eqToIso (trivial_comp_hoUnderlying G)
  refine ⟨⟨R.trivialAdjunction.unit.app A, (e.app _).inv ≫ (hoUnderlying G).map
    (R.trivialAdjunction.counit.app ((Action.trivialHomotopyFunctor G).obj A)) ≫ (e.app A).hom,
    ?_⟩⟩
  erw [← Category.assoc, e.inv.naturality (R.trivialAdjunction.unit.app A), Category.assoc,
    ← Category.assoc ((Action.trivialHomotopyFunctor G ⋙ hoUnderlying G).map
      (R.trivialAdjunction.unit.app A))]
  erw [Functor.comp_map, ← Functor.map_comp, R.trivialAdjunction.left_triangle_components,
    CategoryTheory.Functor.map_id]
  erw [Category.id_comp]
  exact (e.app A).inv_hom_id

end FoundationalLemmas.FixedPoints
