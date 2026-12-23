import Canon.Lemmas.InfinityCat.MonoidNerveEdges

/-!
# The objects of the actions of a monoid on itself

Over `[n]` the objects of the action of a monoid on itself from the left are the families of `n + 1`
elements, whose last entry is the marked one, and those of the action from the right the same
families, whose first entry is the marked one.

## Main results

* `FurtherTheory.MonoidObjects.exists_selfTensored`, `exists_rightSelfTensored`: each family is the
  marked family of an object.
* `FurtherTheory.MonoidObjects.rightSelfTensored_target`: the action from the right leaves out the
  first entry.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat MonoidNerve

namespace FurtherTheory.MonoidObjects

variable (M : Type u) [Monoid M] {n : ℕ}

/-- Each family is the marked family of an object of the action from the left. -/
theorem exists_selfTensored (z : Fin (n + 1) → M) :
    ∃ s : (selfTensored (proj M) : SSet.{u}) _⦋0⦌,
      (selfTensored.toBase (proj M)).app _ s = NDelta.pt (fun _ => ⦋n⦌) ∧
        (selfTensored.source (proj M)).app _ s = vertex M z := by
  obtain ⟨σ, -, h₁, h₂⟩ := selfTensored.exists_extension
    (isDeltaMonoidal_proj M).isCoCartesianFibration
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (Subcomplex.isInitialBot.to _)
    (yonedaEquiv.symm (NDelta.pt fun _ => ⦋n⦌)) (yonedaEquiv.symm (vertex M z))
    (Subcomplex.isInitialBot.hom_ext _ _)
    (by
      rw [yonedaEquiv_symm_comp, proj_vertex]
      refine Eq.trans ?_ (yonedaEquiv_symm_comp _ (NDelta.addMarked.{u})).symm
      exact congrArg yonedaEquiv.symm (((nerveMap_app_mk₀ DeltaN.addMarked.{u}.op
        (op (DeltaN.of fun _ : Fin 1 => ⦋n⦌))).trans (ComposableArrows.ext₀ rfl)).symm :
        NDelta.pt (fun _ => ⦋n + 1⦌) = (NDelta.addMarked.{u}).app _ (NDelta.pt fun _ => ⦋n⦌)))
    (Subcomplex.isInitialBot.hom_ext _ _)
  exact ⟨yonedaEquiv σ, by rw [← SSet.yonedaEquiv_comp, h₁, Equiv.apply_symm_apply],
    by rw [← SSet.yonedaEquiv_comp, h₂, Equiv.apply_symm_apply]⟩

/-- Each family is the marked family of an object of the action from the right. -/
theorem exists_rightSelfTensored (z : Fin (n + 1) → M) :
    ∃ s : (rightSelfTensored (proj M) : SSet.{u}) _⦋0⦌,
      (rightSelfTensored.toBase (proj M)).app _ s = NDelta.pt (fun _ => ⦋n⦌) ∧
        (rightSelfTensored.source (proj M)).app _ s = vertex M z := by
  obtain ⟨σ, -, h₁, h₂⟩ := rightSelfTensored.exists_extension
    (isDeltaMonoidal_proj M).isCoCartesianFibration
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (Subcomplex.isInitialBot.to _)
    (yonedaEquiv.symm (NDelta.pt fun _ => ⦋n⦌)) (yonedaEquiv.symm (vertex M z))
    (Subcomplex.isInitialBot.hom_ext _ _)
    (by
      rw [yonedaEquiv_symm_comp, proj_vertex]
      refine Eq.trans ?_ (yonedaEquiv_symm_comp _ (NDelta.addMarkedFirst.{u})).symm
      exact congrArg yonedaEquiv.symm (((nerveMap_app_mk₀ DeltaN.addMarkedFirst.{u}.op
        (op (DeltaN.of fun _ : Fin 1 => ⦋n⦌))).trans (ComposableArrows.ext₀ rfl)).symm :
        NDelta.pt (fun _ => ⦋n + 1⦌) = (NDelta.addMarkedFirst.{u}).app _ (NDelta.pt fun _ => ⦋n⦌)))
    (Subcomplex.isInitialBot.hom_ext _ _)
  exact ⟨yonedaEquiv σ, by rw [← SSet.yonedaEquiv_comp, h₁, Equiv.apply_symm_apply],
    by rw [← SSet.yonedaEquiv_comp, h₂, Equiv.apply_symm_apply]⟩

/-- An object of the action on itself from the right leaves out the first entry of its marked
family. -/
theorem rightSelfTensored_target (x : (rightSelfTensored (proj M) : SSet.{u}) _⦋0⦌)
    {z : Fin (n + 1) → M}
    (hx : (rightSelfTensored.toBase (proj M)).app _ x = NDelta.pt (fun _ => ⦋n⦌))
    (hz : (rightSelfTensored.source (proj M)).app _ x = vertex M z) :
    (rightSelfTensored.toOperad (proj M)).app _ x = vertex M (fun i => z i.succ) := by
  have hp : (proj M).app _ (ihomEdge x.1) = ComposableArrows.mk₁
      (opHom.{u} (SimplexCategory.δ (0 : Fin (n + 2)))) := by
    rw [← ihomEdge_map_app, show ((ihom (Δ[1] : SSet.{u})).map (proj M)).app _ x.1 =
      (NDelta.markedFirstArrow.{u}).app _ ((rightSelfTensored.toBase (proj M)).app _ x) from x.2.2,
      hx]
    exact ihomEdge_curry_nerveHomotopy _ _
  rw [← barMap_δ_zero M z]
  exact (ihomEdge_δ_zero_eq x.1).symm.trans
    (edge_target M _ ((ihomEdge_δ_one_eq x.1).trans hz) hp)

end FurtherTheory.MonoidObjects
