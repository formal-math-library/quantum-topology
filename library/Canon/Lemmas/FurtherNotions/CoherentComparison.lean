import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.InverseOverBase

/-!
# Strict transformations of cocones as equivalences

A natural transformation of cocones in a category `D` gives an equivalence of their images under a
map from the nerve of `D` to a simplicial set, when the map sends its components to invertible
edges.

## Main results

* `FurtherNotions.areNaturallyEquivalent_nerveCocone`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  Limits

noncomputable section

namespace FurtherNotions

variable {J D : Type u} [Category.{v} J] [Category.{v} D] {F F' : J ⥤ D} {c : Cocone F}
  {c' : Cocone F'}

/-- **A transformation of cocones with components that become invertible is an equivalence.** -/
theorem areNaturallyEquivalent_nerveCocone (α : F ⟶ F') (β : c.pt ⟶ c'.pt)
    (w : ∀ j, c.ι.app j ≫ β = α.app j ≫ c'.ι.app j) {Y : SSet.{max u v}} (Φ : nerve D ⟶ Y)
    (hα : ∀ j, IsInvertibleEdge (Edge.mk' (Φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (α.app j)))))
    (hβ : IsInvertibleEdge (Edge.mk' (Φ.app (op ⦋1⦌) (ComposableArrows.mk₁ β)))) :
    AreNaturallyEquivalent (nerveCocone c ≫ Φ) (nerveCocone c' ≫ Φ) := by
  let pairs : nerve J ⊗ Δ[1] ⟶ nerve (Fin 2 × J) :=
    { app := fun n => ↾fun σt =>
        (SimplexCategory.toCat.map (stdSimplex.objEquiv σt.2)).toFunctor.prod' σt.1
      naturality := fun _ _ _ => rfl }
  let τ : transformationFunctor c.ι ⟶ transformationFunctor c'.ι :=
    Functor.uncurry.map (ComposableArrows.homMk₁ α ((Functor.const J).map β)
      (NatTrans.ext (funext w)))
  refine ⟨pairs ▷ Δ[1] ≫ nerveHomotopy τ ≫ Φ, ?_, ?_, IsInvertibleTransformation.restrict ?_ pairs⟩
  · rw [ι₀_comp_assoc, ι₀_nerveHomotopy_assoc]
    rfl
  · rw [ι₁_comp_assoc, ι₁_nerveHomotopy_assoc]
    rfl
  intro k
  obtain ⟨⟨ε, j⟩, rfl⟩ := nerveEquiv.symm.surjective k
  have e := (component_comp (nerveHomotopy τ) Φ (nerveEquiv.symm (ε, j))).trans
    (congrArg (Φ.app _) (component_nerveHomotopy τ (ε, j)))
  rcases Fin.exists_fin_two.1 ⟨ε, rfl⟩ with rfl | rfl
  · exact isInvertibleEdge_of_edge_eq (f := Edge.mk' _) e.symm (hα j)
  · exact isInvertibleEdge_of_edge_eq (f := Edge.mk' _) e.symm hβ

end FurtherNotions
