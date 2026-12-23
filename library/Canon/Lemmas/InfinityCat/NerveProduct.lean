import Canon.Lemmas.InfinityCat.NerveElements
import Mathlib.CategoryTheory.Pi.Basic

/-!
# The nerve of a product of categories

The nerve of a product of categories is the product of the nerves of the factors: a simplex of
the nerve of a product category is a chain of composable arrows in the product, that is, one
chain of composable arrows in every factor.

## Main results

* `InfinityCat.isIso_pi_lift_nerveMap_eval`: the map from the nerve of a product of categories
  to the product of the nerves, given by the nerves of the evaluation functors, is an
  isomorphism.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

/-- The nerve of a product of categories is the product of the nerves: the map from the nerve
of the product category to the product of the nerves given by the nerves of the evaluation
functors is an isomorphism. -/
theorem isIso_pi_lift_nerveMap_eval {I : Type} (C : I → Type u) [∀ i, Category.{v} (C i)]
    [HasProduct fun i => nerve (C i)] :
    IsIso (Pi.lift fun i => nerveMap (Pi.eval C i)) := by
  have hπ : ∀ (Δ : SimplexCategoryᵒᵖ) (i : I) (σ : (nerve (∀ i, C i)).obj Δ),
      (Pi.π (fun i => nerve (C i)) i).app Δ
        ((Pi.lift fun i => nerveMap (Pi.eval C i)).app Δ σ) = σ ⋙ Pi.eval C i := fun Δ i σ =>
    congrArg (fun φ => φ.app Δ σ) (Pi.lift_π (fun i => nerveMap (Pi.eval C i)) i)
  rw [NatTrans.isIso_iff_isIso_app]
  intro Δ
  refine (isIso_iff_bijective _).2 ⟨fun σ τ h => ?_, fun y => ?_⟩
  · exact Functor.pi_ext _ _ fun i => by rw [← hπ, ← hπ, h]
  · refine ⟨Functor.pi' fun i => (Pi.π (fun i => nerve (C i)) i).app Δ y,
      pi_obj_ext _ _ _ fun i => (hπ Δ i _).trans ?_⟩
    exact Functor.pi'_eval _ i

end InfinityCat
