/-
Fully dualizable objects in a model of (∞,n)-categories and the universal part with duals.
-/
import Canon.HigherCat.ModelObject.Proofs.UniversalPart

/-!
# Fully dualizable objects in a model and the universal part with duals

Let `D` be a symmetric monoidal `(∞, n)`-category that is formed in a model of `(∞, n)`-categories.
In Lurie's definition (Definition 2.3.21) an object of `D` is fully dualizable when it belongs to
the essential image of the functor to `D` from its part with duals, which is characterised by a
universal property (Claim 2.3.19).  `HigherCat.SymmMonoidalObject.fullyDualizableSpace` asks for any
symmetric monoidal functor to `D` and any fully dualizable object of its source, and comes to the
same.

## Main results

* `FurtherNotions.nonempty_fullyDualizablePart_and_mem_iff`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.InftyNCat HigherCat.SymmMonoidalObject

namespace FurtherNotions

variable {n : ℕ} {C : SSet.{u + 1}} {L : nerve (InftyNCat.{u} n) ⟶ C}

/-- **Fully dualizable objects as Lurie defines them**, in a model `C` of `(∞, n)`-categories.  A
symmetric monoidal `(∞, n)`-category `D` that is formed in `C` has a part `Dfd` with duals, with a
symmetric monoidal functor `i` to `D` such that every symmetric monoidal functor `F` to `D` from a
category with duals is isomorphic to `i ∘ f` for some `f`, which is unique up to isomorphism.  The
objects of `fullyDualizableSpace` are exactly the objects of `D` that are isomorphic to `i(x)` for
some object `x` of `Dfd`. -/
theorem nonempty_fullyDualizablePart_and_mem_iff (hL : IsModel L) (D : SymmMonoidalObject C) :
    ∃ (Dfd : SegalGamma ⥤ InftyNCat.{u} n)
      (i : SSet.Edge (SSet.diagramVertex (imageDiagram L Dfd)) (SSet.diagramVertex D.diagram)),
      IsSymmetricMonoidalComplete (Dfd ⋙ ObjectProperty.ι _) ∧ HasDuals (Dfd ⋙ ObjectProperty.ι _) ∧
      (∀ A : SegalGamma ⥤ InftyNCat.{u} n,
        IsSymmetricMonoidalComplete (A ⋙ ObjectProperty.ι _) → HasDuals (A ⋙ ObjectProperty.ι _) →
        ∀ F : SSet.Edge (SSet.diagramVertex (imageDiagram L A)) (SSet.diagramVertex D.diagram),
          ∃ f, Nonempty (SSet.Edge.CompStruct f i F) ∧
            ∀ f', Nonempty (SSet.Edge.CompStruct f' i F) →
              Nonempty (SSet.Edge.CompStruct f (SSet.Edge.id _) f')) ∧
      ∀ v : (objectSpace L D) _⦋0⦌, v ∈ (fullyDualizableSpace L hL D).obj (op ⦋0⦌) ↔
        ∃ (x : (Dfd.obj (1 : ℕ)).obj.Obj) (σ : C _⦋2⦌),
          C.δ 2 σ = ((nerve.edgeMk (pick x)).map L).edge ∧
            C.δ 0 σ = (SSet.evalAt C (SegalGamma.vertex (1 : ℕ))).app _ i.edge ∧
            C.δ 1 σ = (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).edge := by
  obtain ⟨E, i, hE, hd, h, hv⟩ := exists_universalPart_of_isModel hL D
  exact ⟨E, i, hE, hd, fun A hA hAd F => (h A hA hAd F).1.imp fun f hf =>
    ⟨hf, fun f' => (h A hA hAd F).2 f f' hf⟩, hv⟩

end FurtherNotions
