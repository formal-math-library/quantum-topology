import Canon.Lemmas.ComplementaryLemmas.CartesianStructure.Products
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.CartesianFamily
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.Intervals
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.MonoidDiagram
import Canon.Lemmas.InfinityCat.KanExtension.ProductDiagrams

/-!
# Diagrams on the intervals of an object that are products of their values at the cells

## Main results

* `InfinityCat.IsMonoidDiagram.sendsCellsToProducts`: monoid diagrams in these terms.
* `InfinityCat.SendsCellsToProducts.isProductDiagram`: the product diagrams that such a map gives.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

open ComplementaryLemmas

/-- A family of edges is a product cone if its members are, in another order. -/
theorem isProductCone_edgeFan_of_equiv {X : SSet.{u}} {ι ι' : Type} {x : X _⦋0⦌} {a : ι → X _⦋0⦌}
    (e : ∀ i, Edge x (a i)) (σ : ι' ≃ ι) (h : IsProductCone (edgeFan fun i => e (σ i))) :
    IsProductCone (edgeFan e) := by
  have key : ∀ {i j : ι} (h : i = j), Truncated.HomotopyCategory.homMk (e j).toTruncated =
      𝟙 _ ≫ Truncated.HomotopyCategory.homMk (e i).toTruncated ≫
        (eqToIso (congrArg (fun i => hoObj (a i)) h)).hom := by
    rintro i _ rfl
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact CartesianStructure.isProductCone_of_iso (c := edgeFan e) (c' := edgeFan fun i => e (σ i))
    σ.symm (Iso.refl _)
    (fun i => eqToIso (congrArg (fun i => hoObj (a i)) (σ.apply_symm_apply i)))
    (fun i => key (σ.apply_symm_apply i)) h

variable {n : ℕ} {Z X : SSet.{u}} {r : Z ⟶ NDelta.{u} n} {W : Z ⟶ X}

/-- A monoid diagram sends the objects of `Δⁿ` to products. -/
theorem IsMonoidDiagram.sendsCellsToProducts {M : NDelta.{u} n ⟶ X} (hM : IsMonoidDiagram M) :
    SendsCellsToProducts (𝟙 _) M := by
  intro I y z e hy he _
  obtain rfl : y = NDelta.pt I := hy
  obtain rfl : z = fun _ => NDelta.corolla n := funext fun c =>
    (e c).tgt_eq.symm.trans
      ((congrArg ((NDelta.{u} n).δ 0) (he c)).trans (NDelta.cellEdge I c).tgt_eq)
  obtain rfl : e = NDelta.cellEdge I := funext fun c => Edge.ext (he c)
  exact hM I

open InertArrow in
/-- A map on the intervals of `I` that goes over coCartesian edges to a map that sends objects to
products is a product diagram. -/
theorem SendsCellsToProducts.isProductDiagram (hW : SendsCellsToProducts r W)
    {I : Fin n → SimplexCategory} {Φ : nerve (Intervals.{u} I) ⟶ Z}
    (hΦ : Φ ≫ r = nerveMap (Functor.Fiber.fiberInclusion ⋙ target n))
    (hΦ' : ∀ e, IsCoCartesianEdge r (Φ.app _ e)) : IsProductDiagram (cell I) (Φ ≫ W) := by
  intro b
  obtain ⟨σ, hσ⟩ := exists_equiv_cells b
  refine isProductCone_edgeFan_of_equiv _ σ ?_
  refine hW (fun d => (nerve.edgeMk (σ d).2.some).map Φ)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ (op ⦋0⦌)) (nerveEquiv.symm b))
    (fun d => ?_) fun d => hΦ' _
  obtain ⟨f, hf⟩ := hσ d
  rw [Subsingleton.elim (σ d).2.some f]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ (op ⦋1⦌)) (ComposableArrows.mk₁ f)).trans
    ((nerveMap_app_mk₁ (Functor.Fiber.fiberInclusion ⋙ target n) f).trans
      (congrArg ComposableArrows.mk₁ hf))

end InfinityCat

end
