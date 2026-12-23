import Canon.HigherCat.PointedMorita
import Canon.Lemmas.InfinityCat.LiftedTargets
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# Edges to pointed objects

A pointed object of a symmetric monoidal infinity-category is the target of an edge from the empty
tensor product.  So it is the target of an edge over each edge through which all edges from an empty
tensor product to its underlying object pass.

## Main results

* `InfinityCat.IsPointedObjects.exists_edge_to`
* `InfinityCat.IsPointedObjects.exists_lift_to`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {V V' : SSet.{u}} {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}} {U : V' ⟶ V}

/-- A pointed object is the target of an edge from an empty tensor product. -/
theorem IsPointedObjects.exists_edge_to (h : IsPointedObjects q q' U) {o : V' _⦋0⦌}
    (ho : q'.app _ o = NFin.pt 1) :
    ∃ k : V' _⦋1⦌, q'.app _ (V'.δ 1 k) = NFin.pt 0 ∧ V'.δ 0 k = o := by
  obtain ⟨hq', -, -, -, e, x, he, -, hx, hi⟩ := h
  have : InnerFibration (show V' ⟶ nerve FinPtd.{u} from q') := hq'.isCoCartesianFibration.1
  have : Quasicategory V' := quasicategory_of_innerFibration (show V' ⟶ nerve FinPtd.{u} from q')
  obtain ⟨f⟩ := hi.nonempty_edge ⟨o, (vertex_mem_fibre_iff _ _ _).2 ho⟩
  obtain ⟨k, -⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (Edge.mk' e).toTruncated ≫
      Truncated.HomotopyCategory.homMk ((f.map (underlying q').ι).ofEq hx.symm rfl).toTruncated)
  refine ⟨k.edge, ?_, k.tgt_eq⟩
  rw [k.src_eq, δ_naturality_apply, he, (NFin.fold 0).src_eq]

/-- Let `o` be a pointed object such that every edge from an empty tensor product to the underlying
object passes through an edge with the property `P`.  Then `o` is the target of an edge over one
with this property. -/
theorem IsPointedObjects.exists_lift_to (h : IsPointedObjects q q' U) {o : V' _⦋0⦌}
    (ho : q'.app _ o = NFin.pt 1) {P : V _⦋1⦌ → Prop}
    (H : ∀ k : V _⦋1⦌, q.app _ (V.δ 1 k) = NFin.pt 0 → V.δ 0 k = U.app _ o →
      ∃ τ : V _⦋2⦌, V.δ 1 τ = k ∧ P (V.δ 0 τ)) :
    ∃ e : V' _⦋1⦌, P (U.app _ e) ∧ V'.δ 0 e = o := by
  obtain ⟨k, hk, rfl⟩ := h.exists_edge_to ho
  obtain ⟨τ, hτ, hP⟩ := H (U.app _ k) (by
    rw [← δ_naturality_apply]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h.2.1.1 _) _).trans hk)
    (δ_naturality_apply U 0 k).symm
  obtain ⟨e, he, he'⟩ := h.2.2.1.exists_lift_of_comp hτ.symm
  exact ⟨e, he ▸ hP, he'⟩

end InfinityCat
