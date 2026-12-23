import Canon.InfinityCat.UnitVertex
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Symmetric monoidal infinity-categories have unit vertices

The fibre over the set without other points is equivalent to the empty product, so it has a
vertex, and a coCartesian edge out of it over the map to the set with one point ends at a unit
vertex.
-/

universe u

open CategoryTheory SSet Simplicial Limits

namespace InfinityCat

/-- A symmetric monoidal infinity-category has a unit vertex in its underlying
infinity-category (Lurie, *Higher algebra*, 2.1.3). -/
theorem IsSymmetricMonoidal.exists_isUnitVertex {C : SSet.{u}} {p : C ⟶ NFin.{u}}
    (hp : IsSymmetricMonoidal p) :
    ∃ O : (underlying p : SSet.{u}) _⦋0⦌, IsUnitVertex p O.1 := by
  obtain ⟨F, -, -, -, G, -, -⟩ := hp.segal 0
  let v : (fibre p (NFin.pt.{u} 0) : SSet.{u}) _⦋0⦌ :=
    SSet.yonedaEquiv ((Pi.lift fun i : Fin 0 => i.elim0 : (Δ[0] : SSet.{u}) ⟶ _) ≫ G)
  have hv : p.app _ v.1 = NFin.pt.{u} 0 := (vertex_mem_fibre_iff _ _ _).1 v.2
  obtain ⟨e, -, he, hco⟩ := hp.isCoCartesianFibration.2 v.1 (NFin.fold.{u} 0).edge
    ((NFin.fold.{u} 0).src_eq.trans hv.symm)
  refine ⟨⟨C.δ 0 e, (vertex_mem_fibre_iff _ _ _).2 ?_⟩, e, he, hco, rfl⟩
  exact (NatTrans.naturality_apply p (SimplexCategory.δ 0).op e).trans
    ((congrArg (NFin.{u}.δ 0) he).trans (NFin.fold.{u} 0).tgt_eq)

end InfinityCat
