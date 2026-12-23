import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.Modification
import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.Position

/-!
# Positions pass to base changes

The point of the Grassmannian under a point of the gerbe is natural, so a position passes to every
rational point under the point.

## Main results

* `LanglandsTheory.lift_nodes_of_eqToHom`: the nodes around all labels along an equality.
* `LanglandsTheory.hasPosition_of_hom`: the position passes to a rational target of a morphism.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsStatement.FactorisationOperation

namespace LanglandsTheory

/-- Along an equality of operations the nodes around all labels lift to the nodes with the same
inputs. -/
theorem lift_nodes_of_eqToHom {ρ ρ' : FactorisationOperation.{u + 1}} (e : ρ = ρ')
    {f : ρ ⟶ ρ'} (hf : f = eqToHom e) (h : (colour ρ).isHecke = true)
    (h' : (colour ρ').isHecke = true) :
    ((ChainPoint.startNode h').around Set.univ).lift f = (ChainPoint.startNode h).around Set.univ ∧
      ((ChainPoint.endNode h').around Set.univ).lift f = (ChainPoint.endNode h).around Set.univ ∧
      ((ChainPoint.endNode h').offPoints Set.univ).lift f =
        (ChainPoint.endNode h).offPoints Set.univ := by
  subst e hf
  rw [eqToHom_refl, ChainNode.lift_id, ChainNode.lift_id, ChainNode.lift_id]
  exact ⟨rfl, rfl, rfl⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- **The position passes to base changes with rational algebra.** -/
theorem hasPosition_of_hom (P : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ)
    {A B : RootedGrassmannianPoint k H X 0} (f : A ⟶ B)
    (hB : Nonempty (B.point.chain.algebra ≅ CommAlgCat.of k k)) (hA : A.HasPosition P l) :
    B.HasPosition P l := by
  obtain ⟨e, he⟩ := hA
  obtain ⟨e'⟩ := hB
  have h : f.hom.chain.map ≫ e'.hom = e.hom := by
    rw [← Iso.inv_comp_eq_id]
    exact CommAlgCat.hom_ext (Subsingleton.elim _ _)
  refine ⟨e', ?_⟩
  have hm : B.toGrassmannianPoint =
      GrassmannianPoint.map f.hom.chain.map A.toGrassmannianPoint :=
    RootedGrassmannianPoint.toGrassmannianPoint_eq_map f
  rwa [hm, GrassmannianPoint.map_map, h]

end LanglandsTheory

end
