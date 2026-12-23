import Canon.Lemmas.FurtherTheory.HomotopyAlgebra.TwoPoints
import Canon.Lemmas.InfinityCat.Filtered.DiscreteColimit

/-!
# Points over a filtered colimit and its stages

If a left fibration takes a cocone on a filtered diagram to a colimit, a point over the apex comes
from a stage; for a discrete left fibration, points over one stage with one image over the apex have
one image over a later stage. This is the converse of
`SSet.Eventual.isWeakEquivalence_start_of_discrete`.

See more: Lurie, *Higher topos theory*, Proposition 5.3.3.3.

## Main results

* `FurtherNotions.DerivedAlgebras.exists_edge_of_eventuallyTrivial`
* `FurtherNotions.DerivedAlgebras.exists_edges_of_eventuallyTrivial`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet SSet.Eventual InfinityCat FurtherTheory.HomotopyAlgebra

noncomputable section

namespace FurtherNotions.DerivedAlgebras

variable {K Y S : SSet.{u}} {p : Y ⟶ S} {h : K ⊗ Δ[1] ⟶ S} {y : Y _⦋0⦌}

/-- A point over the apex comes from a stage when the paths to it are eventually trivial. -/
theorem exists_edge_of_eventuallyTrivial (ht : EventuallyTrivial (conePointsBase p h y) (𝟙 K))
    (k : K _⦋0⦌) :
    ∃ (k : K _⦋0⦌) (g : Y _⦋0⦌) (E : Edge g y), p.app _ E.edge = (homotopyEdge h k).edge := by
  have i : IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [boundary_zero]
    exact Subcomplex.isInitialBot
  obtain ⟨_, _, _, _, -, -, -, -, w, -, -⟩ := ht 0 k (i.to _) (const k) (i.hom_ext _ _)
    (Category.comp_id _)
  obtain ⟨E, hE⟩ := exists_edge_conePoints (w.app _ (stdSimplex.obj₀Equiv.symm 0))
  exact ⟨_, _, E, hE⟩

/-- Two points over a vertex with edges over its leg to one point have edges to one point at a later
stage, when the paths are eventually trivial. -/
theorem exists_edges_of_eventuallyTrivial (hd : IsDiscreteLeftFibration p)
    (ht : EventuallyTrivial (conePointsBase p h y) (𝟙 K)) {k : K _⦋0⦌} {g g' : Y _⦋0⦌}
    (E : Edge g y) (hE : p.app _ E.edge = (homotopyEdge h k).edge)
    (E' : Edge g' y) (hE' : p.app _ E'.edge = (homotopyEdge h k).edge) :
    ∃ (k' : K _⦋0⦌) (e : Edge k k') (c : Y _⦋0⦌) (a : Edge g c) (a' : Edge g' c),
      p.app _ a.edge = (ι₀ ≫ h).app _ e.edge ∧ p.app _ a'.edge = (ι₀ ≫ h).app _ e.edge := by
  obtain ⟨m, hm, rfl⟩ := exists_conePoints E hE
  obtain ⟨m', hm', rfl⟩ := exists_conePoints E' hE'
  obtain ⟨k', e, H, U, hH, hH₀, hU, hU₀, w, hw, hwb⟩ := ht 1 k (twoPoints m m') (const k)
    (boundary_one_hom_ext (Fin.forall_fin_two.2
      ⟨(congrArg _ (twoPoints_zero m m')).trans
          (hm.trans (InfinityCat.const_app_vertex k _).symm),
        (congrArg _ (twoPoints_one m m')).trans
          (hm'.trans (InfinityCat.const_app_vertex k _).symm)⟩))
    (Category.comp_id _)
  rw [Category.comp_id] at hH
  let s := conePointsStart p h y
  -- the edge between the ends is degenerate
  let ω : Y _⦋1⦌ := s.app _ (yonedaEquiv w)
  have hσ : ∀ {X : SSet.{u}} (x : X _⦋0⦌) (i : Fin 2),
      vertexOf (X.σ 0 x) i = x := fun {X} x i => by
    refine (Functor.map_comp_apply X _ _ x).symm.trans ((congrArg (fun φ => X.map φ x) ?_).trans
      (Functor.map_id_apply X _ x))
    exact Quiver.Hom.unop_inj (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
  have hpω : p.app _ ω = S.σ 0 ((ι₀ ≫ h).app _ k') := by
    change (s ≫ p).app _ _ = _
    rw [conePointsStart_comp]
    refine Eq.trans ?_ (σ_naturality_apply (ι₀ ≫ h) 0 k')
    refine congrArg ((ι₀ ≫ h).app _) ?_
    refine (SSet.yonedaEquiv_comp w (conePointsBase p h y)).symm.trans ?_
    rw [hwb, hH, Edge.ι₁_snd_toMap]
    exact InfinityCat.const_app_edge k' (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  have hω : ω = Y.σ 0 (vertexOf ω (0 : Fin 2)) := by
    refine hd.simplex_ext (n := ⦋1⦌) ?_ (hσ _ _).symm
    rw [σ_naturality_apply, ← vertexOf_app, hpω, hσ]
  have hends : vertexOf ω (1 : Fin 2) = vertexOf ω (0 : Fin 2) :=
    (congrArg (vertexOf · (1 : Fin 2)) hω).trans (hσ _ _)
  have key : ∀ i, s.app _ ((ι₁ ≫ U).app _ (endPoint i)) = vertexOf ω i := fun i => by
    rw [← hw]
    refine Eq.trans ?_ (vertexOf_app s (yonedaEquiv w) i).symm
    refine congrArg (s.app _)
      (Eq.trans ?_ (vertexOf_app w (yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) i).symm)
    exact congrArg (w.app _) (SSet.stdSimplex.ext _ _ fun _ => rfl)
  have hedge : ∀ i, p.app _ ((homotopyEdge U (endPoint i)).map s).edge =
      (ι₀ ≫ h).app _ e.edge := fun i => by
    change (s ≫ p).app _ _ = _
    rw [conePointsStart_comp]
    refine congrArg ((ι₀ ≫ h).app _) ?_
    change (U ≫ conePointsBase p h y).app _ _ = _
    rw [hU, hH]
    change e.toMap.app _ (yonedaEquiv (𝟙 Δ[1])) = _
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Edge.toMap, Equiv.apply_symm_apply]
  refine ⟨k', e, vertexOf ω 0, ((homotopyEdge U (endPoint 0)).map s).ofEq ?_ (key 0),
    ((homotopyEdge U (endPoint 1)).map s).ofEq ?_ ((key 1).trans hends), hedge 0, hedge 1⟩
  · rw [hU₀, twoPoints_zero]
  · rw [hU₀, twoPoints_one]

end FurtherNotions.DerivedAlgebras

end
