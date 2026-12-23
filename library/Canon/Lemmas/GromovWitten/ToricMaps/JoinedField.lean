/-
The torus acts on the domain of a fixed map to a toric threefold.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.TorusField
import Canon.Lemmas.GromovWitten.ToricMaps.JoinedMap
import Canon.Lemmas.GromovWitten.ToricMaps.NormalClass
import Canon.Lemmas.GromovWitten.ToricSpace.TorusField

/-!
# The torus on the domain of a map along a graph

The torus of a toric threefold lifts to the domain of the map that a graph determines: it turns the
spheres of the edges with the weights `speed`.  Isomorphisms of the domains respect the maps.

## Main results

* `GromovWitten.ToricTriangulation.MapGraph.toMap_domain`: isomorphisms respect the maps.
* `GromovWitten.ToricTriangulation.MapGraph.isTorusField_toMap`: the torus lifts to the domain.
-/

open StableMappingClass.Moduli

namespace GromovWitten.ToricTriangulation.MapGraph

open CurveGraph (JoinedCurve)

variable {X : ToricTriangulation} {V E : Type} [DecidableEq V] {n : ℕ} {L : X.MapGraph V E n}
  {A A' : JoinedCurve L.toCurveGraph}

/-- Isomorphisms of joined curves respect the maps. -/
theorem toMap_domain (I : A.Iso A') (y : A.domain.carrier) :
    L.toMap A' (I.domain.toEquiv y) = L.toMap A y := by
  obtain ⟨⟨v, x⟩ | ⟨k, z⟩, rfl⟩ := A.isJoined.bijective.2 y
  · exact (congrArg _ (I.domain_curve v v.2 x)).trans
      ((toMap_curve A' v.2 _).trans (toMap_curve A v.2 x).symm)
  · exact (congrArg _ (I.domain_cover k z)).trans
      ((toMap_cover A' k z).trans (toMap_cover A k z).symm)

variable (A)

/-- **The torus lifts to the domain**: the field that turns the spheres of the edges lifts the field
of the torus on the threefold. -/
theorem isTorusField_toMap [Finite E] (hL : L.IsConnected) (u : Fin 3 → ℂ) :
    IsTorusField A.domain.node (L.toMap A) u (A.torusField (L.speed u)) := by
  refine .of_isRotation (A.isRotation hL _) (fun y hy => .inl ?_) (L.mdifferentiable_toMap A)
    (e := L.side) (d := L.degree) (toMap_cover A)
    (fun k => mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (L.degree_pos k).ne')) fun y hy => ?_
  · rwa [NodalCurve.mem_branchSet_iff_exists_pair, ← FixedMaps.mem_branches_iff]
  · obtain ⟨⟨v, x⟩ | ⟨k, z⟩, rfl⟩ := A.isJoined.bijective.2 y
    · exact ⟨_, (toMap_curve A v.2 x).symm⟩
    · exact (hy k ⟨z, rfl⟩).elim

end GromovWitten.ToricTriangulation.MapGraph
