import Canon.HigherCat.SegalSpace
import Canon.Lemmas.HigherCat.DiscreteMapSpace

/-!
# Identity arrows of a simplicial space are invertible

In every simplicial space `X` the doubly degenerate triangle on a point `x` of `X_0` is a
composition witness whose three edges are the identity arrow of `x`, the degenerate point of
`X_1` on `x`. So the identity arrows are invertible, and the degeneracy map `X_0 ⟶ X_1` takes
its values in the space of invertible arrows. No Segal condition and no Kan condition is needed.

## Main results

* `HigherCat.isInvertible_σ_zero`: identity arrows are invertible.
* `HigherCat.range_σ_zero_le_invSpace`: the degeneracy map lands in the space of invertible
  arrows.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable (X : SimplicialObject SSet.{u})

/-- In every simplicial space the identity arrows, the degenerate points of level `1`, are
invertible: the doubly degenerate triangle on a point `x` is a composition witness whose three
edges are the identity arrow of `x`. -/
theorem isInvertible_σ_zero (x : (X _⦋0⦌) _⦋0⦌) :
    IsInvertible X ((X.σ 0).app (op ⦋0⦌) x) := by
  have hv : ∀ j : Fin 2, (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌)
      ((X.σ 0).app (op ⦋0⦌) x) = x := by
    intro j
    have e : SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ :=
      Subsingleton.elim _ _
    simp [SimplicialObject.σ, ← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp, e]
  have hst : edgeSource X ((X.σ 0).app (op ⦋0⦌) x) = edgeTarget X ((X.σ 0).app (op ⦋0⦌) x) :=
    (hv 0).trans (hv 1).symm
  -- the degenerate arrow, regarded as an arrow from its target to its source
  have w : (SSet.const ((X.σ 0).app (op ⦋0⦌) x) : Δ[0] ⟶ X _⦋1⦌) ≫
        lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      𝟙 Δ[0] ≫ lift (SSet.const (edgeTarget X ((X.σ 0).app (op ⦋0⦌) x)))
        (SSet.const (edgeSource X ((X.σ 0).app (op ⦋0⦌) x))) := by
    rw [mapSpace.ofEdge_comm, ← hst]
  have h := δ_app_map_const_two_zero X x
  have hi : ∀ j : Fin 2, (X.δ 1).app (op ⦋0⦌)
      ((X.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) x) =
      (X.σ 0).app (op ⦋0⦌) ((X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌)
        ((X.σ 0).app (op ⦋0⦌) x)) :=
    fun j => (h 1).trans (congrArg (fun p => (X.σ 0).app (op ⦋0⦌) p) (hv j).symm)
  exact ⟨⟨SSet.π₀.mk (SSet.yonedaEquiv (hoPullback.lift w)),
      SSet.yonedaEquiv (hoPullback.lift (const_comp_lift_vertices_eq X _ (h 2) (h 0)
        (mapSpace.ofEdge_comm X _) w)),
      congrArg SSet.π₀.mk (hoPullback.map_app_yonedaEquiv_lift_const _ _ _ _ _ (h 2)
        (mapSpace.ofEdge_comm X _)),
      congrArg SSet.π₀.mk (hoPullback.map_app_yonedaEquiv_lift_const _ _ _ _ _ (h 0) w),
      congrArg SSet.π₀.mk (hoPullback.map_app_yonedaEquiv_lift_const _ _ _ _ _ (hi 0)
        (mapSpace.idPoint_comm X _))⟩,
    ⟨SSet.π₀.mk (SSet.yonedaEquiv (hoPullback.lift w)),
      SSet.yonedaEquiv (hoPullback.lift (const_comp_lift_vertices_eq X _ (h 2) (h 0) w
        (mapSpace.ofEdge_comm X _))),
      congrArg SSet.π₀.mk (hoPullback.map_app_yonedaEquiv_lift_const _ _ _ _ _ (h 2) w),
      congrArg SSet.π₀.mk (hoPullback.map_app_yonedaEquiv_lift_const _ _ _ _ _ (h 0)
        (mapSpace.ofEdge_comm X _)),
      congrArg SSet.π₀.mk (hoPullback.map_app_yonedaEquiv_lift_const _ _ _ _ _ (hi 1)
        (mapSpace.idPoint_comm X _))⟩⟩

/-- In every simplicial space the degeneracy map `X_0 ⟶ X_1` takes its values in the space of
invertible arrows. -/
theorem range_σ_zero_le_invSpace : SSet.Subcomplex.range (X.σ 0) ≤ invSpace X := by
  rintro n _ ⟨t, rfl⟩ i
  have h := NatTrans.naturality_apply (X.σ 0) (SimplexCategory.const ⦋0⦌ n.unop i).op t
  rw [← h]
  exact isInvertible_σ_zero X _

end HigherCat
