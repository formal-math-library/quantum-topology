/-
Reversing the label on the bridge of a dumbbell.
-/
import Canon.Lemmas.CombinatorialMap.DumbbellPlaquette
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.BareCurves
import Canon.Lemmas.FurtherNotions.BoundaryStrings.EdgeFlips

/-!
# Reversing the label on a bridge

In the theories of the group of order two a configuration on the dumbbell, two loops joined by a
bridge, is admissible at either vertex when the bridge is empty. So the operator that reverses the
label of the bridge violates both vertices.

## Main definitions

* `FurtherNotions.BoundaryStrings.bridgeFlip`: the operator.

## Main results

* `FurtherNotions.BoundaryStrings.vertexProj_bridgeFlip`: it violates the vertex terms.
* `FurtherNotions.BoundaryStrings.single_mem_groundSpace`: the configurations with an empty bridge.
-/

open CombinatorialMapB Dumbbell LatticeConjectures SignModel

namespace FurtherNotions.BoundaryStrings

variable (w : Bool)

/-- The product of the labels at a vertex of the dumbbell is the label of the bridge. -/
theorem prod_vert_dumbbell (l : Fin 3 → ℤˣ) (v : Fin 2) :
    ∏ d with dumbbell.vert d = v, l (dumbbell.edge d) = l 1 := by
  decide +kernel +revert

/-- The operator that reverses the label of the bridge. -/
noncomputable def bridgeFlip :
    EuclideanSpace ℂ ((x : Fin 3 ⊕ Fin 2) → (signTheory w).SiteBasis dumbbell x) →L[ℂ]
      EuclideanSpace ℂ ((x : Fin 3 ⊕ Fin 2) → (signTheory w).SiteBasis dumbbell x) :=
  edgeFlip w (Function.update 1 1 (-1))

/-- **Reversing the label of the bridge violates both vertices**: their terms get the value `0`. -/
theorem vertexProj_bridgeFlip (v : Fin 2)
    {Ω : EuclideanSpace ℂ ((x : Fin 3 ⊕ Fin 2) → (signTheory w).SiteBasis dumbbell x)}
    (hΩ : (signTheory w).vertexProj dumbbell dumbbellBranching v Ω = Ω) :
    (signTheory w).vertexProj dumbbell dumbbellBranching v (bridgeFlip w Ω) = 0 := by
  refine (vertexProj_edgeFlip w _ bareDumbbell.trivalent _ hΩ).trans (if_neg ?_)
  rw [prod_vert_dumbbell, Function.update_self]
  decide

/-- So they are violated. -/
theorem vertexProj_bridgeFlip_ne (v : Fin 2)
    {Ω : EuclideanSpace ℂ ((x : Fin 3 ⊕ Fin 2) → (signTheory w).SiteBasis dumbbell x)}
    (hΩ : (signTheory w).vertexProj dumbbell dumbbellBranching v Ω = Ω) (h0 : Ω ≠ 0) :
    (signTheory w).vertexProj dumbbell dumbbellBranching v (bridgeFlip w Ω) ≠ bridgeFlip w Ω := by
  rw [vertexProj_bridgeFlip w v hΩ]
  exact fun h => h0 ((edgeFlip_eq_zero_iff w _).1 h.symm)

/-- It takes the configuration with an empty bridge to the one with a full bridge. -/
theorem bridgeFlip_single_apply (ε : ℤˣ) :
    bridgeFlip w (EuclideanSpace.single (signConfig w ![ε, 1, 1]) 1) (signConfig w ![ε, -1, 1]) =
      1 := by
  rw [bridgeFlip, edgeFlip_apply_signConfig, PiLp.single_apply, if_pos]
  exact congrArg (signConfig w) ((by decide : ∀ ε : ℤˣ,
    Function.update (1 : Fin 3 → ℤˣ) 1 (-1) * ![ε, -1, 1] = ![ε, 1, 1]) ε)

/-- Without plaquettes every configuration with an empty bridge is a ground state. -/
theorem single_mem_groundSpace {l : Fin 3 → ℤˣ} (hl : l 1 = 1) :
    EuclideanSpace.single (signConfig w l) 1 ∈
      bareDumbbell.groundSpace (signTheory w) (signBraiding w) dumbbellBranching := by
  simp only [PlaquetteCurves.groundSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  refine ⟨fun v => (vertexProj_eq_self_iff w bareDumbbell.trivalent _ v).2 fun l' hl' => ?_,
    fun p => p.elim⟩
  obtain rfl : l' = l := (signConfigEquiv w).injective (by_contra fun h =>
    hl' ((PiLp.single_apply ..).trans (if_neg h)))
  rw [prod_vert_dumbbell, hl]

end FurtherNotions.BoundaryStrings
