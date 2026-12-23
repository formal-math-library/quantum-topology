import Canon.InfinityCat.ConeLeg
import Canon.Lemmas.InfinityCat.CatLimits.ConeSpaceCylinder

/-!
# The legs of a cone as values of its cylinder

The leg at a vertex `k` of a cone `c` is the value of the cylinder of `c` at the edge of `k` times
`Δ[1]`.

## Main results

* `InfinityCat.coneLeg_edge`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Limits

namespace InfinityCat

variable {K X : SSet.{u}} {p : K ⟶ X}

/-- The leg of a cone at a vertex is the value of its cylinder at the degenerate edge of the vertex
and the edge of `Δ[1]`. -/
theorem coneLeg_edge (c : ConeOver p) (k : K _⦋0⦌) :
    (coneLeg c k).edge = (coneSpaceCylinder (yonedaEquiv.symm c)).app (op ⦋1⦌)
      (((Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0), K.σ 0 k),
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
  change ((ihom.ev (Δ[1] : SSet.{u})).app X).app (op ⦋1⦌) (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})),
      ((ihom Δ[1]).obj X).σ 0 (((ihom.ev K).app ((ihom Δ[1]).obj X)).app (op ⦋0⦌)
        (k, coneLegs c))) =
    ((ihom.ev (Δ[1] : SSet.{u})).app X).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
      ((ihom.ev K).app ((ihom Δ[1]).obj X)).app (op ⦋1⦌) (K.σ 0 k,
        (yonedaEquiv.symm c ≫ pullback.fst _ _).app (op ⦋1⦌)
          ((Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0))))
  rw [σ_naturality_apply]
  refine congrArg₂ (fun t z => ((ihom.ev (Δ[1] : SSet.{u})).app X).app (op ⦋1⦌) (t, z)) rfl ?_
  exact (σ_naturality_apply ((ihom.ev K).app ((ihom Δ[1]).obj X)) 0
    (k, coneLegs c)).symm.trans (by
      refine congrArg (fun z => ((ihom.ev K).app ((ihom Δ[1]).obj X)).app (op ⦋1⦌) (K.σ 0 k,
        ((ihom K).obj ((ihom Δ[1]).obj X)).σ 0 z)) ?_
      exact congrArg ((pullback.fst _ _ : coneSpace p ⟶ _).app (op ⦋0⦌))
        ((yonedaEquiv.apply_symm_apply c).symm.trans (congrArg ((yonedaEquiv.symm c).app (op ⦋0⦌))
          (stdSimplex.obj₀Equiv.injective (@Subsingleton.elim (Fin 1) _ _ _)))))
end InfinityCat
