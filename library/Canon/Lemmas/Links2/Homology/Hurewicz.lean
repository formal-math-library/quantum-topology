/-
First properties of the Hurewicz map.
-/
import Canon.Published2.Homology.Hurewicz

/-!
# The Hurewicz map in degree one: lemmas

## Main results

* `Published2.Homology.hurewiczMap_fromPath`: the Hurewicz map on the class of a loop.
* `Published2.Homology.toAdd_hurewiczMap`: the Hurewicz map in terms of the additive map
  `Hurewicz.loopClass`, for which the library proves the Hurewicz theorem.
-/

universe u

open AlgebraicTopology

namespace Published2.Homology

variable {X : Type u} [TopologicalSpace X]

/-- The Hurewicz map sends the class of a loop `γ` to the homology class of the singular
1-simplex `γ`. -/
theorem hurewiczMap_fromPath {x : X} (γ : Path x x) :
    hurewiczMap x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (cycleClass ℤ (singularChainComplexB ℤ X) 1
        (singularChainComplexB.ofSimplex ℤ 1
          (γ.toContinuousMap.comp (stdSimplexHomeomorphUnitInterval : C(_, _))))) :=
  rfl

/-- The Hurewicz map is the additive map `Hurewicz.loopClass`. -/
theorem toAdd_hurewiczMap (x : X) (p : FundamentalGroup X x) :
    (hurewiczMap x p).toAdd =
      Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv x
        (Additive.ofMul p) := by
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  exact cycleClass_ofSimplex_loop γ

end Published2.Homology
