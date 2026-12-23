import Canon.Lemmas.CWComplex.CircleReal
import Canon.Manifold.Period

/-!
# Classes of circle-valued maps: naturality and the circle itself

The class in `H¹ = Hom(H₁, ℤ)` of a map to the unit circle is natural in the space, and that of
the identity of the circle is an isomorphism.

## Main results

* `FurtherProofs.DInvariant.AlgebraicTopology.IsWindingHom.comp_continuousMap`: naturality.
-/

open CategoryTheory UnitAddCircle

open scoped Real

noncomputable section

namespace FurtherProofs.DInvariant.AlgebraicTopology

open _root_.AlgebraicTopology

/-- The class of a circle-valued function is natural: for a continuous map `f : Y → X` the class
of `F ∘ f` is the class of `F` composed with the map that `f` induces on first homology. -/
theorem IsWindingHom.comp_continuousMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {F : X → ℂ}
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) →+ ℤ}
    (h : IsWindingHom F α) (f : C(Y, X)) :
    IsWindingHom (fun y => F (f y))
      (α.comp (HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom.toAddMonoidHom) := by
  refine ⟨h.1.comp f.continuous, fun y => h.2.1 (f y), fun σ θ hσ hθ => ?_⟩
  have hc := isCycle_ofSimplex_one ℤ σ hσ.symm
  show ((α ((HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom
    (cycleClass ℤ (singularChainComplexB ℤ Y) 1
      (singularChainComplexB.ofSimplex ℤ 1 σ))) : ℤ) : ℝ) = _
  rw [homologyMap_cycleClass ℤ _ 1 _ hc, singularChainComplexB.map_ofSimplex]
  exact h.2.2 (f.comp σ) θ (congrArg f hσ) hθ

end FurtherProofs.DInvariant.AlgebraicTopology
