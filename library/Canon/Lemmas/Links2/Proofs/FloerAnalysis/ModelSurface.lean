import Canon.Lemmas.FloerAnalysis.Stab.Model

/-!
# The surface of a stabilised Heegaard diagram

The proof that Heegaard Floer homology does not change under stabilisation works on a surface `X`
sewn to a torus.  This is the official conformal sewing of the two Riemann surfaces.
-/

open BoundaryCoordinates FloerAnalysis.Stab

namespace Published2.Links.ModelSurface

/-- The surface of the stabilised diagram, with its complex structure, is the official conformal
sewing of the Riemann surface `X` with the torus, for every coordinate `c` at a point of `X`. -/
theorem modelSurface_eq_sewnSurface {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] (c : BoundaryCoordinates X 1) :
    (⟨inferInstance, inferInstance⟩ :
        {C : ChartedSpace ℂ (FloerAnalysis.Stab.ModelSurface c) // @RiemannSurface _ _ C}) =
      ConformalSewing.sewnSurface c 0 torusCoordinates 0 :=
  rfl

end Published2.Links.ModelSurface
