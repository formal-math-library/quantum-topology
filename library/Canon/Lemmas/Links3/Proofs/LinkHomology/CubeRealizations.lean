import Canon.Lemmas.Links3.Proofs.LinkHomology.CubeFunctors
import Canon.Lemmas.Links3.Proofs.LinkHomology.CubeRefinements

/-!
# Realisations of spatial refinements on the cube

The realisation of a spatial refinement is a based space, a homotopy colimit over the enlarged cube,
with a number of formal desuspensions. The two realisations, of an official spatial refinement and
of the refinement of the span data that it gives, are based homeomorphic and have the same number of
desuspensions; and every refinement of span data arises from an official one.

## Main results

* `Published3.Links.CubeRealizations.exists_homeomorph_realization`: the two realisations.
* `Published3.Links.CubeRealizations.exists_refinement_homeomorph`: every refinement of span data
  has the realisation of an official one.
-/

open CategoryTheory Burnside
open Canon.LinkHomology (BurnsideCubeFunctor)
open Published3.Links.CubeFunctors Published3.Links.CubeRefinements

namespace Published3.Links.CubeRealizations

variable {n k : ℕ}

/-- **Realisations.** The realisation of an official spatial refinement of a functor on the cube and
that of its refinement of the span data are based homeomorphic and desuspended equally often. -/
theorem exists_homeomorph_realization
    {L : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{0}}
    (R : SpatialRefinement L k) :
    (∃ e : R.toCubeRefinement.realization.space ≃ₜ R.realization.space.right,
      e R.toCubeRefinement.realization.base = R.realization.space.pt) ∧
      R.realization.degree = -R.toCubeRefinement.realization.shift :=
  ⟨R.exists_homeomorph_toCubeRefinement, rfl⟩

/-- Every spatial refinement of span data has the realisation of an official spatial refinement of
the lax functor of the data, which gives the same boxes. -/
theorem exists_refinement_homeomorph (F : BurnsideCubeFunctor n)
    (r : Canon.LinkHomology.SpatialRefinement F k) :
    ∃ R : SpatialRefinement (laxOfCube F) k,
      R.toCubeRefinement = r.transport (toCubeFunctorIso F).symm ∧
      (∃ e : r.realization.space ≃ₜ R.realization.space.right,
        e r.realization.base = R.realization.space.pt) ∧
      R.realization.degree = -r.realization.shift := by
  obtain ⟨R, hR⟩ := exists_toCubeRefinement_eq (r.transport (toCubeFunctorIso F).symm)
  have h := r.exists_realization_homeomorph (toCubeFunctorIso F).symm
  rw [← hR] at h
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := R.exists_homeomorph_toCubeRefinement
  exact ⟨R, hR, ⟨e.trans e', (congrArg e' he).trans he'⟩, rfl⟩

end Published3.Links.CubeRealizations
