import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.LinearRep
import Canon.Lemmas.Links.Proofs.Hyperbolic.LorentzForm
import Canon.Published.Hyperbolic.LorentzRepresentation

/-!
# The hyperboloid and the Lorentz transformations of the isometries

The upper half-space model of hyperbolic space of dimension `n + 1` is mapped to the upper sheet of
a hyperboloid, and every isometry of the upper half-space becomes the restriction of a linear map.
The hyperboloid lies in `ℝⁿ⁺²` for `Published.Hyperbolic.hyperboloidPoint` and
`Published.Hyperbolic.lorentzRep`, and in the space of the pairs of a number and a vector of `ℝⁿ⁺¹`
for `Hyperbolic.HalfSpaceModel.hyperboloid` and `Hyperbolic.HalfSpaceModel.linearRep`. A pair is
the same as the list of its `n + 2` coordinates. With this identification the two maps to the
hyperboloid are equal, and so are the two linear maps of every isometry.

## Main results

* `Published.Links.LorentzRepresentation.coordEquiv_hyperboloid`: the maps to the hyperboloid agree.
* `Published.Links.LorentzRepresentation.coordEquiv_linearRep`: the linear maps of an isometry
  agree.
-/

open Hyperbolic.HalfSpaceModel Matrix Published.Hyperbolic
open EuclideanSpace (basisFun)
open Published.Links.LorentzForm (coordEquiv)

namespace Published.Links.LorentzRepresentation

variable {n : ℕ}

/-- **The maps to the hyperboloid agree**: the coordinates of the pair
`Hyperbolic.HalfSpaceModel.hyperboloid x` are the point `Published.Hyperbolic.hyperboloidPoint x` of
`ℝⁿ⁺²`, for every point `x` of the upper half-space. -/
theorem coordEquiv_hyperboloid (x : Hyperbolic.HalfSpaceModel n) :
    coordEquiv (basisFun _ ℝ) (hyperboloid x) = hyperboloidPoint x :=
  funext <| Fin.cases (time_coord x) fun _ => rfl

/-- **The linear maps of an isometry agree**: in coordinates, the linear map
`Hyperbolic.HalfSpaceModel.linearRep g` of an isometry `g` of the upper half-space is the
multiplication by the matrix `Published.Hyperbolic.lorentzRep n g`. -/
theorem coordEquiv_linearRep (g : Hyperbolic.HalfSpaceModel n ≃ᵢ Hyperbolic.HalfSpaceModel n)
    (v : ℝ × EuclideanSpace ℝ (Fin (n + 1))) :
    coordEquiv (basisFun _ ℝ) (linearRep g v) =
      ((lorentzRep n g).1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) *ᵥ
        coordEquiv (basisFun _ ℝ) v := by
  have hg (x) : lorentzPerm (lorentzRep n g) x = g x := DFunLike.congr_fun
    ((MulEquiv.ofBijective (lorentzHom n) (bijective_lorentzHom n)).apply_symm_apply g) x
  have h : (coordEquiv (basisFun _ ℝ)).toLinearMap ∘ₗ (linearRep g).toLinearMap =
      (lorentzRep n g).1.1.mulVecLin ∘ₗ (coordEquiv (basisFun _ ℝ)).toLinearMap := by
    refine LinearMap.ext_on_range span_range_hyperboloid fun x => ?_
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe,
      mulVecLin_apply, linearRep_hyperboloid, coordEquiv_hyperboloid, ← hg,
      hyperboloidPoint_lorentzPerm]
  exact LinearMap.congr_fun h v

end Published.Links.LorentzRepresentation
