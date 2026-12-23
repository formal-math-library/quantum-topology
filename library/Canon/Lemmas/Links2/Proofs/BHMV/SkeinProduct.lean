/-
The product of the state space of a standard handlebody.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.StackingProduct
import Canon.Lemmas.Links2.Proofs.BHMV.PlanarRegion
import Canon.Lemmas.Links2.Proofs.Skein.StackingProduct

/-!
# The product of the state space of a standard handlebody

The open standard handlebody of genus `g` is a disc with `g` holes times an interval, so the state
space of its boundary is a quotient of the skein algebra of the disc with holes. The product
`Canon.BHMVPlanar.stateMul` of the state space comes from the official product
`Skein.SkeinAlgebra.mul` of that skein algebra.

## Main definitions and results

* `Published2.Links.BHMV.skeinState`: the vector of an official skein of the disc with holes.
* `Published2.Links.BHMV.skeinState_mk`: for a framed link it is the official vector of its image in
  the handlebody.
* `Published2.Links.BHMV.stateMul_skeinState`: the products agree.
-/

open Canon Canon.BHMVPlanar
open Canon.Skein.Torus (planeManifoldOrientation)
open Skein.OtherBridge
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.BHMV

variable (g : ℕ) (R : Type*) [CommRing R] (A : Rˣ)

/-- The orientation of the disc with `g` holes that it has from the plane. -/
abbrev regionOrientation : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (planarRegion g) :=
  Manifold.Orientation.ofOther (planeManifoldOrientation.restrict (planarRegion g))

/-- The vector of the state space that a skein of the thickened disc with `g` holes gives. -/
def skeinState : Skein.KauffmanBracketSkeinAlgebra (regionOrientation g) R A →ₗ[R]
    bhmvStateSpace R A [g] :=
  regionState g R A ∘ₗ (SkeinAlgebra.kauffmanBracketEquiv _ (by simp) R A).symm.toLinearMap

/-- Every vector of the state space comes from a skein of the thickened disc with holes. -/
theorem skeinState_surjective : Function.Surjective (skeinState g R A) :=
  (regionState_surjective g R A).comp
    (SkeinAlgebra.kauffmanBracketEquiv _ (by simp) R A).symm.surjective

variable {g}

/-- The vector of a framed link `U` of the thickened disc with holes is the official vector of its
image in the standard handlebody in space, the line of heights being squeezed into the unit
interval. -/
theorem skeinState_mk {U : Skein.FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (planarRegion g × ℝ)}
    {W : Skein.FramedLink (𝓡 3) (Export.standardHandlebodies [g])}
    (hW : Subtype.val '' (W : Set (Export.standardHandlebodies [g])) =
      (fun p => !₂[p.1.1.1, p.1.1.2, Real.sigmoid p.2]) '' (U : Set (planarRegion g × ℝ))) :
    stateSpaceEquiv [g] R A (skeinState g R A (Skein.KauffmanBracketSkeinAlgebra.mk _ R A U)) =
      Export.StandardStateSpace.ofLink R A W := by
  have hd : ∀ p : planarRegion g × ℝ, Function.Injective
      (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) toThickening p) :=
    fun _ => Skein.injective_mfderiv_of_leftInverse
      (contMDiff_toThickening.mdifferentiableAt (by simp))
      (contMDiff_fromThickening.mdifferentiableAt (by simp)) fromThickening_toThickening
  let V := FramedLinks.pushforward U toThickening (.of_forall contMDiff_toThickening)
    (Function.LeftInverse.injective fromThickening_toThickening).injOn (fun p _ => hd p)
    fun _ _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨K, hK⟩ := FramedLink.exists_thickened V
  have hU := (hK.map contMDiff_fromThickening fromThickening_injective
    injective_mfderiv_fromThickening fun _ _ => BoundarylessManifold.isInteriorPoint).linkClass_eq
  have hUV : FramedLinks.pushforward V fromThickening (.of_forall contMDiff_fromThickening)
      fromThickening_injective.injOn (fun p _ => injective_mfderiv_fromThickening p)
      (fun _ _ => BoundarylessManifold.isInteriorPoint) = U := by
    refine SetLike.coe_injective ((Set.image_image _ _ _).trans ?_)
    simp only [fromThickening_toThickening, Set.image_id']
  rw [hUV] at hU
  have he := SkeinAlgebra.kauffmanBracketEquiv_mk
    (planeManifoldOrientation.restrict (planarRegion g)) (by simp) R A
    (fun _ _ => BoundarylessManifold.isInteriorPoint) hU
  rw [← he, skeinState, LinearMap.comp_apply]
  refine Eq.trans ?_ (stateSpaceEquiv_regionVector R A hK (hW.trans ?_))
  · exact congrArg (fun x => stateSpaceEquiv [g] R A (regionState g R A x))
      (AlgEquiv.symm_apply_apply _ _)
  · exact (Set.image_image
      (fun p : planarRegion g × openUnitInterval => !₂[p.1.1.1, p.1.1.2, p.2.1]) toThickening
      (U : Set (planarRegion g × ℝ))).symm

/-- **The products agree**: the product of the vectors of two official skeins is the vector of their
official product. -/
theorem stateMul_skeinState (x y : Skein.KauffmanBracketSkeinAlgebra (regionOrientation g) R A) :
    stateMul g R A (skeinState g R A x) (skeinState g R A y) =
      skeinState g R A (Skein.SkeinAlgebra.mul (regionOrientation g) R A x y) := by
  refine (stateMul_regionState g R A _ _).trans (congrArg (regionState g R A) ?_)
  exact (map_mul (SkeinAlgebra.kauffmanBracketEquiv _ (by simp) R A).symm x y).symm

end Published2.Links.BHMV

end
