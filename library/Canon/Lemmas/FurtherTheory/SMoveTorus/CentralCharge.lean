/-
The anomaly of a modular functor with modular data.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.BraidAction
import Canon.Lemmas.FurtherTheory.SMoveTorus.BraidGauss
import Canon.Lemmas.FurtherTheory.SMoveTorus.SeamAction
import Canon.Lemmas.FurtherTheory.SMoveTorus.SquareRoot

/-!
# The central charge

Let a modular functor have modular data with the number `r`.  On the torus with the unit on its hole
the twist about the seam multiplies the vector of a class by the twist of the class, so the braid
relation of the two twists gives the anomaly: it is `r / p₋`, with `p₋` the Gauss sum of the inverse
twists.

* `FurtherTheory.SMoveTorus.map_seamTwistMorphism_torusVec`: the twist about the seam.
* `FurtherTheory.SMoveTorus.anomaly_mul_gaussSum_of_hasModularData`: the anomaly.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat
open BordismB BordismB.ParametrizedSurface
open Manifold.FlatTorus (windingClassOne_ne_zero)

noncomputable section

namespace FurtherTheory.SMoveTorus

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : IsRibbon θ}
  {hC : IsSemisimple C ∧ Finite (SimpleClass C)} {τ : ExtendedModularFunctor C θ hθ hC} {r : ℂ}

/-- **The twist about the seam** multiplies the vector of a class by the twist of the class. -/
theorem map_seamTwistMorphism_torusVec (τ : ExtendedModularFunctor C θ hθ hC) (i : SimpleClass C) :
    τ.map seamTwistMorphism (fun _ => 𝟙_ C) (torusVec τ i) =
      twistScalar ℂ θ i.out • torusVec τ i := by
  refine (τ.glueIso gluing _).injective (DFinsupp.ext fun j => ?_)
  have h := glueIso_map_seamTwist τ threeHoledStandard gluing isTwistAlong_seam seamTwistMorphism
    ⟨isDiscHomeo_seamTwist, rfl⟩ rfl (fun _ => 𝟙_ C) rfl (torusVec τ i) j
  rw [map_eqToHom_self] at h
  refine h.trans ?_
  rw [map_smul, DirectSum.smul_apply]
  obtain rfl | hj := eq_or_ne i j
  · rfl
  · rw [glueIso_torusVec_of_ne _ hj, smul_zero, smul_zero]

/-- **The anomaly** times the Gauss sum of the inverse twists is the number `r`. -/
theorem anomaly_mul_gaussSum_of_hasModularData [Fintype (SimpleClass C)] (H : τ.HasModularData r)
    (G : Gluing pluggedPair (.inl ()) (.inr ()) closedTorus)
    (hG : G.toFun = TorusPlug.plug _ (windingClassOne_ne_zero ℝ)) :
    (τ.anomaly : ℂ) * gaussSum ℂ θ (-1) = r :=
  mul_gaussSum_eq hθ
    (Fintype.linearIndependent_iff.2 fun _ h i => congrFun (eq_zero_of_sum_torusVec τ h) i)
    H.ne_zero (A := (τ.map seamTwistMorphism fun _ => 𝟙_ C).toLinearMap)
    (B := (τ.map longitudeTwistMorphism fun _ => 𝟙_ C).toLinearMap)
    (f := (τ.map sMorphism fun _ => 𝟙_ C).toLinearMap) (map_sMorphism_torusVec H)
    (map_seamTwistMorphism_torusVec τ) (τ.map seamTwistMorphism fun _ => 𝟙_ C).injective
    (map_seam_longitude_seam τ) (anomaly_smul_map_longitude_seam_longitude τ G hG)

end FurtherTheory.SMoveTorus

end
