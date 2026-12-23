/-
The braid relation of the two twists of a torus in an extended modular functor.
-/
import Canon.Lemmas.FurtherTheory.ExtendedModularFunctor.Capping
import Canon.Lemmas.FurtherTheory.SMoveTorus.BraidWeight

/-!
# The braid relation in a modular functor

In the torus without a hole the twists satisfy `t_b t_a t_b = t_a t_b t_a`.  The first word has
integer `-1` and the second `0`, so without label on the hole an extended modular functor takes
them to operators which differ by the anomaly.

* `FurtherTheory.SMoveTorus.sameClass_braid`: the two words in the closed torus.
* `FurtherTheory.SMoveTorus.anomaly_smul_map_longitude_seam_longitude`: their operators.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat
open BordismB BordismB.ParametrizedSurface BordismPresentation.ModularFunctor Manifold.FlatTorus

noncomputable section

namespace FurtherTheory.SMoveTorus

/-- **In the torus without a hole** `t_b t_a t_b` is `t_a t_b t_a`. -/
theorem sameClass_braid :
    SameClass (longitudeTwist.trans (seamTwist.trans longitudeTwist)) sMap := by
  have h1 := sameClass_longitudeTwist.comp (sameClass_seamTwist.comp sameClass_longitudeTwist)
  have h2 := (sameClass_seamTwist.comp sameClass_longitudeTwist).comp sameClass_seamTwist
  simp only [← linearHomeo_mul] at h1 h2
  have e : ∀ {M N}, M = N →
      SameClass (longitudeTwist.trans (seamTwist.trans longitudeTwist)) (linearHomeo M) →
      SameClass sMap (linearHomeo N) →
      SameClass (longitudeTwist.trans (seamTwist.trans longitudeTwist)) sMap := by
    rintro M _ rfl h h'
    exact h.trans h'.symm
  exact e (by decide) h1 h2

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : IsRibbon θ}
  {hC : IsSemisimple C ∧ Finite (SimpleClass C)} (τ : ExtendedModularFunctor C θ hθ hC)

/-- The word `t_a t_b t_a` acts as the S-move. -/
theorem map_seam_longitude_seam (x : (τ.space oneHoled).obj fun _ => 𝟙_ C) :
    τ.map seamTwistMorphism (fun _ => 𝟙_ C) (τ.map longitudeTwistMorphism (fun _ => 𝟙_ C)
      (τ.map seamTwistMorphism (fun _ => 𝟙_ C) x)) = τ.map sMorphism (fun _ => 𝟙_ C) x := by
  rw [← comp_seam_longitude_seam]
  exact ((τ.map_comp seamTwistMorphism (longitudeTwistMorphism.comp seamTwistMorphism) (fun _ => 𝟙_ C) x).trans
    (congrArg _ (τ.map_comp longitudeTwistMorphism seamTwistMorphism (fun _ => 𝟙_ C) x))).symm

/-- **The word `t_b t_a t_b` acts as the S-move up to the anomaly**, without label on the hole. -/
theorem anomaly_smul_map_longitude_seam_longitude [IsFusion ℂ C]
    (G : Gluing pluggedPair (.inl ()) (.inr ()) closedTorus)
    (hG : G.toFun = TorusPlug.plug _ (windingClassOne_ne_zero ℝ))
    (x : (τ.space oneHoled).obj fun _ => 𝟙_ C) :
    (τ.anomaly : ℂ) • τ.map longitudeTwistMorphism (fun _ => 𝟙_ C) (τ.map seamTwistMorphism (fun _ => 𝟙_ C)
      (τ.map longitudeTwistMorphism (fun _ => 𝟙_ C) x)) = τ.map sMorphism (fun _ => 𝟙_ C) x := by
  let w := longitudeTwistMorphism.comp (seamTwistMorphism.comp longitudeTwistMorphism)
  have hr : w.IsRepresentedBy ((longitudeTwist.trans seamTwist).trans longitudeTwist) :=
    ParametrizedMorphism.comp_rep ⟨isDiscHomeo_longitudeTwist, rfl⟩
      (ParametrizedMorphism.comp_rep ⟨isDiscHomeo_seamTwist, rfl⟩ ⟨isDiscHomeo_longitudeTwist, rfl⟩)
  have h1 := map_eq_of_sameClass τ G hG (f := { w with weight := w.weight + 1 }) hr
    sMorphism_isRepresentedBy (by rw [weight_longitude_seam_longitude]; rfl) sameClass_braid x
  have h2 : τ.map w (fun _ => 𝟙_ C) x = τ.map longitudeTwistMorphism (fun _ => 𝟙_ C)
      (τ.map seamTwistMorphism (fun _ => 𝟙_ C) (τ.map longitudeTwistMorphism (fun _ => 𝟙_ C) x)) :=
    (τ.map_comp longitudeTwistMorphism (seamTwistMorphism.comp longitudeTwistMorphism) (fun _ => 𝟙_ C) x).trans
      (congrArg _ (τ.map_comp seamTwistMorphism longitudeTwistMorphism (fun _ => 𝟙_ C) x))
  rw [← h2, ← h1]
  exact (τ.map_addWeight w (fun _ => 𝟙_ C) x).symm

end FurtherTheory.SMoveTorus

end
