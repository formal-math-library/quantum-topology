/-
The vectors of the torus with one hole which a modular functor gives to the simple classes.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.GluingFlip

/-!
# Vectors of the torus

A modular functor extended by `C` gives the torus with one hole, labelled by the unit, the sum over
the simple classes `i` of the spaces of the sphere with labels `𝟙`, `i` and its dual.  The
coevaluation of `i` is a vector of the summand of `i`.

* `FurtherTheory.SMoveTorus.coevWord`: the coevaluation as a word.
* `FurtherTheory.SMoveTorus.torusVec`: the vector of the torus, with its components.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat
open BordismB BordismB.ParametrizedSurface

noncomputable section

namespace FurtherTheory.SMoveTorus

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The coevaluation of `X` as a word of three letters, the first of them the unit. -/
def coevWord (X : C) : 𝟙_ C ⟶ tensorWord [𝟙_ C, X, Xᘁ] :=
  η_ X Xᘁ ≫ X ◁ (ρ_ (Xᘁ : C)).inv ≫ (λ_ _).inv

variable [Preadditive C] [Linear ℂ C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : IsRibbon θ}
  {hC : IsSemisimple C ∧ Finite (SimpleClass C)} (τ : ExtendedModularFunctor C θ hθ hC)

open Classical in
/-- The vector of the torus given by the coevaluation in the summand of `i`. -/
def torusVec (i : SimpleClass C) : (τ.space oneHoled).obj fun _ => 𝟙_ C :=
  (τ.glueIso gluing _).symm (DirectSum.lof ℂ _
    (fun i => (τ.space threeHoled).obj (gluing.labels i.out (i.out)ᘁ fun _ => 𝟙_ C)) i
    ((τ.sphereIso threeHoledStandard _).symm
      (coevWord i.out ≫ eqToHom (congrArg tensorWord (word_gluing _ _)))))

/-- Its component. -/
theorem glueIso_torusVec_self (i : SimpleClass C) : τ.glueIso gluing _ (torusVec τ i) i =
    (τ.sphereIso threeHoledStandard _).symm
      (coevWord i.out ≫ eqToHom (congrArg tensorWord (word_gluing _ _))) := by
  classical
  rw [torusVec, LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same]

/-- Its other components vanish. -/
theorem glueIso_torusVec_of_ne {i j : SimpleClass C} (h : i ≠ j) :
    τ.glueIso gluing _ (torusVec τ i) j = 0 := by
  classical
  rw [torusVec, LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of,
    DirectSum.of_eq_of_ne _ _ _ h.symm]

end FurtherTheory.SMoveTorus

end
