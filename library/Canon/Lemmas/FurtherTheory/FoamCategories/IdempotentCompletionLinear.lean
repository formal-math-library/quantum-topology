/-
The idempotent completion of a linear bicategory is linear.
-/
import Canon.CategoryTheory.Bicategory.GradedIdempotentCompletion
import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear

/-!
# The idempotent completion of a linear bicategory

A scalar multiplies the underlying 2-morphism of a 2-morphism of the idempotent completion, and
whiskering there is horizontal composition with an idempotent. So the completion of a linear
bicategory is linear.
-/

universe w₀ w v u

namespace FurtherTheory

open CategoryTheory CategoryTheory.Bicategory

/-- The idempotent completion of a `k`-linear bicategory is `k`-linear. -/
theorem bicategoryLinear_localIdempotentCompletion (k : Type w₀) [CommRing k] (B : Type u)
    [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    [BicategoryLinear k B] : BicategoryLinear k (LocalIdempotentCompletion B) where
  whiskerLeft_add P _ _ φ ψ := Idempotents.Karoubi.Hom.ext <| by
    show hcomp₂ P.p (φ.f + ψ.f) = hcomp₂ P.p φ.f + hcomp₂ P.p ψ.f
    simp [hcomp₂, BicategoryLinear.whiskerLeft_add (k := k), Preadditive.comp_add]
  whiskerLeft_smul P _ _ r φ := Idempotents.Karoubi.Hom.ext <| by
    show hcomp₂ P.p (r • φ.f) = r • hcomp₂ P.p φ.f
    simp [hcomp₂, BicategoryLinear.whiskerLeft_smul, Linear.comp_smul]
  add_whiskerRight φ ψ Q := Idempotents.Karoubi.Hom.ext <| by
    show hcomp₂ (φ.f + ψ.f) Q.p = hcomp₂ φ.f Q.p + hcomp₂ ψ.f Q.p
    simp [hcomp₂, BicategoryLinear.add_whiskerRight (k := k), Preadditive.add_comp]
  smul_whiskerRight r φ Q := Idempotents.Karoubi.Hom.ext <| by
    show hcomp₂ (r • φ.f) Q.p = r • hcomp₂ φ.f Q.p
    simp [hcomp₂, BicategoryLinear.smul_whiskerRight, Linear.smul_comp]

end FurtherTheory
