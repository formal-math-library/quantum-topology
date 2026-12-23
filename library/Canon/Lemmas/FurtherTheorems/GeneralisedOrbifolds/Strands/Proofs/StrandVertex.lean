/-
Vertices of lines with strands of `C_A`.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.OneFour
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Triple
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.CornerClose

/-!
# Vertices with strands

Two lines `T` with strands of objects of `C_A` on their left meet in a vertex, the strands in a
coupon of `C_A` on the left of it.  A coupon of three strands beside three lines is linear in the
morphism of `C_A`.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.strandVertex`: vertices with strands.
* `FurtherTheorems.GeneralisedOrbifolds.besideLines`: coupons of three strands beside lines.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject
open FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} {X Y Z X' Y' Z' : D.CrossingObject}

attribute [local instance] CrossingObject.monoidalCategory

/-- **A vertex with strands**: two lines `T` with strands of objects of `C_A` on their left meet in
the vertex that the contraction on the sheet `i` enters, and the strands in the coupon of a morphism
of `C_A`. -/
def strandVertex (i : Fin 2) (f : X ⊗ Y ⟶ X' ⊗ Y') :
    (X.X ⊗ D.T) ⊗ (Y.X ⊗ D.T) ⟶ (X'.X ⊗ D.T) ⊗ (Y'.X ⊗ D.T) :=
  dressed (Y.sigmaBar i) (strandCoupon f) (vertexAt D i) (Y'.sigma i.rev)

/-- The vertex with strands that the contraction on the sheet `1` enters. -/
theorem strandVertex_one (f : X ⊗ Y ⟶ X' ⊗ Y') : strandVertex 1 f =
    dressed (Y.sigmaBar 1) (strandCoupon f) D.vertex (Y'.sigma 0) := rfl

/-- The vertex with strands that the contraction on the sheet `0` enters. -/
theorem strandVertex_zero (f : X ⊗ Y ⟶ X' ⊗ Y') : strandVertex 0 f =
    dressed (Y.sigmaBar 0) (strandCoupon f) D.vertexBar (Y'.sigma 1) := rfl

/-- A coupon of three strands beside a map of lines, between two fixed maps, as a linear function of
the morphism of `C_A`. -/
def besideLines {L L' M N : C} (p : M ⟶ ((X.X ⊗ Y.X) ⊗ Z.X) ⊗ L) (t : L ⟶ L')
    (q : ((X'.X ⊗ Y'.X) ⊗ Z'.X) ⊗ L' ⟶ N) :
    ((X ⊗ Y) ⊗ Z ⟶ (X' ⊗ Y') ⊗ Z') →ₗ[k] (M ⟶ N) where
  toFun F := p ≫ (tripleCoupon F ⊗ₘ t) ≫ q
  map_add' F G := by
    have e : tripleCoupon (F + G) = tripleCoupon F + tripleCoupon G := by
      simp only [tripleCoupon]
      rw [show (F + G).1 = F.1 + G.1 from rfl, Preadditive.add_comp, Preadditive.comp_add]
    rw [e, MonoidalPreadditive.add_tensor, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c F := by
    have e : tripleCoupon (c • F) = c • tripleCoupon F := by
      simp only [tripleCoupon]
      rw [show (c • F).1 = c • F.1 from rfl, Linear.smul_comp, Linear.comp_smul]
    rw [e, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.smul_comp, Linear.comp_smul, ← MonoidalCategory.tensorHom_def, RingHom.id_apply]

end FurtherTheorems.GeneralisedOrbifolds

end
