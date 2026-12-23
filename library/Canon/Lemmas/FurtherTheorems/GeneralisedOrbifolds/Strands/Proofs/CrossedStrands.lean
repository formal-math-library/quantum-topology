/-
Strands of `C_A` on either side of a line cross each other.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.LineSlides
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.Reversed

/-!
# Strands on either side of a line

A strand of `C_A` on the left of a line and one on its right cross each other in `C_A` where they
meet on one side of the line.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.sigma_crossLeftwards_sigma`: crossings beside a line.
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
  {D : SpecialOrbifoldDatum k θ} (X Y : D.CrossingObject)

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory

variable (i : Fin 2)

/-- **Strands beside a line cross each other.** -/
theorem sigma_crossLeftwards_sigmaBar :
    𝟙 ((X.X ⊗ D.T) ⊗ Y.X) ⊗≫ X.sigma i ▷ Y.X ⊗≫
        D.T ◁ (crossLeftwards (decide (i = 0)) Y.X X.X).hom ⊗≫ Y.sigmaBar i.rev ▷ X.X ⊗≫
          Y.X ◁ X.sigmaBar i =
      𝟙 _ ⊗≫ X.X ◁ Y.sigmaBar i.rev ⊗≫
        strandCoupon (crossLeftwards (decide (i = 0)) Y X).hom ▷ D.T ⊗≫ 𝟙 _ := by
  let c := strandCoupon (crossLeftwards (decide (i = 0)) Y X).hom
  have e : X.X ◁ Y.sigmaBar i.rev ≫ (α_ X.X Y.X D.T).inv ≫
      contraction X.bimodule.actRight Y.bimodule.actLeft ▷ D.T =
      (α_ X.X D.T Y.X).inv ≫ X.below ▷ Y.X ≫ (α_ X.X D.T Y.X).hom ≫ X.X ◁ Y.sigmaBar i.rev ≫
        (α_ X.X Y.X D.T).inv := by
    have h := contraction_natural (f := 𝟙 X.X) (r := X.bimodule.actRight)
      (r' := X.bimodule.actRight) (by simp) (Y.isCrossingBar_sigmaBar i.rev).left.symm
    rw [contraction_actFirstLeft, contraction_actFirstLeft, id_tensorHom] at h
    rw [← cancel_mono (α_ X.X Y.X D.T).hom]
    simpa using h
  have h := congrArg (X.sigma i ▷ Y.X ≫ (α_ D.T X.X Y.X).hom ≫ ·)
    (crossLeftwards_strandCoupon Y X i).symm
  simp only [crossPairBar, Category.assoc, Iso.hom_inv_id_assoc] at h
  rw [← comp_whiskerRight_assoc, X.sigma_sigmaBar i] at h
  calc
    _ = 𝟙 _ ⊗≫ (X.sigma i ▷ Y.X ≫ (α_ D.T X.X Y.X).hom ≫
        D.T ◁ (crossLeftwards (decide (i = 0)) Y.X X.X).hom ≫ (α_ D.T Y.X X.X).inv ≫
          Y.sigmaBar i.rev ▷ X.X ≫ (α_ Y.X D.T X.X).hom ≫ Y.X ◁ X.sigmaBar i ≫
            (α_ Y.X X.X D.T).inv) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((α_ X.X D.T Y.X).inv ≫ X.below ▷ Y.X ≫ (α_ X.X D.T Y.X).hom ≫
          X.X ◁ Y.sigmaBar i.rev ≫ (α_ X.X Y.X D.T).inv) ⊗≫ c ▷ D.T ⊗≫ 𝟙 _ := by
      rw [← h]; simp only [c]; monoidal
    _ = 𝟙 _ ⊗≫ X.X ◁ Y.sigmaBar i.rev ⊗≫
        (contraction X.bimodule.actRight Y.bimodule.actLeft ▷ D.T ≫ c ▷ D.T) ⊗≫ 𝟙 _ := by
      rw [← e]; monoidal
    _ = _ := by rw [← comp_whiskerRight, contraction_strandCoupon]

omit [IsIdempotentComplete C] in
/-- The region between a line and a strand passes another strand. -/
theorem above_crossLeftwards_sigmaBar :
    D.T ◁ (crossLeftwards (decide (i = 0)) Y.X X.X).hom ⊗≫ Y.sigmaBar i.rev ▷ X.X ⊗≫
        Y.X ◁ X.above i =
      𝟙 _ ⊗≫ X.above i ▷ Y.X ⊗≫ D.T ◁ (crossLeftwards (decide (i = 0)) Y.X X.X).hom ⊗≫
        Y.sigmaBar i.rev ▷ X.X ⊗≫ 𝟙 (Y.X ⊗ (D.T ⊗ X.X)) := by
  have hd : decide (i.rev = 0) = !decide (i = 0) := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals rfl
  have h := contraction_natural (g := 𝟙 X.X) (l := X.bimodule.actLeft)
    (l' := X.bimodule.actLeft) (Y.isCrossingBar_sigmaBar i.rev).rightOther.symm (by simp)
  simp only [tensorHom_id, contraction_actSecondRight, DefectTQFT.contraction_actFirstRight,
    Category.assoc, hd, crossLeftwards_not, crossLeftwards_not_inv, Fin.rev_rev] at h
  calc
    _ = 𝟙 _ ⊗≫ D.T ◁ (crossLeftwards (decide (i = 0)) Y.X X.X).hom ⊗≫ (Y.sigmaBar i.rev ▷ X.X ≫
        (α_ Y.X D.T X.X).hom ≫ Y.X ◁ X.above i ≫ (α_ Y.X D.T X.X).inv) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ ((crossLeftwards (decide (i = 0)) Y.X X.X).hom ≫
          (crossLeftwards (decide (i = 0)) Y.X X.X).inv) ⊗≫ X.above i ▷ Y.X ⊗≫
        D.T ◁ (crossLeftwards (decide (i = 0)) Y.X X.X).hom ⊗≫ Y.sigmaBar i.rev ▷ X.X ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

/-- **Strands beside a line cross each other** and the line. -/
theorem sigma_crossLeftwards_sigma :
    𝟙 ((X.X ⊗ D.T) ⊗ Y.X) ⊗≫ X.sigma i ▷ Y.X ⊗≫
        D.T ◁ (crossLeftwards (decide (i = 0)) Y.X X.X).hom ⊗≫ Y.sigmaBar i.rev ▷ X.X ⊗≫
          𝟙 (Y.X ⊗ (D.T ⊗ X.X)) =
      𝟙 _ ⊗≫ X.X ◁ Y.sigmaBar i.rev ⊗≫
        strandCoupon (crossLeftwards (decide (i = 0)) Y X).hom ▷ D.T ⊗≫ Y.X ◁ X.sigma i := by
  have h := sigma_crossLeftwards_sigmaBar X Y i
  symm
  calc
    _ = (𝟙 ((X.X ⊗ D.T) ⊗ Y.X) ⊗≫ X.X ◁ Y.sigmaBar i.rev ⊗≫
        strandCoupon (crossLeftwards (decide (i = 0)) Y X).hom ▷ D.T ⊗≫ 𝟙 _) ≫
          Y.X ◁ X.sigma i := by monoidal
    _ = 𝟙 _ ⊗≫ X.sigma i ▷ Y.X ⊗≫ (D.T ◁ (crossLeftwards (decide (i = 0)) Y.X X.X).hom ⊗≫
        Y.sigmaBar i.rev ▷ X.X ⊗≫ Y.X ◁ (X.sigmaBar i ≫ X.sigma i)) := by rw [← h]; monoidal
    _ = 𝟙 _ ⊗≫ (X.sigma i ≫ X.above i) ▷ Y.X ⊗≫
        D.T ◁ (crossLeftwards (decide (i = 0)) Y.X X.X).hom ⊗≫ Y.sigmaBar i.rev ▷ X.X ⊗≫ 𝟙 _ := by
      rw [X.sigmaBar_sigma i, above_crossLeftwards_sigmaBar]; monoidal
    _ = _ := by rw [X.sigma_above i]

end FurtherTheorems.GeneralisedOrbifolds

end
