/-
Labels of points with strands and weights.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.VertexOneFour

/-!
# Labels with strands

Two lines `T` with strands of an object of `C_A` on their left meet in a point.  Its label is the
vertex with strands, with the inverse of `ψ` on the sheets that enter and leave.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.strandLabel`: the label of a point.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.dressed_tau`: the weights of a label.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject
open FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} {X Y X' Y' : D.CrossingObject}

/-- **The label of a point with strands** is the vertex with strands, with `ψ⁻¹` on the sheets that
enter and leave. -/
theorem dressed_tau (i : Fin 2) (g : X.X ⊗ Y.X ⟶ X'.X ⊗ Y'.X) :
    dressed (D.T ◁ Y.rightWeight.hom ≫ Y.tauBar i) g
        (D.weightLeft ▷ D.T ≫ ![D.alphaBar, D.alpha] i)
        (Y'.tau i.rev ≫ D.T ◁ Y'.rightWeight.hom) =
      (X.X ◁ (D.sheetWeight i).inv) ▷ (Y.X ⊗ D.T) ≫
        dressed (Y.sigmaBar i) g (vertexAt D i) (Y'.sigma i.rev) ≫
          (X'.X ◁ (D.sheetWeight i.rev).inv) ▷ (Y'.X ⊗ D.T) := by
  have h1 : D.T ◁ Y.rightWeight.hom ≫ Y.tauBar i = Y.tauBar i ≫ Y.X ◁ (D.sheetWeight i).hom := by
    have e := actRightBy_naturality (Y.tauBar_right i).symm D.psi.hom
    rwa [actRightBy_actSecondRight, actRightBy_actSecondRight] at e
  have h2 : Y'.tau i.rev ≫ D.T ◁ Y'.rightWeight.hom =
      Y'.X ◁ (D.sheetWeight i.rev).hom ≫ Y'.tau i.rev :=
    ((Y'.isCrossing_tau i.rev).whiskerLeft_actRightBy _).symm
  have hp : ![D.alphaBar, D.alpha] i ≫ D.leftWeight.hom ▷ D.T =
      D.leftWeight.hom ▷ D.T ≫ ![D.alphaBar, D.alpha] i := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · have e := actLeftBy_naturality D.alphaBar_left.symm D.psi.hom
      rw [actLeftBy_actFirstLeft] at e
      exact e.symm
    · exact D.alpha_leftWeight.symm
  have hv : vertexAt D i = (D.sheetWeight i).hom ▷ D.T ≫ ![D.alphaBar, D.alpha] i ≫
      (D.sheetWeight i.rev).hom ▷ D.T := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rfl
    · rfl
  have hm : ∀ (a b v : D.T ⊗ D.T ⟶ D.T ⊗ D.T),
      (X.X ⊗ Y.X) ◁ a ≫ (g ⊗ₘ v) ≫ (X'.X ⊗ Y'.X) ◁ b = (g ⊗ₘ (a ≫ v ≫ b)) := fun a b v => by
    simp [← id_tensorHom]
  have hL : D.leftWeight.hom ▷ D.T ≫ vertexAt D i ≫ D.leftWeight.hom ▷ D.T =
      (D.sheetWeight i).hom ▷ D.T ≫ (D.weightLeft ▷ D.T ≫ ![D.alphaBar, D.alpha] i) ≫
        (D.sheetWeight i.rev).hom ▷ D.T := by
    calc
      _ = (D.leftWeight.hom ≫ (D.sheetWeight i).hom) ▷ D.T ≫ ![D.alphaBar, D.alpha] i ≫
          ((D.sheetWeight i.rev).hom ≫ D.leftWeight.hom) ▷ D.T := by rw [hv]; simp
      _ = ((D.sheetWeight i).hom ≫ D.leftWeight.hom) ▷ D.T ≫ (![D.alphaBar, D.alpha] i ≫
          D.leftWeight.hom ▷ D.T) ≫ (D.sheetWeight i.rev).hom ▷ D.T := by
        rw [D.leftWeight_sheetWeight i, ← D.leftWeight_sheetWeight i.rev]; simp
      _ = _ := by
        rw [hp, show D.weightLeft = D.leftWeight.hom ≫ D.leftWeight.hom from rfl]; simp
  generalize ![D.alphaBar, D.alpha] i = p at *
  rw [h1, h2]
  simp only [dressed]
  calc
    _ = 𝟙 _ ⊗≫ X.X ◁ Y.tauBar i ▷ D.T ⊗≫ ((X.X ⊗ Y.X) ◁ ((D.sheetWeight i).hom ▷ D.T) ≫
          (g ⊗ₘ (D.weightLeft ▷ D.T ≫ p)) ≫ (X'.X ⊗ Y'.X) ◁ ((D.sheetWeight i.rev).hom ▷ D.T)) ⊗≫
        X'.X ◁ Y'.tau i.rev ▷ D.T ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X.X ◁ (((D.sheetWeight i).inv ≫ (D.sheetWeight i).hom) ▷ Y.X ≫
          Y.tauBar i) ▷ D.T ⊗≫ ((X.X ⊗ Y.X) ◁ (D.leftWeight.hom ▷ D.T) ≫
            (g ⊗ₘ vertexAt D i) ≫ (X'.X ⊗ Y'.X) ◁ (D.leftWeight.hom ▷ D.T)) ⊗≫
        X'.X ◁ (Y'.tau i.rev ≫ ((D.sheetWeight i.rev).hom ≫
          (D.sheetWeight i.rev).inv) ▷ Y'.X) ▷ D.T ⊗≫ 𝟙 _ := by
      rw [hm, hm, hL]; simp
    _ = _ := by
      simp only [sigma, weighted, sigmaBar]; monoidal

/-- `ψ⁻¹` on the sheet that a strand crosses from is `ψ⁻¹` on the left of the strand. -/
theorem sheetWeight_dressed (i : Fin 2) (g : X.X ⊗ Y.X ⟶ X'.X ⊗ Y'.X)
    (v : D.T ⊗ D.T ⟶ D.T ⊗ D.T) (s : Y'.X ⊗ D.T ⟶ D.T ⊗ Y'.X) :
    (X.X ◁ (D.sheetWeight i).inv) ▷ (Y.X ⊗ D.T) ≫ dressed (Y.sigmaBar i) g v s =
      (X.X ⊗ D.T) ◁ Y.leftWeight.inv ▷ D.T ≫ dressed (Y.sigmaBar i) g v s := by
  have e : (D.sheetWeight i).inv ▷ Y.X ≫ Y.sigmaBar i = D.T ◁ Y.leftWeight.inv ≫ Y.sigmaBar i := by
    have h := Y.sheetWeight_whiskerRight_comp i (Y.above_sigmaBar i)
    have h' := congrArg (fun z => (D.sheetWeight i).inv ▷ Y.X ≫ D.T ◁ Y.leftWeight.inv ≫ z) h
    simpa [← whisker_exchange_assoc, ← comp_whiskerRight_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc] using h'.symm
  simp only [dressed]
  calc
    _ = 𝟙 _ ⊗≫ X.X ◁ ((D.sheetWeight i).inv ▷ Y.X ≫ Y.sigmaBar i) ▷ D.T ⊗≫ (g ⊗ₘ v) ⊗≫
        X'.X ◁ s ▷ D.T ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [e]; monoidal

/-- `ψ⁻¹` on the sheet that a strand crosses onto is `ψ⁻¹` on the left of the strand. -/
theorem dressed_sheetWeight (i : Fin 2) (b : D.T ⊗ Y.X ⟶ Y.X ⊗ D.T)
    (g : X.X ⊗ Y.X ⟶ X'.X ⊗ Y'.X) (v : D.T ⊗ D.T ⟶ D.T ⊗ D.T) :
    dressed b g v (Y'.sigma i) ≫ (X'.X ◁ (D.sheetWeight i).inv) ▷ (Y'.X ⊗ D.T) =
      dressed b g v (Y'.sigma i) ≫ (X'.X ⊗ D.T) ◁ Y'.leftWeight.inv ▷ D.T := by
  have e : Y'.sigma i ≫ (D.sheetWeight i).inv ▷ Y'.X = Y'.sigma i ≫ D.T ◁ Y'.leftWeight.inv := by
    have h := contraction_actRightBy (D.actAt_mul i) Y'.bimodule.mul_actLeft D.isCentralEnd_psi_inv
    have h' := congrArg (Y'.sigma i ≫ ·) h
    rwa [reassoc_of% Y'.sigma_above i, reassoc_of% Y'.sigma_above i] at h'
  simp only [dressed]
  calc
    _ = 𝟙 _ ⊗≫ X.X ◁ b ▷ D.T ⊗≫ (g ⊗ₘ v) ⊗≫
        X'.X ◁ (Y'.sigma i ≫ (D.sheetWeight i).inv ▷ Y'.X) ▷ D.T ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [e]; monoidal

variable [IsIdempotentComplete C]

attribute [local instance] CrossingObject.monoidalCategory

/-- **The label of a point with strands**: two lines `T` with strands on their left meet in `α` for
`i = 1` and in `ᾱ` for `i = 0`, the strands in the coupon of `f`. -/
def strandLabel (i : Fin 2) (f : X ⊗ Y ⟶ X' ⊗ Y') :
    (X.X ⊗ D.T) ⊗ (Y.X ⊗ D.T) ⟶ (X'.X ⊗ D.T) ⊗ (Y'.X ⊗ D.T) :=
  dressed (D.T ◁ Y.rightWeight.hom ≫ Y.tauBar i) (strandCoupon f)
    (D.weightLeft ▷ D.T ≫ ![D.alphaBar, D.alpha] i) (Y'.tau i.rev ≫ D.T ◁ Y'.rightWeight.hom)

end FurtherTheorems.GeneralisedOrbifolds

end
