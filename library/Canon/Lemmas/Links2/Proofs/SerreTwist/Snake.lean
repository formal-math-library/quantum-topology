/-
Snakes of 1-morphisms read in the homotopy category.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.TensorAssociator
import Canon.Lemmas.Links2.Proofs.SerreTwist.Comparison
import Canon.Lemmas.Links2.Proofs.SerreTwist.Tensor

/-!
# Snakes of 1-morphisms are snakes of the homotopy category

At a point over three labels, a 1-morphism out of the unit beside the third component, followed by
the first component beside a 1-morphism into the unit, is read in the symmetric monoidal homotopy
category as the snake of a copairing and a pairing; so is its mirror image.

## Main definitions and results

* `Published2.Links.SerreTwist.leftSnake`, `rightSnake`: the two snakes.
* `Published2.Links.SerreTwist.reads_leftSnake`, `reads_rightSnake`
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismProgram.Noncompact CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne (hoLabels)

noncomputable section

namespace Published2.Links.SerreTwist

section Algebra

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {X Y Z O M Q R : D}

/-- The snake of a copairing on the left and a pairing on the right. -/
def leftSnake (c : 𝟙_ D ⟶ X ⊗ Y) (e : Y ⊗ Z ⟶ 𝟙_ D) : Z ⟶ X :=
  (λ_ Z).inv ≫ c ▷ Z ≫ (α_ X Y Z).hom ≫ X ◁ e ≫ (ρ_ X).hom

/-- The snake of a copairing on the right and a pairing on the left. -/
def rightSnake (c : 𝟙_ D ⟶ Y ⊗ Z) (e : X ⊗ Y ⟶ 𝟙_ D) : X ⟶ Z :=
  (ρ_ X).inv ≫ X ◁ c ≫ (α_ X Y Z).inv ≫ e ▷ Z ≫ (λ_ Z).hom

variable {υ : 𝟙_ D ≅ O} {τM : X ⊗ Y ≅ M} {τQ : Y ⊗ Z ≅ Q} {τL : M ⊗ Z ≅ R} {τR : X ⊗ Q ≅ R}
  {uZ : O ⊗ Z ≅ Z} {uX : X ⊗ O ≅ X}
  (ha : (α_ X Y Z).hom ≫ X ◁ τQ.hom ≫ τR.hom = τM.hom ▷ Z ≫ τL.hom)
  (hZ : υ.hom ▷ Z ≫ uZ.hom = (λ_ Z).hom) (hX : X ◁ υ.hom ≫ uX.hom = (ρ_ X).hom)

include ha hZ hX

/-- The left snake through named tensor products. -/
theorem leftSnake_eq (ℓ : O ⟶ M) (ε : Q ⟶ O) :
    (uZ.inv ≫ (ℓ ⊗ₘ 𝟙 Z) ≫ τL.hom) ≫ τR.inv ≫ (𝟙 X ⊗ₘ ε) ≫ uX.hom =
      leftSnake (υ.hom ≫ ℓ ≫ τM.inv) (τQ.hom ≫ ε ≫ υ.inv) := by
  have h₁ : uZ.inv = (λ_ Z).inv ≫ υ.hom ▷ Z := by
    rw [Iso.eq_inv_comp, ← hZ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h₂ : uX.hom = X ◁ υ.inv ≫ (ρ_ X).hom := by simp [← hX]
  have h₃ : τL.hom ≫ τR.inv = τM.inv ▷ Z ≫ (α_ X Y Z).hom ≫ X ◁ τQ.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, ha]
    simp
  simp [leftSnake, h₁, h₂, reassoc_of% h₃]

/-- The right snake through named tensor products. -/
theorem rightSnake_eq (ℓ : O ⟶ Q) (ε : M ⟶ O) :
    (uX.inv ≫ (𝟙 X ⊗ₘ ℓ) ≫ τR.hom) ≫ τL.inv ≫ (ε ⊗ₘ 𝟙 Z) ≫ uZ.hom =
      rightSnake (υ.hom ≫ ℓ ≫ τQ.inv) (τM.hom ≫ ε ≫ υ.inv) := by
  have h₁ : uX.inv = (ρ_ X).inv ≫ X ◁ υ.hom := by
    rw [Iso.eq_inv_comp, ← hX, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h₂ : uZ.hom = υ.inv ▷ Z ≫ (λ_ Z).hom := by simp [← hZ]
  have h₃ : τR.hom ≫ τL.inv = X ◁ τQ.inv ≫ (α_ X Y Z).inv ≫ τM.hom ▷ Z := by
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, ← ha]
    simp
  simp [rightSnake, h₁, h₂, reassoc_of% h₃]

end Algebra

section Point

open CobordismLow.DimensionOne (firstTensor lastTensor)
open CobordismLow.DimensionOne.Labels (first_pr₀ first_pr₁ first_fold last_pr₀ last_pr₁ last_fold)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  [MonoidalCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
  [SymmetricCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
  (h : InducedComparisons (C ⋙ truncation 1 1)) (T : hoCat ((C ⋙ truncation 1 1).obj (3 : ℕ)))

/-- The unit at an object over three labels. -/
def unitAt : 𝟙_ (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) ≅
    (hoLabels (C ⋙ truncation 1 1) (SegalGamma.ofFun ![0, 0, 0])).obj T :=
  unitIsoAt h T (z₀ := gammaToZero 3) (SegalGamma.hom_ext (by decide))

/-- The unit beside the last of three labels. -/
private def unitTensor : (hoLabels (C ⋙ truncation 1 1) (SegalGamma.ofFun ![0, 0, 0])).obj T ⊗
      (hoLabels (C ⋙ truncation 1 1) (SegalGamma.segalMorphism 3 2)).obj T ≅
    (hoLabels (C ⋙ truncation 1 1) (SegalGamma.segalMorphism 3 2)).obj T :=
  tensorIsoAt (C ⋙ truncation 1 1) h.tensorIso (SegalGamma.ofFun ![0, 0, 2])
    (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide))
    (SegalGamma.hom_ext (by decide)) T

/-- The first of three labels beside the unit. -/
private def tensorUnit : (hoLabels (C ⋙ truncation 1 1) (SegalGamma.segalMorphism 3 0)).obj T ⊗
      (hoLabels (C ⋙ truncation 1 1) (SegalGamma.ofFun ![0, 0, 0])).obj T ≅
    (hoLabels (C ⋙ truncation 1 1) (SegalGamma.segalMorphism 3 0)).obj T :=
  tensorIsoAt (C ⋙ truncation 1 1) h.tensorIso (SegalGamma.ofFun ![1, 0, 0])
    (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide))
    (SegalGamma.hom_ext (by decide)) T

private theorem unitAt_unitTensor :
    (unitAt h T).hom ▷ _ ≫ (unitTensor h T).hom = (λ_ _).hom :=
  leftUnitor_tensorIsoAt h T (z₀ := gammaToZero 3) _ (SegalGamma.hom_ext (by decide))
    (SegalGamma.hom_ext (by decide)) _ _ _

private theorem unitAt_tensorUnit :
    _ ◁ (unitAt h T).hom ≫ (tensorUnit h T).hom = (ρ_ _).hom :=
  rightUnitor_tensorIsoAt h T (z₀ := gammaToZero 3) (φ := SegalGamma.ofFun ![2, 0, 0]) _
    (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide))
    (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide))
    (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) _ _ _

variable {T} {P : LabelBicat hC threeLabel} (hT : P.mark = cellPoint (X := C.obj (3 : ℕ)) T.as)
  {o m q t x z : LabelBicat hC oneLabel} {uz : TensorObj hC o z z} {wl : TensorObj hC m z t}
  {wr : TensorObj hC x q t} {ux : TensorObj hC x o x}
  (huz : (labelMap hC (SegalGamma.ofFun ![0, 0, 2])).obj P = uz.pair)
  (hwl : (labelMap hC foldHead).obj P = wl.pair) (hwr : (labelMap hC foldLast).obj P = wr.pair)
  (hux : (labelMap hC (SegalGamma.ofFun ![1, 0, 0])).obj P = ux.pair)

include hT huz hwl hwr hux

/-- **The left snake of two 1-morphisms is the left snake of their morphisms.** -/
theorem reads_leftSnake {L : o ⟶ m} {E : q ⟶ o}
    {ℓ : (hoLabels (C ⋙ truncation 1 1) (SegalGamma.ofFun ![0, 0, 0])).obj T ⟶
      (hoLabels (C ⋙ truncation 1 1) (SegalGamma.ofFun ![1, 1, 0])).obj T}
    {ε : (hoLabels (C ⋙ truncation 1 1) (SegalGamma.ofFun ![0, 1, 1])).obj T ⟶
      (hoLabels (C ⋙ truncation 1 1) (SegalGamma.ofFun ![0, 0, 0])).obj T}
    (hL : Reads₁ L ℓ) (hE : Reads₁ E ε) :
    Reads₁ ((TensorObj.tensor uz wl).obj (L, 𝟙 z) ≫ (TensorObj.tensor wr ux).obj (𝟙 x, E))
      (leftSnake ((unitAt h T).hom ≫ ℓ ≫ (firstTensor h T).inv)
        ((lastTensor h T).hom ≫ ε ≫ (unitAt h T).inv)) := by
  have cl := isComparison_tensorIsoAt (h := h) hT foldHead first_pr₀ first_pr₁ first_fold hwl
  have cr := isComparison_tensorIsoAt (h := h) hT foldLast last_pr₀ last_pr₁ last_fold hwr
  have cz : IsComparison h uz (unitTensor h T) := isComparison_tensorIsoAt hT _ _ _ _ huz
  have cx : IsComparison h ux (tensorUnit h T) := isComparison_tensorIsoAt hT _ _ _ _ hux
  exact Eq.mp (congrArg (Reads₁ _)
      (leftSnake_eq (h.associator_eq T) (unitAt_unitTensor h T) (unitAt_tensorUnit h T) ℓ ε))
    ((cz.reads_tensor cl hL (reads_id (hasCompleteCells hC oneLabel) cz.marks.2.1)).comp
      (cr.reads_tensor cx (reads_id (hasCompleteCells hC oneLabel) cx.marks.1) hE))

/-- **The right snake of two 1-morphisms is the right snake of their morphisms.** -/
theorem reads_rightSnake {L : o ⟶ q} {E : m ⟶ o}
    {ℓ : (hoLabels (C ⋙ truncation 1 1) (SegalGamma.ofFun ![0, 0, 0])).obj T ⟶
      (hoLabels (C ⋙ truncation 1 1) (SegalGamma.ofFun ![0, 1, 1])).obj T}
    {ε : (hoLabels (C ⋙ truncation 1 1) (SegalGamma.ofFun ![1, 1, 0])).obj T ⟶
      (hoLabels (C ⋙ truncation 1 1) (SegalGamma.ofFun ![0, 0, 0])).obj T}
    (hL : Reads₁ L ℓ) (hE : Reads₁ E ε) :
    Reads₁ ((TensorObj.tensor ux wr).obj (𝟙 x, L) ≫ (TensorObj.tensor wl uz).obj (E, 𝟙 z))
      (rightSnake ((unitAt h T).hom ≫ ℓ ≫ (lastTensor h T).inv)
        ((firstTensor h T).hom ≫ ε ≫ (unitAt h T).inv)) := by
  have cl := isComparison_tensorIsoAt (h := h) hT foldHead first_pr₀ first_pr₁ first_fold hwl
  have cr := isComparison_tensorIsoAt (h := h) hT foldLast last_pr₀ last_pr₁ last_fold hwr
  have cz : IsComparison h uz (unitTensor h T) := isComparison_tensorIsoAt hT _ _ _ _ huz
  have cx : IsComparison h ux (tensorUnit h T) := isComparison_tensorIsoAt hT _ _ _ _ hux
  exact Eq.mp (congrArg (Reads₁ _)
      (rightSnake_eq (h.associator_eq T) (unitAt_unitTensor h T) (unitAt_tensorUnit h T) ℓ ε))
    ((cx.reads_tensor cr (reads_id (hasCompleteCells hC oneLabel) cx.marks.1) hL).comp
      (cl.reads_tensor cz hE (reads_id (hasCompleteCells hC oneLabel) cz.marks.2.1)))

end Point

end Published2.Links.SerreTwist
