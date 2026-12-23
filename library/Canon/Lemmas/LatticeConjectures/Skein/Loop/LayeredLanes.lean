/-
The passages of sheeted rows beside a row in the middle, as values of layered lanes.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Lanes.LabelledLanes
import Canon.Lemmas.LatticeConjectures.Modular.OpenVertex

/-!
# The passages at a vertex as values of layered lanes

Ranks below `0` belong to the bottom sheet, ranks above `1` to the top sheet and the others to the
middle. Then the half-braiding, the tensorators, `split` and `passFirst` of sheeted rows are
values of layered lanes. An open vertex is the created word, then such lanes, then the caps of its
three corners.

## Main results

* `LatticeConjectures.Skein.vertexBody_eq`: the body of an open vertex is lanes followed by caps.
* `LatticeConjectures.Skein.isLaneValue_bodyLanes`: these lanes are layered.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open LatticeConjectures.Skein.LabelledLanes LatticeConjectures.Modular

namespace LatticeConjectures.Skein

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The lanes of an open vertex after its root side: the five factors are read off, and what
follows `A` passes `a`, the last passes `b`. -/
def bodyLanes (K₀ A K₁ B K₂ : C × C) (a b : C) :
    (tensor C).obj (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))) ⊗ (a ⊗ b) ⟶
      (tensor C).obj K₀ ⊗ (((tensor C).obj A ⊗ a) ⊗
        ((tensor C).obj K₁ ⊗ ((tensor C).obj B ⊗ (b ⊗ (tensor C).obj K₂)))) :=
  split K₀ _ (a ⊗ b) ≫ _ ◁ (passFirst A _ a b ≫
    _ ◁ (split K₁ _ b ≫ _ ◁ (split B K₂ b ≫ _ ◁ (half K₂ b).hom)))

/-- The part of an open vertex after its root side is lanes and the caps on the three corners. -/
theorem vertexBody_eq {K₀ A K₁ B K₂ : C × C} (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C)
    (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C) (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (a b : C) :
    vertexBody κ₀ A κ₁ B κ₂ a b = bodyLanes K₀ A K₁ B K₂ a b ≫
      (κ₀ ▷ _ ≫ (λ_ _).hom ≫
        _ ◁ (κ₁ ▷ _ ≫ (λ_ _).hom ≫ _ ◁ (b ◁ κ₂ ≫ (ρ_ b).hom))) := by
  simp only [vertexBody, bodyLanes, capFirst, capLast,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  simp only [whisker_exchange_assoc, leftUnitor_naturality_assoc,
    ← MonoidalCategory.whiskerLeft_comp]

variable [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] {ι : Type w}
  (pt : ι → C × Bool) (rank : ι → ℝ) {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)

/-- The pair of objects of a pair of rows of labels, the bottom one first. -/
abbrev sheetObj (P : FreeMonoidalCategory ι × FreeMonoidalCategory ι) : C × C :=
  (labelObj pt P.1, labelObj pt P.2)

/-- The pair of rows of two pairs, sheet by sheet. -/
abbrev sheetTensor (P Q : FreeMonoidalCategory ι × FreeMonoidalCategory ι) :
    FreeMonoidalCategory ι × FreeMonoidalCategory ι :=
  (P.1.tensor Q.1, P.2.tensor Q.2)

/-- A pair of rows lies in the two sheets. -/
def IsSheeted (P : FreeMonoidalCategory ι × FreeMonoidalCategory ι) : Prop :=
  (∀ x ∈ labels P.1, rank x < 0) ∧ ∀ x ∈ labels P.2, 1 < rank x

/-- A row lies between the sheets. -/
def IsMiddle (A : FreeMonoidalCategory ι) : Prop :=
  ∀ x ∈ labels A, 0 ≤ rank x ∧ rank x ≤ 1

variable {pt rank} {P Q : FreeMonoidalCategory ι × FreeMonoidalCategory ι}
  {A B : FreeMonoidalCategory ι}

/-- Pairs in the sheets combine sheet by sheet. -/
theorem IsSheeted.tensor (hP : IsSheeted rank P) (hQ : IsSheeted rank Q) :
    IsSheeted rank (sheetTensor P Q) :=
  ⟨fun x hx => (List.mem_append.1 hx).elim (hP.1 x) (hQ.1 x),
    fun x hx => (List.mem_append.1 hx).elim (hP.2 x) (hQ.2 x)⟩

/-- **The half-braiding** is a value of layered lanes: the top part is in front. -/
theorem isLaneValue_half (hP : IsSheeted rank P) (hA : IsMiddle rank A) :
    IsLaneValue pt hθ rank ((P.1.tensor P.2).tensor A) (A.tensor (P.1.tensor P.2))
      (half (sheetObj pt P) (labelObj pt A)).hom :=
  (isLaneValue_associator hθ P.1 P.2 A).comp
    (((isLaneValue_braiding hθ P.2 A fun x hx y hy =>
      (hA y hy).2.trans_lt (hP.2 x hx)).whiskerLeft P.1).comp
      ((isLaneValue_associatorInv hθ P.1 A P.2).comp
        (((isLaneValue_braidingInv hθ P.1 A fun x hx y hy =>
          (hP.1 x hx).trans_le (hA y hy).1).whiskerRight P.2).comp
          (isLaneValue_associator hθ A P.1 P.2))))

/-- The tensorator is a value of layered lanes. -/
theorem isLaneValue_δ (hP : IsSheeted rank P) (hQ : IsSheeted rank Q) :
    IsLaneValue pt hθ rank ((P.1.tensor Q.1).tensor (P.2.tensor Q.2))
      ((P.1.tensor P.2).tensor (Q.1.tensor Q.2))
      (δ (tensor C) (sheetObj pt P) (sheetObj pt Q)) :=
  (isLaneValue_associator hθ P.1 Q.1 (P.2.tensor Q.2)).comp
    (((isLaneValue_associatorInv hθ Q.1 P.2 Q.2).whiskerLeft P.1).comp
      ((((isLaneValue_braidingInv hθ Q.1 P.2 fun x hx y hy => by
        linarith [hQ.1 x hx, hP.2 y hy]).whiskerRight Q.2).whiskerLeft P.1).comp
        (((isLaneValue_associator hθ P.2 Q.1 Q.2).whiskerLeft P.1).comp
          (isLaneValue_associatorInv hθ P.1 P.2 (Q.1.tensor Q.2)))))

/-- Reading off the first factor is a value of layered lanes. -/
theorem isLaneValue_split (A : FreeMonoidalCategory ι) (hP : IsSheeted rank P)
    (hQ : IsSheeted rank Q) :
    IsLaneValue pt hθ rank (((P.1.tensor Q.1).tensor (P.2.tensor Q.2)).tensor A)
      ((P.1.tensor P.2).tensor ((Q.1.tensor Q.2).tensor A))
      (split (sheetObj pt P) (sheetObj pt Q) (labelObj pt A)) :=
  ((isLaneValue_δ hθ hP hQ).whiskerRight A).comp (isLaneValue_associator hθ _ _ A)

/-- The passage of the first of two middle rows is a value of layered lanes. -/
theorem isLaneValue_passFirst (hP : IsSheeted rank P) (hQ : IsSheeted rank Q)
    (hA : IsMiddle rank A) (B : FreeMonoidalCategory ι) :
    IsLaneValue pt hθ rank (((P.1.tensor Q.1).tensor (P.2.tensor Q.2)).tensor (A.tensor B))
      (((P.1.tensor P.2).tensor A).tensor ((Q.1.tensor Q.2).tensor B))
      (passFirst (sheetObj pt P) (sheetObj pt Q) (labelObj pt A) (labelObj pt B)) :=
  (isLaneValue_split hθ (A.tensor B) hP hQ).comp
    ((((isLaneValue_associatorInv hθ (Q.1.tensor Q.2) A B).comp
      (((isLaneValue_half hθ hQ hA).whiskerRight B).comp
        (isLaneValue_associator hθ A (Q.1.tensor Q.2) B))).whiskerLeft (P.1.tensor P.2)).comp
      (isLaneValue_associatorInv hθ (P.1.tensor P.2) A ((Q.1.tensor Q.2).tensor B)))

variable {R K₀ S K₁ T K₂ : FreeMonoidalCategory ι × FreeMonoidalCategory ι}

/-- **The lanes after the root side are layered.** -/
theorem isLaneValue_bodyLanes (h₀ : IsSheeted rank K₀)
    (hS : IsSheeted rank S) (h₁ : IsSheeted rank K₁) (hT : IsSheeted rank T)
    (h₂ : IsSheeted rank K₂) (hA : IsMiddle rank A) (hB : IsMiddle rank B) :
    let W := sheetTensor K₀ (sheetTensor S (sheetTensor K₁ (sheetTensor T K₂)))
    IsLaneValue pt hθ rank ((W.1.tensor W.2).tensor (A.tensor B))
      ((K₀.1.tensor K₀.2).tensor (((S.1.tensor S.2).tensor A).tensor
        ((K₁.1.tensor K₁.2).tensor ((T.1.tensor T.2).tensor (B.tensor (K₂.1.tensor K₂.2))))))
      (bodyLanes (sheetObj pt K₀) (sheetObj pt S) (sheetObj pt K₁)
        (sheetObj pt T) (sheetObj pt K₂) (labelObj pt A) (labelObj pt B)) :=
  (isLaneValue_split hθ (A.tensor B) h₀ (hS.tensor (h₁.tensor (hT.tensor h₂)))).comp
    (((isLaneValue_passFirst hθ hS (h₁.tensor (hT.tensor h₂)) hA B).comp
      (((isLaneValue_split hθ B h₁ (hT.tensor h₂)).comp
        (((isLaneValue_split hθ B hT h₂).comp
          ((isLaneValue_half hθ h₂ hB).whiskerLeft _)).whiskerLeft _)).whiskerLeft
        _)).whiskerLeft _)

end LatticeConjectures.Skein
