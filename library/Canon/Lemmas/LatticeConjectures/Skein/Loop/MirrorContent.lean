import Canon.Lemmas.LatticeConjectures.Skein.Loop.VertexContent
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.BentMirror

/-!
# The value of the content of a mirrored vertex

At a fusion vertex the word of the root stands last. Lanes that read it so, the rest of a vertex
and the lanes that read each leg at the head of its edge are layered lanes followed by a row of
caps of neighbours in the three corners.

## Main results

* `LatticeConjectures.Skein.exists_passFirst_vertexBody_eq`: a mirrored vertex after its
  created word is lanes followed by a row of caps.
-/

open CategoryTheory MonoidalCategory RibbonGraphB FusionTheory
open scoped CategoryTheory.Prod
open LatticeConjectures.Skein.LabelledLanes LatticeConjectures.Modular

universe w v u t

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

section Lanes

variable {ι : Type w} {lab : ι → C × Bool} {rank : ι → ℝ}
  {Q Z : FreeMonoidalCategory ι × FreeMonoidalCategory ι} {M : FreeMonoidalCategory ι}

/-- The lanes that read a leg at the head of its edge are layered. -/
theorem isLaneValue_headLanes (hQ : IsSheeted rank Q) (hM : IsMiddle rank M) :
    IsLaneValue lab hθ rank ((Q.1.tensor Q.2).tensor M) (M.tensor (Q.2.tensor Q.1))
      (headLanes (sheetObj lab Q) (labelObj lab M)) :=
  (isLaneValue_half hθ hQ hM).comp
    ((isLaneValue_braidingInv hθ Q.1 Q.2 fun x hx y hy => by
      linarith [hQ.1 x hx, hQ.2 y hy]).whiskerLeft M)

end Lanes

variable {M : Type w} {α : Type t} {pt : α → M × Bool} {σ : α → α} (S : M → C) {rank : α → ℝ}
  (ev : ∀ p, pointColour S p ⊗ pointColour S (opposite p) ⟶ 𝟙_ C)
  (hσ : ∀ a, pt (σ a) = opposite (pt a)) (hinv : Function.Involutive σ)

/-- The row above the lanes at a mirrored vertex: the points of every corner next to their
partners, each leg read at the head of its edge, the root last. -/
abbrev mirrorContentRow (pt : α → M × Bool) (σ : α → α)
    (Z A B : FreeMonoidalCategory α × FreeMonoidalCategory α) (a b c : FreeMonoidalCategory α)
    (w₀ w₁ w₂ : List α) : FreeMonoidalCategory α :=
  ((listTree (rimWord pt σ w₀)).tensor ((a.tensor (A.2.tensor A.1)).tensor
    ((listTree (rimWord pt σ w₁)).tensor ((b.tensor (B.2.tensor B.1)).tensor
      (listTree (rimWord pt σ w₂)))))).tensor ((Z.1.tensor Z.2).tensor c)

/-- The row that is left by the caps at a mirrored vertex. -/
abbrev mirrorOutRow (Z A B : FreeMonoidalCategory α × FreeMonoidalCategory α)
    (a b c : FreeMonoidalCategory α) : FreeMonoidalCategory α :=
  (a.tensor (A.2.tensor A.1)).tensor
    ((b.tensor (B.2.tensor B.1)).tensor ((Z.1.tensor Z.2).tensor c))

variable {Z A B : FreeMonoidalCategory α × FreeMonoidalCategory α}
  {a b c : FreeMonoidalCategory α} {w₀ w₁ w₂ : List α}

/-- The lanes of a mirrored vertex, its body, and the lanes of its two heads. -/
abbrev mirrorValue (Z A B : FreeMonoidalCategory α × FreeMonoidalCategory α)
    (a b c : FreeMonoidalCategory α) (w₀ w₁ w₂ : List α) :
    labelObj (pointLabel S pt) ((((restPair σ A B w₀ w₁ w₂).1.tensor Z.1).tensor
        ((restPair σ A B w₀ w₁ w₂).2.tensor Z.2)).tensor ((a.tensor b).tensor c)) ⟶
      labelObj (pointLabel S pt) (mirrorOutRow Z A B a b c) :=
  passFirst (sheetObj (pointLabel S pt) (restPair σ A B w₀ w₁ w₂))
      (sheetObj (pointLabel S pt) Z) (labelObj (pointLabel S pt) (a.tensor b))
      (labelObj (pointLabel S pt) c) ≫
    bodyValue S ev hσ A B a b w₀ w₁ w₂ ▷ _ ≫ (α_ _ _ _).hom ≫
      (headLanes (sheetObj (pointLabel S pt) A) (labelObj (pointLabel S pt) a) ⊗ₘ
        (headLanes (sheetObj (pointLabel S pt) B) (labelObj (pointLabel S pt) b) ⊗ₘ 𝟙 _))

include hinv in
/-- **The mirrored vertex with the root last** is a value of layered lanes followed by a row of
caps of neighbours in the corners. -/
theorem exists_passFirst_vertexBody_eq (hZ : IsSheeted rank Z) (hA : IsSheeted rank A)
    (hB : IsSheeted rank B) (ha : IsMiddle rank a) (hb : IsMiddle rank b)
    (h₀ : ∀ x ∈ w₀, rank x < 0 ∧ 1 < rank (σ x)) (h₁ : ∀ x ∈ w₁, rank x < 0 ∧ 1 < rank (σ x))
    (h₂ : ∀ x ∈ w₂, rank x < 0 ∧ 1 < rank (σ x)) :
    ∃ F κ, IsLaneValue (pointLabel S pt) hθ rank
        ((((restPair σ A B w₀ w₁ w₂).1.tensor Z.1).tensor
          ((restPair σ A B w₀ w₁ w₂).2.tensor Z.2)).tensor ((a.tensor b).tensor c))
        (mirrorContentRow pt σ Z A B a b c w₀ w₁ w₂) F ∧
      IsCapValue (pt := pointLabel S pt) σ (capEval ev hσ)
        (mirrorContentRow pt σ Z A B a b c w₀ w₁ w₂) (mirrorOutRow Z A B a b c) κ ∧
      mirrorValue S ev hσ Z A B a b c w₀ w₁ w₂ = F ≫ κ := by
  obtain ⟨f, g₀, g₁, g₂, hf, hg₀, hg₁, hg₂, e⟩ := exists_vertexBody_eq hθ S ev hσ hinv
    (A₁ := A) (B₁ := B) (a := a) (b := b) h₀ h₁ h₂ hA hB ha hb
  have hK : ∀ w : List α, (∀ x ∈ w, rank x < 0 ∧ 1 < rank (σ x)) →
      IsSheeted rank (cornerPair σ w) :=
    fun w h => ⟨fun x hx => (h x (labels_listTree w ▸ hx)).1, fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (labels_listTree (w.map σ) ▸ hx)
      exact (h y hy).2⟩
  have hab : IsMiddle rank (a.tensor b) := fun x hx =>
    (List.mem_append.1 hx).elim (ha x) (hb x)
  have hQ : IsSheeted rank (restPair σ A B w₀ w₁ w₂) :=
    (hK w₀ h₀).tensor (hA.tensor ((hK w₁ h₁).tensor (hB.tensor (hK w₂ h₂))))
  have c₀ : IsCapValue (pt := pointLabel S pt) σ (capEval ev hσ) (listTree (rimWord pt σ w₀))
      .unit (rowCap S g₀) := isCapValue_of_listTree hg₀
  have c₁ : IsCapValue (pt := pointLabel S pt) σ (capEval ev hσ) (listTree (rimWord pt σ w₁))
      .unit (rowCap S g₁) := isCapValue_of_listTree hg₁
  have c₂ : IsCapValue (pt := pointLabel S pt) σ (capEval ev hσ) (listTree (rimWord pt σ w₂))
      .unit (rowCap S g₂) := isCapValue_of_listTree hg₂
  let row := labelRow (pointLabel S pt)
  let Am := a.tensor (A.2.tensor A.1)
  let Bm := b.tensor (B.2.tensor B.1)
  let E := (Z.1.tensor Z.2).tensor c
  have inner := ((c₁.tensor ((c₂.whiskerLeft Bm).comp_rowMap (X' := Bm) (List.append_nil _)
      (ρ_ (row Bm)).hom)).comp_rowMap (X' := Bm) rfl (λ_ (row Bm)).hom).whiskerLeft Am
  have hG := (((c₀.tensor inner).comp_rowMap (X' := Am.tensor Bm) rfl
      (λ_ (row (Am.tensor Bm))).hom).whiskerRight E).comp_rowMap (X' := Am.tensor (Bm.tensor E))
        (List.append_assoc _ _ _) (α_ (row Am) (row Bm) (row E)).hom
  have hheads := ((isLaneValue_headLanes hθ (lab := pointLabel S pt) hA ha).tensor
    (((isLaneValue_associatorInv hθ (B.1.tensor B.2) b (listTree (rimWord pt σ w₂))).comp
      ((isLaneValue_headLanes hθ hB hb).whiskerRight (listTree (rimWord pt σ w₂)))).whiskerLeft
        (listTree (rimWord pt σ w₁)))).whiskerLeft (listTree (rimWord pt σ w₀))
  refine ⟨_, _, (isLaneValue_passFirst hθ hQ hZ hab c).comp
    ((hf.comp hheads).whiskerRight ((Z.1.tensor Z.2).tensor c)), hG, ?_⟩
  dsimp only [mirrorValue, bodyValue]
  rw [e]
  have key : ∀ {U N E P₀ P₁ P₂ A' B' b' Am Bm : C} (u : U ⟶ N ⊗ E)
      (f : N ⟶ P₀ ⊗ (A' ⊗ (P₁ ⊗ (B' ⊗ (b' ⊗ P₂))))) (k₀ : P₀ ⟶ 𝟙_ C) (k₁ : P₁ ⟶ 𝟙_ C)
      (k₂ : P₂ ⟶ 𝟙_ C) (hA : A' ⟶ Am) (hB : B' ⊗ b' ⟶ Bm),
      u ≫ (f ≫ k₀ ▷ _ ≫ (λ_ _).hom ≫ A' ◁ (k₁ ▷ _ ≫ (λ_ _).hom ≫
          B' ◁ (b' ◁ k₂ ≫ (ρ_ b').hom))) ▷ E ≫ (α_ A' (B' ⊗ b') E).hom ≫
            (hA ⊗ₘ (hB ⊗ₘ 𝟙 E)) =
        (u ≫ (f ≫ P₀ ◁ (hA ⊗ₘ P₁ ◁ ((α_ B' b' P₂).inv ≫ hB ▷ P₂))) ▷ E) ≫
          ((k₀ ⊗ₘ Am ◁ ((k₁ ⊗ₘ (Bm ◁ k₂ ≫ (ρ_ Bm).hom)) ≫ (λ_ Bm).hom)) ≫ (λ_ _).hom) ▷ E ≫
            (α_ Am Bm E).hom := by
    intros U N E P₀ P₁ P₂ A' B' b' Am Bm u f k₀ k₁ k₂ hA hB
    have step : ∀ {P X W : C} (k : P ⟶ 𝟙_ C) (h : X ⟶ W),
        k ▷ X ≫ (λ_ X).hom ≫ h = (k ⊗ₘ h) ≫ (λ_ W).hom := fun k h => by
      rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality]
    have hl : ∀ {P X W Y : C} (k : P ⟶ 𝟙_ C) (h : X ⟶ W) (j : W ⟶ Y),
        ((k ⊗ₘ h) ≫ (λ_ W).hom) ≫ j = (k ⊗ₘ (h ≫ j)) ≫ (λ_ Y).hom := fun k h j => by
      rw [← step k (h ≫ j), Category.assoc, MonoidalCategory.tensorHom_def, Category.assoc,
        leftUnitor_naturality_assoc]
    have hlast : B' ◁ (b' ◁ k₂ ≫ (ρ_ b').hom) ≫ hB =
        ((α_ B' b' P₂).inv ≫ hB ▷ P₂) ≫ Bm ◁ k₂ ≫ (ρ_ Bm).hom := by
      rw [Category.assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
      monoidal
    have hbody : (k₀ ▷ _ ≫ (λ_ _).hom ≫ A' ◁ (k₁ ▷ _ ≫ (λ_ _).hom ≫
        B' ◁ (b' ◁ k₂ ≫ (ρ_ b').hom))) ≫ (hA ⊗ₘ hB) =
          P₀ ◁ (hA ⊗ₘ P₁ ◁ ((α_ B' b' P₂).inv ≫ hB ▷ P₂)) ≫
            ((k₀ ⊗ₘ Am ◁ ((k₁ ⊗ₘ (Bm ◁ k₂ ≫ (ρ_ Bm).hom)) ≫ (λ_ Bm).hom)) ≫ (λ_ _).hom) := by
      rw [step, step, hl]
      simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
      rw [hl]
      simp only [← id_tensorHom, Category.assoc] at hlast ⊢
      rw [hlast]
    rw [← associator_naturality, tensorHom_id, ← comp_whiskerRight_assoc, Category.assoc f,
      hbody]
    simp only [comp_whiskerRight, Category.assoc]
  exact key _ f _ _ _ _ _

end LatticeConjectures.Skein
