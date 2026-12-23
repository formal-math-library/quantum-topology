import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy.Associahedron

/-!
# Two more faces of the associahedron over an object

Each edge of an associahedron of 2-cells has a triangle over an object `t`. If eight of its nine
faces respect these triangles, then so does the ninth. Here the ninth face is one of the two
pentagons at the end of an edge out of the first vertex.

## Main results

* `Checks.MonoidalBicategory.Pasting.respects_second`: for the pentagonator at `A, B, C ⊗ D, E`.
* `Checks.MonoidalBicategory.Pasting.respects_last`: for the pentagonator at `A, B, C, D ⊗ E`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Checks.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] {t : B}
  {v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ v₁₀ v₁₁ v₁₂ v₁₃ v₁₄ : B}
  {e₁ : v₁ ⟶ v₂} {e₂ : v₂ ⟶ v₃} {e₃ : v₃ ⟶ v₄} {e₄ : v₄ ⟶ v₁₀} {e₅ : v₁₀ ⟶ v₁₁} {e₆ : v₁₁ ⟶ v₁₂}
  {e₇ : v₁ ⟶ v₅} {e₈ : v₅ ⟶ v₄} {e₉ : v₅ ⟶ v₁₃} {e₁₀ : v₁₃ ⟶ v₁₁} {e₁₁ : v₁₃ ⟶ v₁₄}
  {e₁₂ : v₁₄ ⟶ v₁₂} {e₁₃ : v₁ ⟶ v₆} {e₁₄ : v₆ ⟶ v₁₄} {e₁₅ : v₃ ⟶ v₉} {e₁₆ : v₉ ⟶ v₁₀}
  {e₁₇ : v₉ ⟶ v₈} {e₁₈ : v₈ ⟶ v₁₂} {e₁₉ : v₂ ⟶ v₇} {e₂₀ : v₇ ⟶ v₈} {e₂₁ : v₆ ⟶ v₇}
  {p₁ : v₁ ⟶ t} {p₂ : v₂ ⟶ t} {p₃ : v₃ ⟶ t} {p₄ : v₄ ⟶ t} {p₅ : v₅ ⟶ t} {p₆ : v₆ ⟶ t}
  {p₇ : v₇ ⟶ t} {p₈ : v₈ ⟶ t} {p₉ : v₉ ⟶ t} {p₁₀ : v₁₀ ⟶ t} {p₁₁ : v₁₁ ⟶ t} {p₁₂ : v₁₂ ⟶ t}
  {p₁₃ : v₁₃ ⟶ t} {p₁₄ : v₁₄ ⟶ t}
  {φ₁ : e₁ ≫ p₂ ≅ p₁} {φ₂ : e₂ ≫ p₃ ≅ p₂} {φ₃ : e₃ ≫ p₄ ≅ p₃} {φ₄ : e₄ ≫ p₁₀ ≅ p₄}
  {φ₅ : e₅ ≫ p₁₁ ≅ p₁₀} {φ₆ : e₆ ≫ p₁₂ ≅ p₁₁} {φ₇ : e₇ ≫ p₅ ≅ p₁} {φ₈ : e₈ ≫ p₄ ≅ p₅}
  {φ₉ : e₉ ≫ p₁₃ ≅ p₅} {φ₁₀ : e₁₀ ≫ p₁₁ ≅ p₁₃} {φ₁₁ : e₁₁ ≫ p₁₄ ≅ p₁₃} {φ₁₂ : e₁₂ ≫ p₁₂ ≅ p₁₄}
  {φ₁₃ : e₁₃ ≫ p₆ ≅ p₁} {φ₁₄ : e₁₄ ≫ p₁₄ ≅ p₆} {φ₁₅ : e₁₅ ≫ p₉ ≅ p₃} {φ₁₆ : e₁₆ ≫ p₁₀ ≅ p₉}
  {φ₁₇ : e₁₇ ≫ p₈ ≅ p₉} {φ₁₈ : e₁₈ ≫ p₁₂ ≅ p₈} {φ₁₉ : e₁₉ ≫ p₇ ≅ p₂} {φ₂₀ : e₂₀ ≫ p₈ ≅ p₇}
  {φ₂₁ : e₂₁ ≫ p₇ ≅ p₆}
  {F₁ : e₁ ≫ e₂ ≫ e₃ ≅ e₇ ≫ e₈} {F₂ : e₈ ≫ e₄ ≫ e₅ ≅ e₉ ≫ e₁₀} {S₃ : e₁₀ ≫ e₆ ≅ e₁₁ ≫ e₁₂}
  {F₃ : e₇ ≫ e₉ ≫ e₁₁ ≅ e₁₃ ≫ e₁₄} {S₁ : e₃ ≫ e₄ ≅ e₁₅ ≫ e₁₆} {F₅ : e₁₆ ≫ e₅ ≫ e₆ ≅ e₁₇ ≫ e₁₈}
  {F₄ : e₂ ≫ e₁₅ ≫ e₁₇ ≅ e₁₉ ≫ e₂₀} {S₂ : e₁ ≫ e₁₉ ≅ e₁₃ ≫ e₂₁} {F₆ : e₂₁ ≫ e₂₀ ≫ e₁₈ ≅ e₁₄ ≫ e₁₂}

/-- If all faces but `F₂` respect the triangles, then so does `F₂`, provided that whiskering with
the edge to its first vertex is injective. -/
theorem Pasting.respects_second (h : Pasting F₁ F₂ S₃ F₃ S₁ F₅ F₄ S₂ F₆)
    (he : ∀ {x y : v₅ ⟶ t} (θ θ' : x ⟶ y), e₇ ◁ θ = e₇ ◁ θ' → θ = θ')
    (hF₁ : Respects (triComp φ₁ (triComp φ₂ φ₃)) (triComp φ₇ φ₈) F₁.hom)
    (hS₃ : Respects (triComp φ₁₀ φ₆) (triComp φ₁₁ φ₁₂) S₃.hom)
    (hF₃ : Respects (triComp φ₇ (triComp φ₉ φ₁₁)) (triComp φ₁₃ φ₁₄) F₃.hom)
    (hS₁ : Respects (triComp φ₃ φ₄) (triComp φ₁₅ φ₁₆) S₁.hom)
    (hF₅ : Respects (triComp φ₁₆ (triComp φ₅ φ₆)) (triComp φ₁₇ φ₁₈) F₅.hom)
    (hF₄ : Respects (triComp φ₂ (triComp φ₁₅ φ₁₇)) (triComp φ₁₉ φ₂₀) F₄.hom)
    (hS₂ : Respects (triComp φ₁ φ₁₉) (triComp φ₁₃ φ₂₁) S₂.hom)
    (hF₆ : Respects (triComp φ₂₁ (triComp φ₂₀ φ₁₈)) (triComp φ₁₄ φ₁₂) F₆.hom) :
    Respects (triComp φ₈ (triComp φ₄ φ₅)) (triComp φ₉ φ₁₀) F₂.hom := by
  have hr := (Respects.refl (triComp (triComp φ₁ (triComp φ₂ φ₃)) (triComp φ₄ (triComp φ₅ φ₆)))).seq
    (((hS₁.whiskerRight (triComp φ₅ φ₆)).whiskerLeft (triComp φ₁ φ₂)).seq
      ((hF₅.whiskerLeft (triComp φ₁ (triComp φ₂ φ₁₅))).seq
        (((hF₄.whiskerRight φ₁₈).whiskerLeft φ₁).seq
          ((hS₂.whiskerRight (triComp φ₂₀ φ₁₈)).seq
            ((hF₆.whiskerLeft φ₁₃).seq (Respects.refl (triComp (triComp φ₁₃ φ₁₄) φ₁₂))
              ?_) ?_) ?_) ?_) ?_) ?_
  rotate_left
  iterate 6
    simp only [Respects, triComp, Iso.trans_hom, whiskerLeftIso_hom]
    bicategory
  rw [← h] at hr
  have hl := Respects.of_seq_left (hF₁.whiskerRight (triComp φ₄ (triComp φ₅ φ₆)))
    (χ := triComp φ₇ (triComp (triComp φ₈ (triComp φ₄ φ₅)) φ₆)) ?_ hr
  · refine (Respects.whiskerLeft_cancel φ₇ he (Respects.of_seq_right
      (((hS₃.whiskerLeft φ₉).whiskerLeft φ₇).seq (hF₃.whiskerRight φ₁₂) ?_) ?_
        hl)).whiskerRight_cancel φ₆
    all_goals
      simp only [Respects, triComp, Iso.trans_hom, whiskerLeftIso_hom]
      bicategory
  · simp only [Respects, triComp, Iso.trans_hom, whiskerLeftIso_hom]
    bicategory

/-- If all faces but `F₆` respect the triangles, then so does `F₆`, provided that whiskering with
the edge to its first vertex is injective. -/
theorem Pasting.respects_last (h : Pasting F₁ F₂ S₃ F₃ S₁ F₅ F₄ S₂ F₆)
    (he : ∀ {x y : v₆ ⟶ t} (θ θ' : x ⟶ y), e₁₃ ◁ θ = e₁₃ ◁ θ' → θ = θ')
    (hF₁ : Respects (triComp φ₁ (triComp φ₂ φ₃)) (triComp φ₇ φ₈) F₁.hom)
    (hF₂ : Respects (triComp φ₈ (triComp φ₄ φ₅)) (triComp φ₉ φ₁₀) F₂.hom)
    (hS₃ : Respects (triComp φ₁₀ φ₆) (triComp φ₁₁ φ₁₂) S₃.hom)
    (hF₃ : Respects (triComp φ₇ (triComp φ₉ φ₁₁)) (triComp φ₁₃ φ₁₄) F₃.hom)
    (hS₁ : Respects (triComp φ₃ φ₄) (triComp φ₁₅ φ₁₆) S₁.hom)
    (hF₅ : Respects (triComp φ₁₆ (triComp φ₅ φ₆)) (triComp φ₁₇ φ₁₈) F₅.hom)
    (hF₄ : Respects (triComp φ₂ (triComp φ₁₅ φ₁₇)) (triComp φ₁₉ φ₂₀) F₄.hom)
    (hS₂ : Respects (triComp φ₁ φ₁₉) (triComp φ₁₃ φ₂₁) S₂.hom) :
    Respects (triComp φ₂₁ (triComp φ₂₀ φ₁₈)) (triComp φ₁₄ φ₁₂) F₆.hom := by
  have hl := (hF₁.whiskerRight (triComp φ₄ (triComp φ₅ φ₆))).seq
    (((hF₂.whiskerRight φ₆).whiskerLeft φ₇).seq
      (((hS₃.whiskerLeft φ₉).whiskerLeft φ₇).seq (hF₃.whiskerRight φ₁₂) ?_) ?_) ?_
  rotate_left
  iterate 3
    simp only [Respects, triComp, Iso.trans_hom, whiskerLeftIso_hom]
    bicategory
  rw [h] at hl
  refine Respects.whiskerLeft_cancel φ₁₃ he (Respects.of_seq_right (Respects.refl
    (triComp (triComp φ₁₃ φ₁₄) φ₁₂)) ?_ (Respects.of_seq_left
      ((hS₂.whiskerRight (triComp φ₂₀ φ₁₈))) ?_ (Respects.of_seq_left
        ((hF₄.whiskerRight φ₁₈).whiskerLeft φ₁) ?_ (Respects.of_seq_left
          (hF₅.whiskerLeft (triComp φ₁ (triComp φ₂ φ₁₅))) ?_ (Respects.of_seq_left
            ((hS₁.whiskerRight (triComp φ₅ φ₆)).whiskerLeft (triComp φ₁ φ₂)) ?_
              (Respects.of_seq_left (Respects.refl _) ?_ hl))))))
  all_goals
    simp only [Respects, triComp, Iso.trans_hom, whiskerLeftIso_hom]
    bicategory

end Checks.MonoidalBicategory
