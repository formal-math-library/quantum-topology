/-
Evaluations of 1-morphisms are evaluations of exact pairings of the homotopy category.
-/
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Exact
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualityTransport
import Canon.Lemmas.Links2.Proofs.SerreTwist.Snake

/-!
# Evaluations are evaluations of exact pairings

In a symmetric monoidal complete twofold Segal space a 1-morphism out of a pair of objects, joined
to an evaluation with two invertible zigzags, is read in the symmetric monoidal homotopy category
as the evaluation of an exact pairing of the two objects, and conversely.

## Main results

* `Published2.Links.SerreTwist.isEvaluation_iff`
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismProgram.Noncompact CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne (hoLabels firstTensor lastTensor)

noncomputable section

namespace Published2.Links.SerreTwist

section Algebra

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {X Y X' Y' Z : D}

/-- The left snake of an exact pairing moved along isomorphisms is invertible. -/
theorem isIso_leftSnake (p : ExactPairing X Y) (i : Y ≅ Y') (j : X ≅ Z) (k : X ≅ X')
    (s : 𝟙_ D ≅ 𝟙_ D) :
    IsIso (leftSnake (p.coevaluation' ≫ (k.hom ⊗ₘ i.hom))
      ((i.inv ⊗ₘ j.inv) ≫ p.evaluation' ≫ s.hom)) := by
  have h₀ : (k.hom ⊗ₘ i.hom) ▷ Z ≫ (α_ X' Y' Z).hom ≫ X' ◁ (i.inv ⊗ₘ j.inv) =
      (X ⊗ Y) ◁ j.inv ≫ (α_ X Y X).hom ≫ k.hom ▷ (Y ⊗ X) := by
    simp only [← tensorHom_id, ← id_tensorHom, ← id_tensorHom_id X Y, associator_naturality_assoc,
      tensorHom_comp_tensorHom, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  have e : leftSnake (p.coevaluation' ≫ (k.hom ⊗ₘ i.hom))
      ((i.inv ⊗ₘ j.inv) ≫ p.evaluation' ≫ s.hom) =
      j.inv ≫ (ρ_ X).inv ≫ X ◁ s.hom ≫ (ρ_ X).hom ≫ k.hom := by
    simp only [leftSnake, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      reassoc_of% h₀]
    rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      reassoc_of% p.evaluation_coevaluation']
    simp
  rw [e]
  infer_instance

/-- The right snake of an exact pairing moved along isomorphisms is invertible. -/
theorem isIso_rightSnake (p : ExactPairing X Y) (i : Y ≅ Y') (j : X ≅ X') (k : Y ≅ Z)
    (s : 𝟙_ D ≅ 𝟙_ D) :
    IsIso (rightSnake (p.coevaluation' ≫ (j.hom ⊗ₘ k.hom))
      ((i.inv ⊗ₘ j.inv) ≫ p.evaluation' ≫ s.hom)) := by
  have h₀ : Y' ◁ (j.hom ⊗ₘ k.hom) ≫ (α_ Y' X' Z).inv ≫ (i.inv ⊗ₘ j.inv) ▷ Z =
      i.inv ▷ (X ⊗ Y) ≫ (α_ Y X Y).inv ≫ (Y ⊗ X) ◁ k.hom := by
    simp only [← tensorHom_id, ← id_tensorHom, ← id_tensorHom_id X Y,
      associator_inv_naturality_assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id, Category.comp_id,
      Category.id_comp]
  have e : rightSnake (p.coevaluation' ≫ (j.hom ⊗ₘ k.hom))
      ((i.inv ⊗ₘ j.inv) ≫ p.evaluation' ≫ s.hom) =
      i.inv ≫ (λ_ Y).inv ≫ s.hom ▷ Y ≫ (λ_ Y).hom ≫ k.hom := by
    simp only [rightSnake, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      reassoc_of% h₀]
    rw [whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
      reassoc_of% p.coevaluation_evaluation']
    simp
  rw [e]
  infer_instance

/-- A left snake without the unitors is invertible when the snake is. -/
theorem isIso_of_leftSnake {c : 𝟙_ D ⟶ X ⊗ Y} {e : Y ⊗ Z ⟶ 𝟙_ D} (h : IsIso (leftSnake c e)) :
    IsIso (c ▷ Z ≫ (α_ X Y Z).hom ≫ X ◁ e) := by
  rw [show c ▷ Z ≫ (α_ X Y Z).hom ≫ X ◁ e = (λ_ Z).hom ≫ leftSnake c e ≫ (ρ_ X).inv by
    simp [leftSnake]]
  infer_instance

/-- A right snake without the unitors is invertible when the snake is. -/
theorem isIso_of_rightSnake {c : 𝟙_ D ⟶ Y ⊗ Z} {e : X ⊗ Y ⟶ 𝟙_ D} (h : IsIso (rightSnake c e)) :
    IsIso (X ◁ c ≫ (α_ X Y Z).inv ≫ e ▷ Z) := by
  rw [show X ◁ c ≫ (α_ X Y Z).inv ≫ e ▷ Z = (ρ_ X).hom ≫ rightSnake c e ≫ (λ_ Z).inv by
    simp [rightSnake]]
  infer_instance

end Algebra

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  [MonoidalCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
  [SymmetricCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
  {h : InducedComparisons (C ⋙ truncation 1 1)} {y x m u y₁ x₁ m₁ u₁ : LabelBicat hC oneLabel}
  {Y X M U Y₁ X₁ M₁ U₁ : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))}

/-- A pairing joined to another by invertible 1-morphisms, read in the homotopy category. -/
theorem exists_iso_of_joined {w : TensorObj hC y x m} {w₁ : TensorObj hC y₁ x₁ m₁}
    {τ : Y ⊗ X ≅ M} {τ₁ : Y₁ ⊗ X₁ ≅ M₁} (hw : IsComparison h w τ) (hw₁ : IsComparison h w₁ τ₁)
    {fy : y₁ ⟶ y} {fx : x₁ ⟶ x} {ju : u ⟶ u₁} (hy : IsInvertible fy) (hx : IsInvertible fx)
    (hj : IsInvertible ju) {ev : m ⟶ u} {e : m₁ ⟶ u₁} {κ : M ⟶ U} {ε : M₁ ⟶ U₁}
    (hκ : Reads₁ ev κ) (hε : Reads₁ e ε)
    (i : e ≅ (TensorObj.tensor w₁ w).obj (fy, fx) ≫ ev ≫ ju) :
    ∃ (a : Y ≅ Y₁) (b : X ≅ X₁) (c : U ≅ U₁),
      τ₁.hom ≫ ε = (a.inv ⊗ₘ b.inv) ≫ τ.hom ≫ κ ≫ c.hom := by
  obtain ⟨φy, hφy⟩ := exists_morphism₁ fy hw₁.marks.1 hw.marks.1
  obtain ⟨φx, hφx⟩ := exists_morphism₁ fx hw₁.marks.2.1
    hw.marks.2.1
  obtain ⟨φj, hφj⟩ := exists_morphism₁ ju hκ.tgt_eq hε.tgt_eq
  have := hφy.isInvertible_iff.1 hy
  have := hφx.isInvertible_iff.1 hx
  have := hφj.isInvertible_iff.1 hj
  have key := (hε.eq_iff ((hw₁.reads_tensor hw hφy hφx).comp (hκ.comp hφj))).2 ⟨i⟩
  refine ⟨(asIso φy).symm, (asIso φx).symm, asIso φj, ?_⟩
  rw [key]
  simp

section Images

omit [MonoidalCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
  [SymmetricCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]

variable {W : LabelBicat hC sixLabel} {V : hoCat ((C ⋙ truncation 1 1).obj (6 : ℕ))}
  (hV : W.mark = cellPoint (X := C.obj (6 : ℕ)) V.as) {v v' : Fin 6 → Fin 2}

include hV

/-- The image of a point over six labels, read at three of them. -/
theorem mark_img (f : sixLabel ⟶ threeLabel) (g : threeLabel ⟶ oneLabel)
    (e : f ≫ g = SegalGamma.ofFun v := by exact SegalGamma.hom_ext (by decide)) :
    (img W v).mark = cellPoint (X := C.obj (1 : ℕ)) ((hoLabels (C ⋙ truncation 1 1) g).obj
      ((hoLabels (C ⋙ truncation 1 1) f).obj V)).as :=
  (congrArg (fun a : LabelBicat hC oneLabel => a.mark) (img_comp W e)).symm.trans
    (mark_labelMap g (mark_labelMap f hV))

/-- A 1-morphism between images of a point over six labels, read at three of them. -/
theorem exists_reads_img (F : img W v ⟶ img W v') (f : sixLabel ⟶ threeLabel)
    (g g' : threeLabel ⟶ oneLabel)
    (e : f ≫ g = SegalGamma.ofFun v := by exact SegalGamma.hom_ext (by decide))
    (e' : f ≫ g' = SegalGamma.ofFun v' := by exact SegalGamma.hom_ext (by decide)) :
    ∃ φ : (hoLabels (C ⋙ truncation 1 1) g).obj ((hoLabels (C ⋙ truncation 1 1) f).obj V) ⟶
      (hoLabels (C ⋙ truncation 1 1) g').obj ((hoLabels (C ⋙ truncation 1 1) f).obj V),
      Reads₁ F φ :=
  exists_morphism F (mark_img hV f g e) (mark_img hV f g' e')

end Images

/-- The components of the first zigzag of six labels. -/
abbrev leftThree : sixLabel ⟶ threeLabel := SegalGamma.ofFun ![0, 0, 1, 2, 3, 0]

/-- The components of the second zigzag of six labels. -/
abbrev rightThree : sixLabel ⟶ threeLabel := SegalGamma.ofFun ![0, 0, 0, 1, 2, 3]

/-- **Evaluations are evaluations of exact pairings.** -/
theorem exists_exactPairing_of_isEvaluation {w : TensorObj hC y x m} {τ : Y ⊗ X ≅ M}
    (hw : IsComparison h w τ) {ev : m ⟶ u} {κ : M ⟶ U} (hκ : Reads₁ ev κ) (υ : 𝟙_ _ ≅ U)
    (he : IsEvaluation w ev) :
    ∃ p : ExactPairing X Y, p.evaluation' = τ.hom ≫ κ ≫ υ.inv := by
  obtain ⟨W, d, fy, fx, ju, hl, hr, hy, hx, hj, ⟨i⟩⟩ := he
  obtain ⟨V, hV⟩ : ∃ V : hoCat ((C ⋙ truncation 1 1).obj (6 : ℕ)),
      W.mark = cellPoint (X := C.obj (6 : ℕ)) V.as :=
    ⟨hoCat.mk (readPoint (X := C.obj (6 : ℕ)) W.mark), (cellPoint_readPoint W.mark).symm⟩
  -- the first zigzag
  have h₁ := mark_labelMap leftThree hV
  obtain ⟨ℓ₁, hℓ₁⟩ := exists_reads_img hV d.coev leftThree (SegalGamma.ofFun ![0, 0, 0])
    (SegalGamma.ofFun ![1, 1, 0])
  obtain ⟨ε₁, hε₁⟩ := exists_reads_img hV d.ev leftThree (SegalGamma.ofFun ![0, 1, 1])
    (SegalGamma.ofFun ![0, 0, 0])
  have s₁ := (reads_leftSnake h h₁ (uz := pairUX' W) (wl := pairXYWithX' W)
    (wr := pairXWithYX' W) (ux := pairXU W) (img_comp W) (img_comp W) (img_comp W) (img_comp W)
    hℓ₁ hε₁).isInvertible_iff.1 hl
  have c₁ : IsComparison h (pairYX' W) (lastTensor h _) :=
    isComparison_tensorIsoAt h₁ (SegalGamma.ofFun ![0, 1, 2]) _ _ _ (img_comp W)
  obtain ⟨a₁, b₁, k₁, e₁⟩ := exists_iso_of_joined hw c₁ hy hx hj hκ hε₁ i
  -- the second zigzag
  have h₂ := mark_labelMap rightThree hV
  obtain ⟨ℓ₂, hℓ₂⟩ := exists_reads_img hV d.coev' rightThree (SegalGamma.ofFun ![0, 0, 0])
    (SegalGamma.ofFun ![0, 1, 1])
  obtain ⟨ε₂, hε₂⟩ := exists_reads_img hV d.ev rightThree (SegalGamma.ofFun ![1, 1, 0])
    (SegalGamma.ofFun ![0, 0, 0])
  have s₂ := (reads_rightSnake h h₂ (uz := pairUY' W) (wl := pairYX'WithY' W)
    (wr := pairYWithX'Y' W) (ux := pairYU W) (img_comp W) (img_comp W) (img_comp W) (img_comp W)
    hℓ₂ hε₂).isInvertible_iff.1 hr
  have c₂ : IsComparison h (pairYX' W) (firstTensor h _) :=
    isComparison_tensorIsoAt h₂ (SegalGamma.ofFun ![1, 2, 0]) _ _ _ (img_comp W)
  obtain ⟨a₂, b₂, k₂, e₂⟩ := exists_iso_of_joined hw c₂ hy hx hj hκ hε₂ i
  obtain ⟨c, hc⟩ := CobordismLow.DimensionOne.exists_isIso_snake_right a₁ b₁
    (b₁ ≪≫ @asIso _ _ _ _ _ s₁)
    (υ ≪≫ k₁ ≪≫ (unitAt h _).symm) (Iso.refl _) (τ.hom ≫ κ ≫ υ.inv)
    (by rw [reassoc_of% e₁]; simp) (isIso_of_leftSnake s₁)
  obtain ⟨c', hc'⟩ := CobordismLow.DimensionOne.exists_isIso_snake_left a₂ b₂
    (a₂ ≪≫ @asIso _ _ _ _ _ s₂)
    (υ ≪≫ k₂ ≪≫ (unitAt h _).symm) (Iso.refl _) (τ.hom ≫ κ ≫ υ.inv)
    (by rw [reassoc_of% e₂]; simp) (isIso_of_rightSnake s₂)
  exact CobordismLow.DimensionOne.exists_exactPairing_of_isIso_snakes _ c' c hc' hc

include h in
/-- There is an object over six labels with given components. -/
theorem exists_components₆ (X : Fin 6 → hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) :
    ∃ V : hoCat ((C ⋙ truncation 1 1).obj (6 : ℕ)),
      ∀ (f : sixLabel ⟶ threeLabel) (g : threeLabel ⟶ oneLabel) (j : Fin 6),
        f ≫ g = SegalGamma.segalMorphism 6 j → Nonempty (X j ≅
          (hoLabels (C ⋙ truncation 1 1) g).obj ((hoLabels (C ⋙ truncation 1 1) f).obj V)) := by
  obtain ⟨V, ⟨e⟩⟩ := (h.isSymmetricMonoidal.isEquivalence_hoSegalFunctor 6).essSurj.mem_essImage X
  exact ⟨V, fun f g j hj => ⟨(Pi.isoApp e j).symm ≪≫ eqToIso (hoCat_map_obj_comp V hj)⟩⟩

/-- **Evaluations of exact pairings are evaluations.** -/
theorem isEvaluation_of_exactPairing {w : TensorObj hC y x m} {τ : Y ⊗ X ≅ M}
    (hw : IsComparison h w τ) {ev : m ⟶ u} {κ : M ⟶ U} (hκ : Reads₁ ev κ) (υ : 𝟙_ _ ≅ U)
    (p : ExactPairing X Y) (hp : p.evaluation' = τ.hom ≫ κ ≫ υ.inv) : IsEvaluation w ev := by
  obtain ⟨V, comp⟩ := exists_components₆ (h := h) ![X, Y, X, Y, X, Y]
  let W : LabelBicat hC sixLabel := ⟨cellPoint (X := C.obj (6 : ℕ)) V.as⟩
  have hV : W.mark = cellPoint (X := C.obj (6 : ℕ)) V.as := rfl
  have h₁ := mark_labelMap leftThree hV
  have h₂ := mark_labelMap rightThree hV
  have c₁ : IsComparison h (pairYX' W) (lastTensor h _) :=
    isComparison_tensorIsoAt h₁ (SegalGamma.ofFun ![0, 1, 2]) _ _ _ (img_comp W)
  have c₂ : IsComparison h (pairYX' W) (firstTensor h _) :=
    isComparison_tensorIsoAt h₂ (SegalGamma.ofFun ![1, 2, 0]) _ _ _ (img_comp W)
  -- the pairing at the point
  obtain ⟨jy⟩ := comp leftThree (SegalGamma.segalMorphism 3 1) 3 (SegalGamma.hom_ext (by decide))
  obtain ⟨jx⟩ := comp leftThree (SegalGamma.segalMorphism 3 2) 4 (SegalGamma.hom_ext (by decide))
  obtain ⟨kx⟩ := comp leftThree (SegalGamma.segalMorphism 3 0) 2 (SegalGamma.hom_ext (by decide))
  obtain ⟨ky⟩ := comp rightThree (SegalGamma.segalMorphism 3 2) 5 (SegalGamma.hom_ext (by decide))
  obtain ⟨fy, hfy⟩ := exists_reads₁ jy.inv (a := imgY W) (b := y)
    c₁.marks.1 hw.marks.1
  obtain ⟨fx, hfx⟩ := exists_reads₁ jx.inv (a := imgX' W) (b := x)
    c₁.marks.2.1 hw.marks.2.1
  obtain ⟨ju, hju⟩ := exists_reads₁ (υ.inv ≫ (unitAt h _).hom)
    (a := u) (b := imgU W) hκ.tgt_eq (mark_img hV leftThree (SegalGamma.ofFun ![0, 0, 0]))
  have iy : IsInvertible fy := hfy.isInvertible_iff.2 inferInstance
  have ix : IsInvertible fx := hfx.isInvertible_iff.2 inferInstance
  have iu : IsInvertible ju := hju.isInvertible_iff.2 inferInstance
  let E := (TensorObj.tensor (pairYX' W) w).obj (fy, fx) ≫ ev ≫ ju
  obtain ⟨ε₁, hε₁⟩ := exists_reads_img hV E leftThree (SegalGamma.ofFun ![0, 1, 1])
    (SegalGamma.ofFun ![0, 0, 0])
  obtain ⟨ε₂, hε₂⟩ := exists_reads_img hV E rightThree (SegalGamma.ofFun ![1, 1, 0])
    (SegalGamma.ofFun ![0, 0, 0])
  obtain ⟨a₁, b₁, k₁, e₁⟩ := exists_iso_of_joined hw c₁ iy ix iu hκ hε₁ (Iso.refl _)
  obtain ⟨a₂, b₂, k₂, e₂⟩ := exists_iso_of_joined hw c₂ iy ix iu hκ hε₂ (Iso.refl _)
  -- the two copairings
  obtain ⟨c, hc⟩ := exists_reads₁
    ((unitAt h _).inv ≫ (p.coevaluation' ≫ (kx.hom ⊗ₘ a₁.hom)) ≫ (firstTensor h _).hom)
    (a := imgU W) (b := img W ![0, 0, 1, 1, 0, 0])
    (mark_img hV leftThree (SegalGamma.ofFun ![0, 0, 0]))
    (mark_img hV leftThree (SegalGamma.ofFun ![1, 1, 0]))
  obtain ⟨c', hc'⟩ := exists_reads₁
    ((unitAt h _).inv ≫ (p.coevaluation' ≫ (b₂.hom ⊗ₘ ky.hom)) ≫ (lastTensor h _).hom)
    (a := imgU W) (b := img W ![0, 0, 0, 0, 1, 1])
    (mark_img hV rightThree (SegalGamma.ofFun ![0, 0, 0]))
    (mark_img hV rightThree (SegalGamma.ofFun ![0, 1, 1]))
  have s₁ := reads_leftSnake h h₁ (uz := pairUX' W) (wl := pairXYWithX' W)
    (wr := pairXWithYX' W) (ux := pairXU W) (img_comp W) (img_comp W) (img_comp W) (img_comp W)
    hc hε₁
  have s₂ := reads_rightSnake h h₂ (uz := pairUY' W) (wl := pairYX'WithY' W)
    (wr := pairYWithX'Y' W) (ux := pairYU W) (img_comp W) (img_comp W) (img_comp W) (img_comp W)
    hc' hε₂
  refine ⟨W, ⟨c, E, c'⟩, fy, fx, ju, s₁.isInvertible_iff.2 ?_, s₂.isInvertible_iff.2 ?_, iy, ix, iu,
    ⟨Iso.refl _⟩⟩
  · have := isIso_leftSnake p a₁ b₁ kx (υ ≪≫ k₁ ≪≫ (unitAt h _).symm)
    simpa [hp, reassoc_of% e₁] using this
  · have := isIso_rightSnake p a₂ b₂ ky (υ ≪≫ k₂ ≪≫ (unitAt h _).symm)
    simpa [hp, reassoc_of% e₂] using this

/-- **Evaluations are the evaluations of exact pairings.** -/
theorem isEvaluation_iff {w : TensorObj hC y x m} {τ : Y ⊗ X ≅ M} (hw : IsComparison h w τ)
    {ev : m ⟶ u} {κ : M ⟶ U} (hκ : Reads₁ ev κ) (υ : 𝟙_ _ ≅ U) :
    IsEvaluation w ev ↔ ∃ p : ExactPairing X Y, p.evaluation' = τ.hom ≫ κ ≫ υ.inv :=
  ⟨exists_exactPairing_of_isEvaluation hw hκ υ,
    fun ⟨p, hp⟩ => isEvaluation_of_exactPairing hw hκ υ p hp⟩

end Published2.Links.SerreTwist
