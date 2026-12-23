import Canon.Lemmas.InfinityCat.RelativeAdjoint.UnitOverBase
import Canon.Lemmas.InfinityCat.SectionEdges

/-!
# Composites of adjunctions over a base

Adjunctions between inner fibrations over an infinity-category compose: the composite of the units
is formed over the base, and an adjunction whose unit lies over the base is one over the base.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main results

* `FurtherTheorems.PerfectTransforms.exists_comp_isOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace FurtherTheorems.PerfectTransforms

open InfinityCat InfinityCat.TwoCells
open SSet.Truncated (HomotopyCategory)

open Bicategory in
/-- The unit of a composite of adjunctions in a strict bicategory. -/
theorem compUnit_eq {B : Type*} [Bicategory B] [Strict B] {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a}
    {f₂ : b ⟶ c} {g₂ : c ⟶ b} (adj₁ : Bicategory.Adjunction f₁ g₁)
    (adj₂ : Bicategory.Adjunction f₂ g₂) :
    (adj₁.comp adj₂).unit = adj₁.unit ≫ eqToHom (by rw [Strict.id_comp]) ≫
      f₁ ◁ adj₂.unit ▷ g₁ ≫ eqToHom (by rw [Strict.assoc, Strict.assoc]) := by
  simp [bicategoricalComp, Strict.associator_eqToIso, Strict.leftUnitor_eqToIso]

attribute [local instance] TwoCells.homCategoryQCat

variable {C D E : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {F' : D ⟶ E} {G' : E ⟶ D}

/-- Adjunctions compose, with any homotopy in the class of the composite of the units as unit. -/
theorem exists_comp_unit (adj : InfinityCat.Adjunction F G) (adj' : InfinityCat.Adjunction F' G')
    {κ : C.obj ⊗ Δ[1] ⟶ C.obj} (κ₀ : ι₀ ≫ κ = 𝟙 C.obj)
    (κ₁ : ι₁ ≫ κ = (F.hom ≫ F'.hom) ≫ G'.hom ≫ G.hom) {σ : C.obj ⊗ Δ[2] ⟶ C.obj}
    (h₂ : (C.obj ◁ stdSimplex.δ 2) ≫ σ = adj.unit)
    (h₀ : (C.obj ◁ stdSimplex.δ 0) ≫ σ = (F.hom ▷ Δ[1]) ≫ adj'.unit ≫ G.hom)
    (h₁ : (C.obj ◁ stdSimplex.δ 1) ≫ σ = κ) :
    ∃ a : InfinityCat.Adjunction (F ≫ F') (G' ≫ G), a.unit = κ := by
  let b : Bicategory.Adjunction F G := {
    unit := twoCell adj.unit adj.ι₀_unit adj.ι₁_unit
    counit := twoCell adj.counit adj.ι₀_counit adj.ι₁_counit
    left_triangle := (leftZigzag_twoCell_iff _ _ _ _ _ _).2 adj.left_triangle
    right_triangle := (rightZigzag_twoCell_iff _ _ _ _ _ _).2 adj.right_triangle }
  let b' : Bicategory.Adjunction F' G' := {
    unit := twoCell adj'.unit adj'.ι₀_unit adj'.ι₁_unit
    counit := twoCell adj'.counit adj'.ι₀_counit adj'.ι₁_counit
    left_triangle := (leftZigzag_twoCell_iff _ _ _ _ _ _).2 adj'.left_triangle
    right_triangle := (rightZigzag_twoCell_iff _ _ _ _ _ _).2 adj'.right_triangle }
  have u₀ : ι₀ ≫ adj'.unit ≫ G.hom = (𝟙 D ≫ G : D ⟶ C).hom := by
    rw [← Category.assoc, adj'.ι₀_unit]
    rfl
  have u₁ : ι₁ ≫ adj'.unit ≫ G.hom = ((F' ≫ G') ≫ G : D ⟶ C).hom := by
    rw [← Category.assoc, adj'.ι₁_unit]
    rfl
  have v₀ : ι₀ ≫ (F.hom ▷ Δ[1]) ≫ adj'.unit ≫ G.hom = (F ≫ 𝟙 D ≫ G : C ⟶ C).hom := by
    rw [ι₀_comp_assoc, u₀]
    rfl
  have v₁ : ι₁ ≫ (F.hom ▷ Δ[1]) ≫ adj'.unit ≫ G.hom = (F ≫ (F' ≫ G') ≫ G : C ⟶ C).hom := by
    rw [ι₁_comp_assoc, u₁]
    rfl
  have key : (b.comp b').unit = twoCell (f := 𝟙 C) (g := (F ≫ F') ≫ G' ≫ G) κ κ₀ κ₁ := by
    refine (compUnit_eq b b').trans ?_
    refine (congrArg (_ ≫ eqToHom _ ≫ · ≫ eqToHom _)
      ((congrArg (Bicategory.whiskerLeft F) (twoCell_whiskerRight adj'.unit adj'.ι₀_unit
        adj'.ι₁_unit G u₀ u₁)).trans (whiskerLeft_twoCell _ u₀ u₁ F v₀ v₁))).trans ?_
    refine (congrArg (_ ≫ eqToHom _ ≫ ·)
      (twoCell_comp_eqToHom _ v₀ v₁ (g' := (F ≫ F') ≫ G' ≫ G) _ v₁)).trans ?_
    refine (congrArg (_ ≫ ·) (eqToHom_comp_twoCell _ v₀ v₁ (f' := F ≫ G) _ v₀)).trans ?_
    exact (twoCell_comp_twoCell_iff _ _ _ _ _ _ _ _ _).2 ⟨σ, h₂, h₀, h₁⟩
  obtain ⟨c, c₀, c₁, hc⟩ := exists_twoCell_eq (b.comp b').counit
  exact ⟨{
    unit := κ
    counit := c
    ι₀_unit := κ₀
    ι₁_unit := κ₁
    ι₀_counit := c₀
    ι₁_counit := c₁
    left_triangle := (leftZigzag_twoCell_iff (F := F ≫ F') (G := G' ≫ G) κ c κ₀ κ₁ c₀ c₁).1
      (by rw [hc, ← key]; exact (b.comp b').left_triangle)
    right_triangle := (rightZigzag_twoCell_iff (F := F ≫ F') (G := G' ≫ G) κ c κ₀ κ₁ c₀ c₁).1
      (by rw [hc, ← key]; exact (b.comp b').right_triangle) }, rfl⟩

/-- **Adjunctions over a base compose.** -/
theorem exists_comp_isOver {B : SSet.{u}} [Quasicategory B] {m : C.obj ⟶ B} {n : D.obj ⟶ B}
    {l : E.obj ⟶ B} [InnerFibration m] [InnerFibration l] {adj : InfinityCat.Adjunction F G}
    {adj' : InfinityCat.Adjunction F' G'} (h : adj.IsOver m n) (h' : adj'.IsOver n l) :
    ∃ a : InfinityCat.Adjunction (F ≫ F') (G' ≫ G), a.IsOver m l := by
  obtain ⟨hF, hG, hη, -, -, -⟩ := id h
  obtain ⟨hF', hG', hη', -, -, -⟩ := id h'
  let x₀ := sectionVertex (π := m) (m := m) (P := fun _ => True) (𝟙 C.obj)
    (Category.id_comp _) trivial
  let x₁ := sectionVertex (π := m) (m := m) (P := fun _ => True) (F.hom ≫ G.hom)
    (by rw [Category.assoc, hG, hF]) trivial
  let x₂ := sectionVertex (π := m) (m := m) (P := fun _ => True)
    ((F.hom ≫ F'.hom) ≫ G'.hom ≫ G.hom)
    (by rw [Category.assoc, Category.assoc, Category.assoc, hG, hG', hF', hF]) trivial
  have hx₀ : (homVertexEquiv C.obj C.obj).symm x₀.1 = 𝟙 C.obj :=
    homVertexEquiv_symm_sectionVertex ..
  have hx₁ : (homVertexEquiv C.obj C.obj).symm x₁.1 = F.hom ≫ G.hom :=
    homVertexEquiv_symm_sectionVertex ..
  have hx₂ : (homVertexEquiv C.obj C.obj).symm x₂.1 = (F.hom ≫ F'.hom) ≫ G'.hom ≫ G.hom :=
    homVertexEquiv_symm_sectionVertex ..
  obtain ⟨n₁, hn₁⟩ := exists_sectionEdge (x := x₀) (y := x₁) adj.unit hη
    (by rw [adj.ι₀_unit, hx₀]) (by rw [adj.ι₁_unit, hx₁])
  obtain ⟨n₂, hn₂⟩ := exists_sectionEdge (x := x₁) (y := x₂)
    ((F.hom ▷ Δ[1]) ≫ adj'.unit ≫ G.hom)
    (by rw [Category.assoc, Category.assoc, hG, hη', whiskerRight_fst_assoc, hF])
    (by rw [ι₀_comp_assoc, reassoc_of% adj'.ι₀_unit, hx₁])
    (by rw [ι₁_comp_assoc, reassoc_of% adj'.ι₁_unit, hx₂]; simp only [Category.assoc])
  let S : SSet.{u} := sectionsWith m m fun _ => True
  have : Quasicategory S := inferInstanceAs (Quasicategory (sectionsWith m m _ : SSet.{u}))
  obtain ⟨κ, hκ⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (V := (truncation 2).obj S) n₁.toTruncated ≫
      HomotopyCategory.homMk n₂.toTruncated)
  obtain ⟨σ, -, h₂, h₀, h₁⟩ := exists_prism hκ.symm
  obtain ⟨a, ha⟩ := exists_comp_unit adj adj' ((ι₀_edgeFamily κ).trans hx₀)
    ((ι₁_edgeFamily κ).trans hx₂) (h₂.trans hn₁) (h₀.trans hn₂) h₁
  have hl : (G' ≫ G).hom ≫ m = l := (Category.assoc _ _ _).trans (by rw [hG, hG'])
  have : InnerFibration ((G' ≫ G).hom ≫ m) := hl.symm ▸ ‹InnerFibration l›
  obtain ⟨a', -, ha', -⟩ := exists_adjunction_isOver_of_unit (p := m)
    (by rw [hl]; exact (Category.assoc _ _ _).trans (by rw [hF', hF])) a
    (by rw [ha]; exact edgeFamily_comp κ)
  exact ⟨a', hl ▸ ha'⟩

end FurtherTheorems.PerfectTransforms
