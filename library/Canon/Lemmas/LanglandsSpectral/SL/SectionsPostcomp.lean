import Canon.Lemmas.InfinityCat.FamilyColimitExistence.SectionsAdjunction
import Canon.Lemmas.InfinityCat.SectionEdges

/-!
# Composition of sections with an adjunction over the base

An adjunction over a base gives, by composition on the outside, an adjunction of the
infinity-categories of sections with properties that both compositions respect.  So composition
with the unit is, at every section with the property, a universal arrow to composition with the
right adjoint (Lurie, *Higher algebra*, Definition 7.3.2.2 and Proposition 7.3.2.5).

## Main definitions and results

* `LanglandsSpectral.sectionsPostcompTransformation`: composition with a transformation.
* `LanglandsSpectral.sectionsAdjunction`: the adjunction.
* `LanglandsSpectral.exists_isUniversalArrow_postcomposition`: its universal arrows.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open InfinityCat

namespace LanglandsSpectral

variable {K E E' B S : SSet.{u}} {π : E ⟶ B} {π' : E' ⟶ B} {m : K ⟶ B}
  {P : (K ⟶ E) → Prop} {Q : (K ⟶ E') → Prop}

/-- A transformation over the base whose values respect the properties carries sections with the
one to sections with the other. -/
theorem range_sectionsPostcompTransformation_le {h : E ⊗ S ⟶ E'} (hh : h ≫ π' = fst E S ≫ π)
    (hPQ : ∀ (v : S _⦋0⦌) (f : K ⟶ E), f ≫ π = m → P f →
      Q (f ≫ lift (𝟙 E) (SSet.const v) ≫ h)) :
    Subcomplex.range (((sectionsWith π m P).ι ▷ S) ≫ postcompTransformation K h) ≤
      sectionsWith π' m Q := by
  have hι : uncurry (sectionsWith π m P).ι ≫ π = fst _ _ ≫ m :=
    uncurry_sections_comp (Subcomplex.homOfLE (inf_le_left : sectionsWith π m P ≤ sections π m))
  obtain ⟨g, hg⟩ := exists_hom_sectionsWith (π := π') (m := m) (P := Q)
    (uncurry (((sectionsWith π m P).ι ▷ S) ≫ postcompTransformation K h))
    (by
      rw [postcompTransformation, ← curry_natural_left, uncurry_curry,
        associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← uncurry_eq,
        Category.assoc, Category.assoc, hh]
      refine (congrArg ((α_ K _ S).inv ≫ ·) ((whiskerRight_fst_assoc _ S π).trans
        (congrArg (fst _ S ≫ ·) hι))).trans ?_
      exact CartesianMonoidalCategory.associator_inv_fst_fst_assoc K _ S m)
    (fun ⟨x, v⟩ => by
      refine (congrArg Q (homVertexEquiv_symm_app_eq_lift_comp_uncurry
        (((sectionsWith π m P).ι ▷ S) ≫ postcompTransformation K h) (x, v))).mp ?_
      have e : (((sectionsWith π m P).ι ▷ S) ≫ postcompTransformation K h).app _ (x, v) =
          ((ihom K).map (lift (𝟙 E) (SSet.const v) ≫ h)).app _ x.1 := by
        rw [← lift_const_postcompTransformation]
        have hc : (SSet.const v : (ihom K).obj E ⟶ S).app _ x.1 = v := by simp
        exact congrArg (fun w => (postcompTransformation K h).app _ (x.1, w)) hc.symm
      rw [e, homVertexEquiv_symm_map_app]
      exact hPQ v _ (sectionsWith_vertex x).1 (sectionsWith_vertex x).2)
  rw [← uncurry_injective hg]
  rintro d _ ⟨y, rfl⟩
  exact (g.app d y).2

/-- Composition of sections with a transformation over the base. -/
noncomputable def sectionsPostcompTransformation (h : E ⊗ S ⟶ E') (hh : h ≫ π' = fst E S ≫ π)
    (hPQ : ∀ (v : S _⦋0⦌) (f : K ⟶ E), f ≫ π = m → P f →
      Q (f ≫ lift (𝟙 E) (SSet.const v) ≫ h)) :
    (sectionsWith π m P : SSet.{u}) ⊗ S ⟶ (sectionsWith π' m Q : SSet.{u}) :=
  Subcomplex.lift _ (range_sectionsPostcompTransformation_le hh hPQ)

variable {M₀ N₀ : SSet.QCat.{u}} {m₀ : M₀.obj ⟶ B} {n₀ : N₀.obj ⟶ B} [InnerFibration m₀]
  [InnerFibration n₀] {F : M₀ ⟶ N₀} {G : N₀ ⟶ M₀} {adj : InfinityCat.Adjunction F G}
  {u' : K ⟶ B} {P : (K ⟶ M₀.obj) → Prop} {Q : (K ⟶ N₀.obj) → Prop}

/-- **An adjunction over the base composes with sections**: it gives an adjunction of the
infinity-categories of sections with properties that both compositions respect. -/
noncomputable def sectionsAdjunction (hadj : adj.IsOver m₀ n₀)
    (hF : ∀ f, f ≫ m₀ = u' → P f → Q (f ≫ F.hom))
    (hG : ∀ g, g ≫ n₀ = u' → Q g → P (g ≫ G.hom)) :
    InfinityCat.Adjunction (C := sectionsWithQCat m₀ u' P) (D := sectionsWithQCat n₀ u' Q)
      (ObjectProperty.homMk (sectionsPostcomposition hadj.1 hF))
      (ObjectProperty.homMk (sectionsPostcomposition hadj.2.1 hG)) where
  unit := sectionsPostcompTransformation adj.unit hadj.2.2.1 fun v f hf hP =>
    forall_lift_const_one (R := fun φ => P (f ≫ φ)) _
      (by rw [adj.ι₀_unit, Category.comp_id]; exact hP)
      (by
        rw [adj.ι₁_unit, ← Category.assoc]
        exact hG _ (by rw [Category.assoc, hadj.1, hf]) (hF f hf hP)) v
  counit := sectionsPostcompTransformation adj.counit hadj.2.2.2.1 fun v g hg hQ =>
    forall_lift_const_one (R := fun φ => Q (g ≫ φ)) _
      (by
        rw [adj.ι₀_counit, ← Category.assoc]
        exact hF _ (by rw [Category.assoc, hadj.2.1, hg]) (hG g hg hQ))
      (by rw [adj.ι₁_counit, Category.comp_id]; exact hQ) v
  ι₀_unit := by
    refine (cancel_mono (sectionsWith m₀ u' P).ι).1 ?_
    rw [Category.assoc, sectionsPostcompTransformation, Subcomplex.lift_ι, ι₀_comp_assoc,
      ι₀_postcompTransformation K adj.ι₀_unit, (ihom K).map_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  ι₁_unit := by
    refine (cancel_mono (sectionsWith m₀ u' P).ι).1 ?_
    rw [Category.assoc, sectionsPostcompTransformation, Subcomplex.lift_ι, ι₁_comp_assoc,
      ι₁_postcompTransformation K adj.ι₁_unit, (ihom K).map_comp]
    rfl
  ι₀_counit := by
    refine (cancel_mono (sectionsWith n₀ u' Q).ι).1 ?_
    rw [Category.assoc, sectionsPostcompTransformation, Subcomplex.lift_ι, ι₀_comp_assoc,
      ι₀_postcompTransformation K adj.ι₀_counit, (ihom K).map_comp]
    rfl
  ι₁_counit := by
    refine (cancel_mono (sectionsWith n₀ u' Q).ι).1 ?_
    rw [Category.assoc, sectionsPostcompTransformation, Subcomplex.lift_ι, ι₁_comp_assoc,
      ι₁_postcompTransformation K adj.ι₁_counit, (ihom K).map_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  left_triangle := by
    obtain ⟨σ, hσ, h₂, h₀, h₁⟩ := hadj.2.2.2.2.1
    have e : ι₁ ≫ adj.unit ≫ F.hom = F.hom ≫ G.hom ≫ F.hom := by
      rw [← Category.assoc, adj.ι₁_unit, Category.assoc]
    refine ⟨sectionsPostcompTransformation σ hσ fun v f hf hP =>
      forall_lift_const_two (R := fun φ => Q (f ≫ φ)) _ ?_ ?_ ?_ v, ?_, ?_, ?_⟩
    · rw [h₁, ι₀_fst_assoc]
      exact hF f hf hP
    · rw [h₂, e, ← Category.assoc, ← Category.assoc]
      exact hF _ (by rw [Category.assoc, Category.assoc, hadj.2.1, hadj.1, hf])
        (hG _ (by rw [Category.assoc, hadj.1, hf]) (hF f hf hP))
    · rw [h₁, ι₁_fst_assoc]
      exact hF f hf hP
    all_goals rw [← cancel_mono (sectionsWith n₀ u' Q).ι]
    all_goals simp only [Category.assoc, sectionsPostcompTransformation, Subcomplex.lift_ι]
    all_goals rw [whisker_exchange_assoc, whiskerLeft_postcompTransformation]
    · rw [h₂]
      change _ = _ ≫ sectionsPostcomposition hadj.1 hF ≫ _
      rw [sectionsPostcomposition, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.assoc,
        postcompTransformation_comp]
    · rw [h₀, ← whiskerRight_postcompTransformation]
      change _ = (sectionsPostcomposition hadj.1 hF ▷ Δ[1]) ≫ _
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
      rfl
    · rw [h₁, postcompTransformation_fst_comp, whiskerRight_fst_assoc]
      rfl
  right_triangle := by
    obtain ⟨τ, hτ, h₂, h₀, h₁⟩ := hadj.2.2.2.2.2
    have e : ι₁ ≫ (G.hom ▷ Δ[1]) ≫ adj.unit = G.hom ≫ F.hom ≫ G.hom := by
      rw [ι₁_comp_assoc, adj.ι₁_unit]
    refine ⟨sectionsPostcompTransformation τ hτ fun v g hg hQ =>
      forall_lift_const_two (R := fun φ => P (g ≫ φ)) _ ?_ ?_ ?_ v, ?_, ?_, ?_⟩
    · rw [h₁, ι₀_fst_assoc]
      exact hG g hg hQ
    · rw [h₂, e, ← Category.assoc, ← Category.assoc]
      exact hG _ (by rw [Category.assoc, Category.assoc, hadj.1, hadj.2.1, hg])
        (hF _ (by rw [Category.assoc, hadj.2.1, hg]) (hG g hg hQ))
    · rw [h₁, ι₁_fst_assoc]
      exact hG g hg hQ
    all_goals rw [← cancel_mono (sectionsWith m₀ u' P).ι]
    all_goals simp only [Category.assoc, sectionsPostcompTransformation, Subcomplex.lift_ι]
    all_goals rw [whisker_exchange_assoc, whiskerLeft_postcompTransformation]
    · rw [h₂, ← whiskerRight_postcompTransformation]
      change _ = (sectionsPostcomposition hadj.2.1 hG ▷ Δ[1]) ≫ _
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
      rfl
    · rw [h₀]
      change _ = _ ≫ sectionsPostcomposition hadj.2.1 hG ≫ _
      rw [sectionsPostcomposition, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.assoc,
        postcompTransformation_comp]
    · rw [h₁, postcompTransformation_fst_comp, whiskerRight_fst_assoc]
      rfl

/-- **Universal arrows to composition with a right adjoint over the base.**  At every section
with the property composition with the unit is a universal arrow to composition with the right
adjoint. -/
theorem exists_isUniversalArrow_postcomposition (hadj : adj.IsOver m₀ n₀)
    (hF : ∀ f, f ≫ m₀ = u' → P f → Q (f ≫ F.hom))
    (hG : ∀ g, g ≫ n₀ = u' → Q g → P (g ≫ G.hom))
    (x : (sectionsWith m₀ u' P : SSet.{u}) _⦋0⦌) :
    ∃ e : Edge x ((sectionsPostcomposition hadj.2.1 hG).app _
        ((sectionsPostcomposition hadj.1 hF).app _ x)),
      IsUniversalArrow (sectionsPostcomposition hadj.2.1 hG) e ∧
        edgeFamily e = ((homVertexEquiv K M₀.obj).symm x.1 ▷ Δ[1]) ≫ adj.unit := by
  obtain ⟨e, he, hu⟩ := (sectionsAdjunction hadj hF hG).isUnitTransformation.2.2 x
  refine ⟨e, hu, ?_⟩
  have hu' : (sectionsAdjunction hadj hF hG).unit ≫ (sectionsWith m₀ u' P).ι =
      ((sectionsWith m₀ u' P).ι ▷ Δ[1]) ≫ postcompTransformation K adj.unit := rfl
  rw [edgeFamily, he, Equiv.symm_apply_apply, Category.assoc, hu', lift_whiskerRight_assoc,
    const_comp, postcompTransformation, uncurry_natural_left, uncurry_curry]
  ext d ⟨a, t⟩
  rfl

end LanglandsSpectral
