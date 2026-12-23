import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Units that do not split

A unit `η` of an adjunction `G ⊣ R` is killed by any map into its source that `G` kills, so a
functor that keeps one such map non-zero does not split `η`.  For a triangle `UnitTriangle` under
a monoidal `P` with `P ⋙ I` an equivalence, an object whose pushforward is the sum of that of its
restriction and a shift of it comes from the base: this is how non-splitting is checked for the
kernel of a transform on the derived point.

See more: Ben-Zvi, Francis and Nadler, Proposition 3.10.

## Main results

* `LanglandsSpectral.RankOne.not_isSplitMono_map_unit`: non-splitting from one map.
* `LanglandsSpectral.RankOne.UnitTriangle.exists_iso_of_biprod`: split pushforwards.
-/

noncomputable section

open CategoryTheory Category Limits Pretriangulated MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LanglandsSpectral.RankOne

universe v₁ v₂ v₃ u₁ u₂ u₃

/-- **A unit does not split after `l`** if a map into its source is killed by the left adjoint and
not by `l`. -/
theorem not_isSplitMono_map_unit {C₀ : Type u₁} [Category.{v₁} C₀] [HasZeroMorphisms C₀]
    {C₁ : Type u₂} [Category.{v₂} C₁] [HasZeroMorphisms C₁] {E : Type u₃} [Category.{v₃} E]
    [HasZeroMorphisms E] {G : C₀ ⥤ C₁} {R : C₁ ⥤ C₀} [R.PreservesZeroMorphisms] (adj : G ⊣ R)
    (l : C₀ ⥤ E) [l.PreservesZeroMorphisms] {a d : C₀} (φ : a ⟶ d) (hG : G.map φ = 0)
    (hl : l.map φ ≠ 0) : ¬IsSplitMono (l.map (adj.unit.app d)) := fun h => hl (by
  have h₀ : φ ≫ adj.unit.app d = 0 := by
    have := adj.unit.naturality φ
    simp only [Functor.id_map, Functor.comp_map, hG, Functor.map_zero, comp_zero] at this
    exact this
  rw [← cancel_mono (l.map (adj.unit.app d)), ← l.map_comp, h₀, l.map_zero, zero_comp])

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasShift D ℤ]
  [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A triangle `V⟦1⟧ ⟶ E ⟶ V ⟶` with `E` the sum splits, if `V` has no non-zero map from its
shift and its non-zero endomorphisms are invertible. -/
theorem exists_section_of_biprod {T : Triangle D} (hT : T ∈ distTriang D) {V W : D}
    (e₁ : T.obj₁ ≅ W) (e₃ : T.obj₃ ≅ V) (e : T.obj₂ ≅ W ⊞ V) (hWV : ∀ f : W ⟶ V, f = 0)
    (hV : ∀ f : V ⟶ V, f ≠ 0 → IsIso f) (hV₀ : ¬IsZero V) :
    ∃ s : T.obj₃ ⟶ T.obj₂, s ≫ T.mor₂ = 𝟙 _ := by
  let j : V ⟶ T.obj₂ := biprod.inr ≫ e.inv
  by_cases hq : j ≫ T.mor₂ = 0
  · obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₂ _ hT j hq
    refine (hV₀ ((IsZero.iff_id_eq_zero V).2 ?_)).elim
    have h : j ≫ e.hom ≫ biprod.snd = 𝟙 V := by simp [j]
    have h₁ : T.mor₁ ≫ e.hom ≫ biprod.snd = 0 := by
      rw [← cancel_epi e₁.inv, comp_zero]
      exact hWV _
    rw [← h, ha, assoc, h₁, comp_zero]
  · have : IsIso (j ≫ T.mor₂ ≫ e₃.hom) := hV _ fun h => hq (by
      rwa [← cancel_mono e₃.hom, zero_comp, assoc])
    exact ⟨e₃.hom ≫ inv (j ≫ T.mor₂ ≫ e₃.hom) ≫ j, by
      rw [← cancel_mono e₃.hom, id_comp, assoc, assoc, assoc, IsIso.inv_hom_id, comp_id]⟩

variable [MonoidalCategory D] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {I : D ⥤ C}
  [I.Monoidal] {S : C ⥤ D} {adj : I ⊣ S}

namespace UnitTriangle

variable [∀ X : D, (tensorLeft X).CommShift ℤ] [∀ X : D, (tensorLeft X).IsTriangulated]

/-- Tensored with an object, the triangle on the unit is a triangle on the unit at the object. -/
theorem exists_triangle_unit (T : UnitTriangle adj) (hproj : ∀ M B, IsIso (adj.projectionMap M B))
    (M : D) : ∃ (i : M ⊗ T.fibre ⟶ M) (δ : S.obj (I.obj M) ⟶ (M ⊗ T.fibre)⟦(1 : ℤ)⟧),
      Triangle.mk i (adj.unit.app M) δ ∈ distTriang D := by
  have := hproj M (𝟙_ C)
  let p : M ⊗ S.obj (𝟙_ C) ≅ S.obj (I.obj M) :=
    asIso (adj.projectionMap M (𝟙_ C)) ≪≫ S.mapIso (ρ_ (I.obj M))
  have hT := (tensorLeft M).map_distinguished _ T.mem
  have hu : I.map (adj.homEquiv _ _ (η I)) ≫ adj.counit.app (𝟙_ C) = η I := by
    simp [Adjunction.homEquiv_unit]
  have h : (ρ_ M).inv ≫ M ◁ adj.homEquiv _ _ (η I) ≫ p.hom = adj.unit.app M := by
    rw [← adj.homEquiv_id M]
    apply (adj.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply]
    simp only [p, Iso.trans_hom, asIso_hom, Functor.mapIso_hom]
    rw [← assoc, ← assoc, adj.homEquiv_naturality_right_symm,
      adj.homEquiv_symm_comp_projectionMap, Functor.map_comp]
    simp only [assoc]
    rw [← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hu,
      right_unitality_hom, ← I.map_comp, Iso.inv_hom_id, I.map_id]
  refine ⟨M ◁ T.incl ≫ (ρ_ M).hom, p.inv ≫ (M ◁ T.connecting) ≫
    ((tensorLeft M).commShiftIso (1 : ℤ)).hom.app T.fibre, isomorphic_distinguished _ hT _ ?_⟩
  refine Triangle.isoMk _ _ (Iso.refl _) (ρ_ M).symm p.symm ?_ ?_ ?_
  · change (M ◁ T.incl ≫ (ρ_ M).hom) ≫ (ρ_ M).inv = 𝟙 _ ≫ M ◁ T.incl
    rw [assoc, Iso.hom_inv_id, comp_id, id_comp]
  · change adj.unit.app M ≫ p.inv = (ρ_ M).inv ≫ M ◁ adj.homEquiv _ _ (η I)
    rw [← h]
    simp
  · refine (congrArg (_ ≫ ·) ((shiftFunctor D (1 : ℤ)).map_id (M ⊗ T.fibre))).trans ?_
    exact comp_id _

variable [HasShift C ℤ] [∀ X : C, (tensorLeft X).CommShift ℤ] [I.CommShift ℤ]
  {A : Type u₃} [Category.{v₃} A] [Preadditive A] [HasShift A ℤ] [HasZeroObject A]
  [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]

/-- **An object with split pushforward comes from the base**: the pushforward of the triangle at
the object then has a section, whose transpose `I` makes invertible. -/
theorem exists_iso_of_biprod [∀ X : D, (tensorRight X).CommShift ℤ]
    [∀ X : D, (tensorRight X).IsTriangulated] {P : A ⥤ D} [P.CommShift ℤ] {Q : D ⥤ A}
    [Q.CommShift ℤ] [Q.IsTriangulated] (adjQ : P ⊣ Q) [(P ⋙ I).IsEquivalence]
    (T : UnitTriangle adj) (δ : T.degree ≅ (𝟙_ C)⟦(2 : ℤ)⟧)
    (hproj : ∀ M B, IsIso (adj.projectionMap M B)) (M : D) {V : A}
    (v : Q.obj (S.obj (I.obj M)) ≅ V) (e : Q.obj M ≅ V⟦(1 : ℤ)⟧ ⊞ V)
    (hneg : ∀ f : V⟦(1 : ℤ)⟧ ⟶ V, f = 0) (hV : ∀ f : V ⟶ V, f ≠ 0 → IsIso f)
    (hV₀ : ¬IsZero V) : ∃ Y : A, Nonempty (P.obj Y ≅ M) := by
  let aPI := adjQ.comp adj
  let := aPI.rightAdjointCommShift ℤ
  have := hproj M T.degree
  let f₁ : (M ⊗ T.fibre)⟦(1 : ℤ)⟧ ≅ S.obj ((I.obj M)⟦(2 : ℤ)⟧) :=
    (((tensorLeft M).commShiftIso (1 : ℤ)).app T.fibre).symm ≪≫
      (tensorLeft M).mapIso T.cofibreIso ≪≫ asIso (adj.projectionMap M T.degree) ≪≫
      S.mapIso ((tensorLeft (I.obj M)).mapIso δ ≪≫
        ((tensorLeft (I.obj M)).commShiftIso (2 : ℤ)).app _ ≪≫
        (shiftFunctor C (2 : ℤ)).mapIso (ρ_ _))
  let f₂ : (Q.obj (M ⊗ T.fibre))⟦(1 : ℤ)⟧ ≅ (V⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧ :=
    ((Q.commShiftIso (1 : ℤ)).app _).symm ≪≫ Q.mapIso f₁ ≪≫
      ((S ⋙ Q).commShiftIso (2 : ℤ)).app (I.obj M) ≪≫ (shiftFunctor A (2 : ℤ)).mapIso v ≪≫
      (shiftFunctorAdd' A (1 : ℤ) 1 2 (by norm_num)).app V
  obtain ⟨i, δ', hΔ⟩ := T.exists_triangle_unit hproj M
  obtain ⟨s, hs⟩ := exists_section_of_biprod (Q.map_distinguished _ hΔ)
    ((shiftFunctor A (1 : ℤ)).preimageIso f₂) v e hneg hV hV₀
  let t : P.obj (Q.obj (S.obj (I.obj M))) ⟶ M := (adjQ.homEquiv _ _).symm s
  have ht : t ≫ adj.unit.app M = adjQ.counit.app (S.obj (I.obj M)) := by
    refine ((adjQ.homEquiv_naturality_right_symm s (adj.unit.app M)).symm.trans
      (congrArg (adjQ.homEquiv _ _).symm hs)).trans ?_
    exact (adjQ.homEquiv_symm_id _)
  have hI : I.map t = aPI.counit.app (I.obj M) := by
    refine Eq.trans ?_ (adjQ.comp_counit_app adj _).symm
    rw [← ht, Functor.map_comp, assoc, adj.left_triangle_components, comp_id]
  have : IsIso (I.map t) := by
    rw [hI]
    infer_instance
  have := T.isIso_of_isIso_map hproj t
  exact ⟨_, ⟨asIso t⟩⟩

end UnitTriangle

end LanglandsSpectral.RankOne

end
