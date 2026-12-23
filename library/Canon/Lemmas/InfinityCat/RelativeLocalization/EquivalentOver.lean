/-
Maps over the nerve of a category out of a localization.
-/
import Canon.Lemmas.InfinityCat.RelativeLocalization.FibreLift

/-!
# Equivalence over a nerve after a localization

Two maps out of a localization, over the nerve of a category, are naturally equivalent over it as
soon as their restrictions are.

## Main results

* `InfinityCat.areNaturallyEquivalentOver_of_isLocalizationAt`
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat

open CobordismGeneral.Localisation

/-- The hom-categories of the bicategory of quasicategories. -/
local instance homCategoryQCatOver (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {I : Type u} [Category.{v} I]

/-- Homotopies with the same 2-cell have the same composite with a map to a nerve. -/
theorem TwoCells.comp_eq_of_twoCell_eq {C D : SSet.QCat.{max u v}} {f g : C ⟶ D}
    {h h' : C.obj ⊗ Δ[1] ⟶ D.obj} {h₀ : ι₀ ≫ h = f.hom} {h₁ : ι₁ ≫ h = g.hom}
    {h₀' : ι₀ ≫ h' = f.hom} {h₁' : ι₁ ≫ h' = g.hom}
    (e : twoCell h h₀ h₁ = twoCell h' h₀' h₁') (q : D.obj ⟶ nerve I) : h ≫ q = h' ≫ q := by
  refine cylinder_hom_ext ?_ ?_ fun x => ?_
  · rw [← Category.assoc, ← Category.assoc, h₀, h₀']
  · rw [← Category.assoc, ← Category.assoc, h₁, h₁']
  · have key := congrArg (indexFunctor q).map (component_eq_of_twoCell_eq e x)
    rw [indexFunctor_map, indexFunctor_map] at key
    rw [← component_eq_app_σ, ← component_eq_app_σ]
    exact (mk₁_arrowBelow q (componentEdge h h₀ h₁ x)).symm.trans
      ((congrArg ComposableArrows.mk₁ key).trans (mk₁_arrowBelow q (componentEdge h' h₀' h₁' x)))

/-- Equal homotopies have the same 2-cell. -/
theorem TwoCells.twoCell_congr {C D : SSet.QCat.{u}} {f g : C ⟶ D} {h h' : C.obj ⊗ Δ[1] ⟶ D.obj}
    (e : h = h') {h₀ : ι₀ ≫ h = f.hom} {h₁ : ι₁ ≫ h = g.hom} {h₀' : ι₀ ≫ h' = f.hom}
    {h₁' : ι₁ ≫ h' = g.hom} : twoCell h h₀ h₁ = twoCell h' h₀' h₁' := by
  subst e
  rfl

/-- **Maps over the nerve of a category out of a localization are naturally equivalent over it when
their restrictions are.** -/
theorem areNaturallyEquivalentOver_of_isLocalizationAt {X B E : SSet.{max u v}} [Quasicategory X]
    [Quasicategory B] [Quasicategory E] {S : X _⦋1⦌ → Prop} {L : X ⟶ B} (hL : IsLocalizationAt S L)
    {q : E ⟶ nerve I} {f g : B ⟶ E} (hfg : f ≫ q = g ≫ q)
    (h : AreNaturallyEquivalentOver q (L ≫ f) (L ≫ g)) : AreNaturallyEquivalentOver q f g := by
  have := h.innerFibration
  obtain ⟨H, H₀, H₁, Hq, hH⟩ := h.exists_invertibleTransformation
  let X' : SSet.QCat.{max u v} := ⟨X, inferInstance⟩
  let B' : SSet.QCat.{max u v} := ⟨B, inferInstance⟩
  let E' : SSet.QCat.{max u v} := ⟨E, inferInstance⟩
  let N : SSet.QCat.{max u v} := ⟨nerve I, inferInstance⟩
  let i : X' ⟶ B' := ObjectProperty.homMk L
  let f' : B' ⟶ E' := ObjectProperty.homMk f
  let g' : B' ⟶ E' := ObjectProperty.homMk g
  obtain ⟨m, hm⟩ := (TwoCells.whiskerLeft_bijective_of_isLocalizationAt (i := i) hL f' g').2
    (TwoCells.twoCell (f := i ≫ f') (g := i ≫ g') H H₀ H₁)
  obtain ⟨K, K₀, K₁, rfl⟩ := TwoCells.exists_twoCell_eq m
  have e₀ : ι₀ ≫ L ▷ Δ[1] ≫ K = L ≫ f := (ι₀_comp_assoc _ _).trans (congrArg (L ≫ ·) K₀)
  have e₁ : ι₁ ≫ L ▷ Δ[1] ≫ K = L ≫ g := (ι₁_comp_assoc _ _).trans (congrArg (L ≫ ·) K₁)
  have hLK := (TwoCells.whiskerLeft_twoCell K K₀ K₁ i e₀ e₁).symm.trans hm
  have hK : IsIso (TwoCells.twoCell (f := f') (g := g') K K₀ K₁) := by
    have := TwoCells.isIso_twoCell (f := i ≫ f') (g := i ≫ g') H H₀ H₁ hH
    refine TwoCells.isIso_of_isLocalizationAt (i := i) hL _ fun x => ?_
    exact (congrArg (fun φ => IsIso φ) ((congrArg (fun n => (TwoCells.toHo.map n).app
      (Truncated.HomotopyCategory.mk x)) hm).symm.trans
        (TwoCells.toHo_whiskerLeft_app i _ x))).mp ((TwoCells.isIso_iff_forall_app _).1 this x)
  have hKq : K ≫ q = fst B Δ[1] ≫ f ≫ q := by
    let u : B' ⟶ N := ObjectProperty.homMk (f ≫ q)
    have a₀ : ι₀ ≫ K ≫ q = f ≫ q := congrArg (· ≫ q) K₀
    have a₁ : ι₁ ≫ K ≫ q = f ≫ q := (congrArg (· ≫ q) K₁).trans hfg.symm
    have h : L ▷ Δ[1] ≫ K ≫ q = L ▷ Δ[1] ≫ fst B Δ[1] ≫ f ≫ q :=
      (TwoCells.comp_eq_of_twoCell_eq hLK q).trans Hq
    have b₀ : ι₀ ≫ fst B Δ[1] ≫ f ≫ q = f ≫ q := ι₀_fst_assoc _ _
    have b₁ : ι₁ ≫ fst B Δ[1] ≫ f ≫ q = f ≫ q := ι₁_fst_assoc _ _
    have ha := TwoCells.whiskerLeft_twoCell (f := u) (g := u) _ a₀ a₁ i
      (congrArg (L ≫ ·) a₀) (congrArg (L ≫ ·) a₁)
    have hb := TwoCells.whiskerLeft_twoCell (f := u) (g := u) _ b₀ b₁ i
      (congrArg (L ≫ ·) b₀) (congrArg (L ≫ ·) b₁)
    have key := (TwoCells.whiskerLeft_bijective_of_isLocalizationAt (i := i) hL u u).1
      (ha.trans ((TwoCells.twoCell_congr h).trans hb.symm))
    exact (Category.comp_id _).symm.trans
      ((TwoCells.comp_eq_of_twoCell_eq key (𝟙 (nerve I))).trans (Category.comp_id _))
  exact areNaturallyEquivalentOver_of_transformation K K₀ K₁ hKq
    (TwoCells.isInvertibleTransformation_of_isIso_twoCell (f := f') (g := g') K K₀ K₁)

end InfinityCat
