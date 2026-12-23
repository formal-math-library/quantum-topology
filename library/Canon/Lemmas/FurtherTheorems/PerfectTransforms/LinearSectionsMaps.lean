import Canon.Lemmas.FurtherTheorems.PerfectTransforms.LinearSections

/-!
# Naturality of the sections given by linear functors

Linear functors from a module category to sheaves on `T` are sections over `T` of a family of linear
functors.  Restriction along a map of module categories, which may restrict the action, is
restriction in the family, and composition with pullback to `T'` is restriction of sections.

## Main results

* `FurtherTheorems.PerfectTransforms.comp_linearSections_of_restricted`
* `FurtherTheorems.PerfectTransforms.comp_linearSections_of_pullback`
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.MarkedPair
open MonoidalClosed (curry uncurry)

noncomputable section

namespace FurtherTheorems.PerfectTransforms

variable {A A' E S K M M' T T' Z : SSet.{u}} {q : E ⟶ S ⊗ NFin.{u}} {v : K ⟶ S}
  {τ : T ⟶ K} {w : T ⟶ S} {r : M ⟶ sheaves q v} {a : M ⟶ A} {F : A ⟶ sheaves q w}

/-- A map of modules over a map of sheaves that restricts the values does so too. -/
theorem whiskerLeft_moduleValues {w' : T' ⟶ S} {F' : A' ⟶ sheaves q w'} {σ : T' ⟶ T}
    {c : sheaves q w ⟶ sheaves q w'} (hc : T' ◁ c ≫ sheafValues q w' = σ ▷ _ ≫ sheafValues q w)
    {ψ : leftModuleOfFunctor (sheavesProj q w) F ⟶ leftModuleOfFunctor (sheavesProj q w') F'}
    (hψ : ψ ≫ leftModuleOfFunctor.arrow (sheavesProj q w') F' =
      leftModuleOfFunctor.arrow (sheavesProj q w) F ≫ (ihom Δ[1]).map c) :
    T' ◁ Δ[1] ◁ ψ ≫ moduleValues F' = σ ▷ _ ≫ moduleValues F := by
  rw [moduleValues, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalClosed.uncurry_natural_left, hψ, MonoidalClosed.uncurry_natural_right,
    MonoidalCategory.whiskerLeft_comp_assoc, hc, whisker_exchange_assoc, moduleValues]

/-- Precomposition of functors with `φ` restricts their values. -/
theorem pointValues_of_restricted {φ : M' ⟶ M} {F' : A' ⟶ sheaves q w}
    {ψ : leftModuleOfFunctor (sheavesProj q w) F' ⟶ leftModuleOfFunctor (sheavesProj q w) F}
    (hψ : ψ ≫ leftModuleOfFunctor.arrow (sheavesProj q w) F =
      leftModuleOfFunctor.arrow (sheavesProj q w) F')
    {g : M ⊗ Z ⟶ leftModuleOfFunctor (sheavesProj q w) F}
    {g' : M' ⊗ Z ⟶ leftModuleOfFunctor (sheavesProj q w) F'} (hg : g' ≫ ψ = φ ▷ Z ≫ g) :
    pointValues g' = (Δ[1] ◁ φ) ▷ _ ≫ pointValues g := by
  have e : regroup M' T Z ≫ T ◁ Δ[1] ◁ φ ▷ Z = (Δ[1] ◁ φ) ▷ _ ≫ regroup M T Z :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  have e' : moduleValues F' = T ◁ Δ[1] ◁ ψ ≫ moduleValues F := by
    rw [moduleValues, moduleValues, ← hψ, MonoidalClosed.uncurry_natural_left,
      MonoidalCategory.whiskerLeft_comp_assoc]
  rw [pointValues, pointValues, e', ← whiskerLeft_whiskerLeft_comp, hg,
    whiskerLeft_whiskerLeft_comp, reassoc_of% e]

/-- Composition of functors with a map of modules that restricts the values along `σ`. -/
theorem pointValues_comp_module {w' : T' ⟶ S} {F' : A ⟶ sheaves q w'} {σ : T' ⟶ T}
    {ψ : leftModuleOfFunctor (sheavesProj q w) F ⟶ leftModuleOfFunctor (sheavesProj q w') F'}
    (hψ : T' ◁ Δ[1] ◁ ψ ≫ moduleValues F' = σ ▷ _ ≫ moduleValues F)
    (g : M ⊗ Z ⟶ leftModuleOfFunctor (sheavesProj q w) F) :
    pointValues (g ≫ ψ) = (Δ[1] ⊗ M) ◁ (σ ▷ Z) ≫ pointValues g := by
  have e : regroup M T' Z ≫ σ ▷ _ = (Δ[1] ⊗ M) ◁ (σ ▷ Z) ≫ regroup M T Z :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  rw [pointValues, pointValues, whiskerLeft_whiskerLeft_comp, hψ, whisker_exchange_assoc,
    reassoc_of% e]

/-- The action on sheaves over a part of `T` is the restriction of the same sheaves. -/
theorem IsRestrictedAction.comp_restrictSheaves (h : IsRestrictedAction τ r a F) (σ : T' ⟶ T) :
    IsRestrictedAction (σ ≫ τ) r a (F ≫ restrictSheaves q w σ) where
  base := by rw [Category.assoc, h.base]
  shape := by rw [Category.assoc, restrictSheaves_proj, h.shape]
  values := by
    rw [← Category.assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      whiskerLeft_restrictSheaves_sheafValues, whisker_exchange_assoc, h.values, comp_whiskerRight,
      Category.assoc]

variable (h : IsRestrictedAction τ r a F) [Quasicategory (S ⊗ NFin.{u})] [Quasicategory K]
  (hq : IsCoCartesianFibration q) {pA : A ⟶ NDelta.{u} 1}
  {P : (M ⟶ leftModuleOfFunctor (sheavesProj q w) F) → Prop}

/-- **Restriction of linear functors** is restriction in the family, on sections. -/
theorem comp_linearSections_of_restricted {r' : M' ⟶ sheaves q v} {a' : M' ⟶ A'}
    {F' : A' ⟶ sheaves q w} (h' : IsRestrictedAction τ r' a' F') {pA' : A' ⟶ NDelta.{u} 1}
    {P' : (M' ⟶ leftModuleOfFunctor (sheavesProj q w) F') → Prop} {φ : M' ⟶ M} (hφ : φ ≫ r = r')
    {ψ : leftModuleOfFunctor (sheavesProj q w) F' ⟶ leftModuleOfFunctor (sheavesProj q w) F}
    (hψ : ψ ≫ leftModuleOfFunctor.arrow (sheavesProj q w) F =
      leftModuleOfFunctor.arrow (sheavesProj q w) F')
    {J : (linearFunctorsOn pA a (leftModuleOfFunctor.toAlgebra (sheavesProj q w) F) P : SSet.{u}) ⟶
      (linearFunctorsOn pA' a' (leftModuleOfFunctor.toAlgebra (sheavesProj q w) F') P' : SSet.{u})}
    (hJ : J ≫ Subcomplex.ι _ ≫ (ihom M').map ψ =
      Subcomplex.ι _ ≫ (MonoidalClosed.pre φ).app (leftModuleOfFunctor (sheavesProj q w) F))
    {R : sectionsOver (functorFamilyProj q v r) τ ⟶ sectionsOver (functorFamilyProj q v r') τ}
    (hR : T ◁ R ≫ MarkedPair.sectionFamily _ (fst T Δ[0] ≫ τ) (stdSimplex.obj₀Equiv.symm 0) =
      MarkedPair.sectionFamily _ (fst T Δ[0] ≫ τ) (stdSimplex.obj₀Equiv.symm 0) ≫
        restrictFunctors v φ hφ) :
    J ≫ linearSections h' pA' P' hq = linearSections h pA P hq ≫ R := by
  refine sections_hom_ext ?_
  have hg : uncurry (J ≫ Subcomplex.ι _) ≫ ψ = φ ▷ _ ≫ uncurry (Subcomplex.ι _) := by
    rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, hJ, MonoidalClosed.uncurry_pre_app]
  have hR' : (Δ[1] ⊗ M') ◁ T ◁ R ≫ sectionValues r' τ = (Δ[1] ◁ φ) ▷ _ ≫ sectionValues r τ := by
    rw [sectionValues, ← MonoidalCategory.whiskerLeft_comp_assoc, hR,
      MonoidalCategory.whiskerLeft_comp_assoc, restrictFunctors_values, whisker_exchange_assoc]
  rw [comp_linearSections_values h' pA' P' hq, pointValues_of_restricted hψ hg,
    ← linearSections_values h pA P hq, whiskerLeft_whiskerLeft_comp, hR', whisker_exchange_assoc]

/-- **Composition of linear functors with a pullback** is restriction of sections. -/
theorem comp_linearSections_of_pullback {τ' : T' ⟶ K} {w' : T' ⟶ S} {F' : A ⟶ sheaves q w'}
    (h' : IsRestrictedAction τ' r a F')
    {P' : (M ⟶ leftModuleOfFunctor (sheavesProj q w') F') → Prop} {σ : T' ⟶ T} (hσ : σ ≫ τ = τ')
    {ψ : leftModuleOfFunctor (sheavesProj q w) F ⟶ leftModuleOfFunctor (sheavesProj q w') F'}
    (hψ : T' ◁ Δ[1] ◁ ψ ≫ moduleValues F' = σ ▷ _ ≫ moduleValues F)
    {s : Z ⟶ (linearFunctorsOn pA a (leftModuleOfFunctor.toAlgebra (sheavesProj q w) F) P :
      SSet.{u})}
    {s' : Z ⟶ (linearFunctorsOn pA a (leftModuleOfFunctor.toAlgebra (sheavesProj q w') F') P' :
      SSet.{u})}
    (hs : s' ≫ Subcomplex.ι _ = s ≫ Subcomplex.ι _ ≫ (ihom M).map ψ) :
    s' ≫ linearSections h' pA P' hq = s ≫ linearSections h pA P hq ≫ restriction _ σ hσ := by
  refine sections_hom_ext ?_
  have hR : (Δ[1] ⊗ M) ◁ T' ◁ restriction (functorFamilyProj q v r) σ hσ ≫ sectionValues r τ' =
      (Δ[1] ⊗ M) ◁ (σ ▷ _) ≫ sectionValues r τ := by
    rw [sectionValues, ← MonoidalCategory.whiskerLeft_comp_assoc, restriction_family,
      MonoidalCategory.whiskerLeft_comp_assoc]
  rw [comp_linearSections_values h' pA P' hq, hs, ← Category.assoc,
    MonoidalClosed.uncurry_natural_right, pointValues_comp_module hψ,
    ← comp_linearSections_values h pA P hq, ← Category.assoc s,
    whiskerLeft_whiskerLeft_comp _ (restriction _ σ hσ), hR]
  exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

end FurtherTheorems.PerfectTransforms

end
