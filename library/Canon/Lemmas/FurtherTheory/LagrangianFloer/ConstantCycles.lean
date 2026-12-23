/-
Vanishing cycles with constant coefficients, by singular cochains.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CochainSheaf.Comparison
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ConstantSheaf
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CycleResolution

/-!
# Vanishing cycles with constant coefficients

If the cover by logarithms is locally contractible and all its open sets are paracompact, then the
vanishing cycles with coefficients in a constant sheaf are the cone of the map of the constants to
the singular cochains of the cover, for every commutative ring.

## Main definitions

* `FurtherTheory.LagrangianFloer.constantCycles`: the resolution by singular cochains.
-/

open CategoryTheory Limits TopologicalSpace Opposite FarTopology.CochainSheaf

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable (k : Type) [CommRing k]

section Map

variable {X Y : TopCat.{0}} (g : Y ⟶ X)

/-- The map of a constant sheaf to the direct image of a constant sheaf, as complexes. -/
def unitComplexMap : (CochainComplex.singleFunctor _ 0).obj (unitSheaf k X) ⟶
    (directImageFunctor k g).obj ((CochainComplex.singleFunctor _ 0).obj (unitSheaf k Y)) :=
  (HomologicalComplex.single _ (.up ℤ) 0).map (unitSheafMap k g) ≫
    (HomologicalComplex.singleMapHomologicalComplex _ (.up ℤ) 0).inv.app _

/-- Constants as singular cochains of a space over the base. -/
def constantsToCochains : (CochainComplex.singleFunctor _ 0).obj (unitSheaf k X) ⟶
    (directImageFunctor k g).obj (cochainComplex k Y) :=
  unitComplexMap k g ≫ (directImageFunctor k g).map (augmentation k Y)

variable {k g} in
/-- The cochains resolve the inverse image of the constants. -/
theorem quasiIso_adjunct_constantsToCochains [T2Space Y] (hY : ∀ V : Opens Y, ParacompactSpace V)
    (hc : ∀ (y : Y) (V : Opens Y), y ∈ V → ∃ W : Opens Y, W ≤ V ∧ y ∈ W ∧ ContractibleSpace W) :
    QuasiIso (((imageAdjunction k g).homEquiv _ _).symm (constantsToCochains k g)) := by
  have h₁ : IsIso (((imageAdjunction k g).homEquiv _ _).symm (unitComplexMap k g)) :=
    isIso_adjunct_single _ _ (isIso_adjunct_unitSheafMap g)
  have h₂ : QuasiIso (augmentation k Y) := quasiIso_augmentation hY hc
  rw [constantsToCochains, Adjunction.homEquiv_naturality_right_symm]
  infer_instance

end Map

variable {U : TopCat.{0}} (f : U → ℂ) [T2Space (expCover f)]
  (hX : ∀ V : Opens (expCover f), ParacompactSpace V)
  (hc : ∀ (y : expCover f) (V : Opens (expCover f)), y ∈ V →
    ∃ W : Opens (expCover f), W ≤ V ∧ y ∈ W ∧ ContractibleSpace W)

/-- **The vanishing cycles with constant coefficients by singular cochains.** -/
def constantCycles :
    CycleResolution k f ((CochainComplex.singleFunctor _ 0).obj (unitSheaf k U)) where
  S := (CochainComplex.singleFunctor _ 0).obj (unitSheaf k U)
  T := (directImageFunctor k (expProjection f)).obj (cochainComplex k (expCover f))
  F := cochainComplex k (expCover f)
  ε := 𝟙 _
  β := constantsToCochains k (expProjection f)
  γ := 𝟙 _
  quasiIso_ε := inferInstance
  quasiIso_cover := by
    rw [Category.id_comp, Category.comp_id]
    exact quasiIso_adjunct_constantsToCochains hX hc
  quasiIso_γ := by
    rw [Category.id_comp]
    have : (cochainComplex k (expCover f)).IsStrictlyGE 0 :=
      (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => isZero_cochainComplex_X k _ hi
    exact quasiIso_directImage_toResolution _ 0 (isFlasque_cochainComplex_X hX)

end FurtherTheory.LagrangianFloer

end
