import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Agrees
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# The category of families of torsors on two charts

Families of torsors on a two-chart curve over all algebras, with maps over maps of algebras, form
a category over the algebras in which every map makes its target the base change of its source.

## Main definitions

* `LanglandsSpectral.ChartFamily`: families over varying algebras, with `ChartFamily.algebra`.

## Main results

* `LanglandsSpectral.ChartFamily.isIso_of_isIso_base`: maps over isomorphisms are isomorphisms.
-/

noncomputable section

universe u

open CategoryTheory
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral

variable {k : Type u} [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H] (C : TwoChartCurve k)

/-- A family of torsors on two charts over some algebra. -/
structure ChartFamily : Type (u + 1) where
  /-- The algebra. -/
  base : CommAlgCat.{u} k
  /-- The family. -/
  family : TwoChartTorsor H C base

namespace ChartFamily

variable {H C}

/-- A map of families over a map of algebras. -/
structure Map (a b : ChartFamily H C) where
  /-- The map of algebras. -/
  base : a.base ⟶ b.base
  /-- The map of families. -/
  map : TwoChartTorsor.Hom base.hom a.family b.family

/-- Maps are equal when their components are. -/
theorem Map.ext_of_agrees {a b : ChartFamily H C} {f g : Map a b} (h : f.map.Agrees g.map) :
    f = g := by
  obtain ⟨fb, fm⟩ := f
  obtain ⟨gb, gm⟩ := g
  obtain rfl : fb = gb := CommAlgCat.hom_ext h.1
  exact congrArg (Map.mk fb) (TwoChartTorsor.Hom.ext h.2.1 h.2.2.1 h.2.2.2)

instance category : Category.{u} (ChartFamily H C) where
  Hom := Map
  id a := ⟨𝟙 a.base, TwoChartTorsor.Hom.id a.family⟩
  comp f g := ⟨f.base ≫ g.base, g.map.comp f.map⟩
  id_comp _ := Map.ext_of_agrees
    ⟨AlgHom.comp_id _, AlgHom.comp_id _, AlgHom.comp_id _, AlgHom.comp_id _⟩
  comp_id _ := Map.ext_of_agrees
    ⟨AlgHom.id_comp _, AlgHom.id_comp _, AlgHom.id_comp _, AlgHom.id_comp _⟩
  assoc _ _ _ := Map.ext_of_agrees ⟨(AlgHom.comp_assoc _ _ _).symm, (AlgHom.comp_assoc _ _ _).symm,
    (AlgHom.comp_assoc _ _ _).symm, (AlgHom.comp_assoc _ _ _).symm⟩

variable (H C) in
/-- The algebra of a family. -/
def algebra : ChartFamily H C ⥤ CommAlgCat.{u} k where
  obj a := a.base
  map f := f.base

/-- Maps with agreeing components are equal. -/
theorem hom_ext_of_agrees {a b : ChartFamily H C} {f g : a ⟶ b} (h : f.map.Agrees g.map) :
    f = g :=
  Map.ext_of_agrees h

/-- A map over an isomorphism of algebras is an isomorphism. -/
theorem isIso_of_isIso_base {a b : ChartFamily H C} (f : a ⟶ b) [IsIso f.base] : IsIso f := by
  obtain ⟨e, he⟩ := f.map.exists_agrees_factor (χ := (CategoryTheory.inv f.base).hom)
    (congrArg CommAlgCat.Hom.hom (IsIso.hom_inv_id f.base)) (TwoChartTorsor.Hom.id a.family)
  have hfg : (f.map.comp e).Agrees (TwoChartTorsor.Hom.id b.family) := by
    refine f.map.agrees_of_comp (congrArg CommAlgCat.Hom.hom (IsIso.inv_hom_id f.base)) ?_
    have h := he.comp_left f.map
    exact ⟨h.1.trans ((AlgHom.comp_id _).trans (AlgHom.id_comp _).symm),
      h.2.1.trans ((AlgHom.comp_id _).trans (AlgHom.id_comp _).symm),
      h.2.2.1.trans ((AlgHom.comp_id _).trans (AlgHom.id_comp _).symm),
      h.2.2.2.trans ((AlgHom.comp_id _).trans (AlgHom.id_comp _).symm)⟩
  exact ⟨⟨CategoryTheory.inv f.base, e⟩, hom_ext_of_agrees he, hom_ext_of_agrees hfg⟩

end ChartFamily

end LanglandsSpectral

end
