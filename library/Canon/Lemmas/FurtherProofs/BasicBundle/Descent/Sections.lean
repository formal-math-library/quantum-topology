/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.FrameTensor

/-!
# Sections of line bundles on a stack and atlases

Let `a` be a smooth surjection from a scheme to a stack and `L` a line bundle with a generator at
`a`.  A section of `L` at `a` with the same inverse images along any two maps to `a` comes from
exactly one global section.

## Main results

* `AlgebraicGeometry.StackModule.existsUnique_restrictSection_eq`: descent of sections.
* `AlgebraicGeometry.StackModule.existsUnique_mem_sections`: **global sections from an atlas.**
-/

universe u v w

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry

open StatementNotions
open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {p : Y ⥤ Over B} {a b y : Y}
  {L : StackModule p}

namespace StackModule

/-- The restriction of a section in terms of its inverse image. -/
theorem restrictSection_eq_pullbackSec {y' y : Y} (f : y' ⟶ y) (x : Γ(L.obj y, ⊤)) :
    restrictSection L f x = (L.map f).app ⊤ (pullbackSec (p.map f).left (L.obj y) ⊤ x) :=
  congrArg ((L.map f).app ⊤) (res_self _)

/-- The global sections are the families of sections that are compatible with the restriction along
all maps. -/
theorem mem_sections_iff {σ : ∀ y, Γ(L.obj y, ⊤)} :
    σ ∈ L.sections ↔ ∀ {y' y : Y} (f : y' ⟶ y), restrictSection L f (σ y) = σ y' :=
  ⟨fun h y' y f => (restrictSection_eq_pullbackSec f _).trans (h y' y f),
    fun h _ _ f => (restrictSection_eq_pullbackSec f _).symm.trans (h f)⟩

variable [p.IsFiberedInGroupoids] (hL : L.IsLineBundle)

include hL

/-- **Descent of sections**: along a flat surjection of finite presentation on which the line bundle
has a generator. -/
theorem existsUnique_restrictSection_eq (s : b ⟶ y) [Flat (p.map s).left]
    [Surjective (p.map s).left] [LocallyOfFinitePresentation (p.map s).left] {e x : Γ(L.obj b, ⊤)}
    (he : IsGenerator (L.obj b) e)
    (hx : ∀ {z : Y} (f g : z ⟶ b), f ≫ s = g ≫ s → restrictSection L f x = restrictSection L g x) :
    ∃! x' : Γ(L.obj y, ⊤), restrictSection L s x' = x := by
  obtain ⟨c, h⟩ := FrameCocycle.exists_isFrame hL he
  obtain ⟨r, hr⟩ := (he ⊤ le_rfl).2 x
  simp only [res_self] at hr
  have hiso := h.isIso_toLine s (𝟙 b) hL
  have hbij : Function.Bijective ((h.toLine s (𝟙 b) hL).app ⊤) := by
    have : IsIso ((h.toLine s (𝟙 b) hL).app ⊤) :=
      Scheme.Modules.Hom.isIso_iff_isIso_app.1 inferInstance ⊤
    exact ConcreteCategory.bijective_of_isIso _
  let F : (c.unitCocycle s (𝟙 b)).sections ⊤ := ⟨r, c.mem_sections_of_lifts fun {z} f g hfg hf hg =>
    (isGenerator_restrictSection hL f he).smul_injective (by
      have h1 := hx f g hfg
      rw [← hr, restrictSection_smul, restrictSection_smul, h.restrict_eq f g, smul_smul] at h1
      rw [Category.comp_id, Category.comp_id, mul_comm]
      exact (congrArg (· • _) (Scheme.value_top _ hf r)).trans (h1.trans
        (congrArg (fun t => (t * _) • _) (Scheme.value_top _ hg r)).symm))⟩
  have hF {x' : Γ(L.obj y, ⊤)} : restrictSection L s x' = x ↔ (h.toLine s (𝟙 b) hL).app ⊤ x' =
      (c.unitCocycle s (𝟙 b)).toSection F := by
    rw [h.toLine_app]
    refine Iff.trans ?_ (h.coord_top_eq_iff hL).symm
    rw [restrictSection_id hL]
    exact ⟨fun h' => hr.trans h'.symm, fun h' => h'.symm.trans hr⟩
  obtain ⟨x', hx'⟩ := hbij.2 ((c.unitCocycle s (𝟙 b)).toSection F)
  exact ⟨x', hF.2 hx', fun x'' h' => hbij.1 ((hF.1 h').trans hx'.symm)⟩

open FrameCocycle in
/-- **Global sections from an atlas**: a section at the atlas with the same inverse images along any
two maps comes from exactly one global section. -/
theorem existsUnique_mem_sections (ha : p.IsSchematicAt (@Smooth ⊓ @Surjective) a)
    {e x : Γ(L.obj a, ⊤)} (he : IsGenerator (L.obj a) e)
    (hx : ∀ {z : Y} (f g : z ⟶ a), restrictSection L f x = restrictSection L g x) :
    ∃! σ, σ ∈ L.sections ∧ σ a = x := by
  have hdesc (y : Y) : ∃! x' : Γ(L.obj y, ⊤),
      restrictSection L (proj ha y) x' = restrictSection L (frame ha y) x :=
    existsUnique_restrictSection_eq hL _ (isGenerator_restrictSection hL (frame ha y) he)
      fun f g _ => by rw [← restrictSection_comp _ hL, ← restrictSection_comp _ hL]; exact hx _ _
  choose σ hσ hσ' using hdesc
  refine ⟨σ, ⟨mem_sections_iff.2 fun {y' y} f => hσ' y' _ ?_, (hσ' a x (hx _ _)).symm⟩,
    fun τ ⟨hτ, hτa⟩ => funext fun y => hσ' y _ ?_⟩
  · dsimp only
    rw [← restrictSection_comp _ hL, ← coverMap_proj, restrictSection_comp _ hL, hσ,
      ← restrictSection_comp _ hL, coverMap_frame]
  · dsimp only
    rw [← hτa, mem_sections_iff.1 hτ, mem_sections_iff.1 hτ]

end StackModule

end AlgebraicGeometry
