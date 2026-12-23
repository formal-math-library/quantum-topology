/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Disjoint
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.PullbackSection
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Frames

/-!
# Sections of line bundles on a stack and disjoint unions

## Main results

* `AlgebraicGeometry.StackModule.exists_restrictSection_eq`: sections on the pieces of a disjoint
  union glue.
* `AlgebraicGeometry.StackModule.isGenerator_of_restrictSection`: so do generators.
-/

universe u v w

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry

open Functor Functor.IsFiberedInGroupoids StatementNotions
open Scheme.Modules hiding pullback

/-- Functions that agree on an open cover by schemes agree. -/
theorem Scheme.eq_of_appTop_eq {X : Scheme.{u}} {r s : Γ(X, ⊤)}
    (h : ∀ x : X, ∃ (T : Scheme.{u}) (j : T ⟶ X) (_ : IsOpenImmersion j), x ∈ Set.range j ∧
      j.appTop r = j.appTop s) : r = s := by
  refine TopCat.Presheaf.section_ext X.sheaf ⊤ r s fun x _ => ?_
  obtain ⟨T, j, hj, ⟨t, rfl⟩, h⟩ := h x
  refine (ConcreteCategory.bijective_of_isIso (j.stalkMap t)).1 ?_
  refine (j.germ_stalkMap_apply ⊤ t trivial r).trans (Eq.trans ?_
    (j.germ_stalkMap_apply ⊤ t trivial s).symm)
  exact congrArg _ h

/-- If a multiple of a generator is a generator, the factor is a unit. -/
theorem Scheme.Modules.IsGenerator.isUnit_of_smul {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    {e : Γ(M, U)} {r : Γ(X, U)} (he : IsGenerator M e) (h : IsGenerator M (r • e)) : IsUnit r := by
  obtain ⟨s, hs⟩ := (h U le_rfl).2 e
  simp only [res_self, smul_smul] at hs
  exact .of_mul_eq_one_right s (he.smul_injective (hs.trans (one_smul _ _).symm))

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {p : Y ⥤ Over B} {a : Y}
  {L : StackModule p} (hL : L.IsLineBundle)

/-- Each point of the base of an object in an open set has an affine neighbourhood there which is the
base of an object. -/
theorem exists_isAffine_mem [p.IsFiberedInGroupoids] (y : Y) {s : (p.obj y).left}
    {U : (p.obj y).left.Opens} (hs : s ∈ U) :
    ∃ (z : Y) (k : z ⟶ y), IsAffine (p.obj z).left ∧ IsOpenImmersion (p.map k).left ∧
      s ∈ Set.range (p.map k).left ∧ Set.range (p.map k).left ⊆ U := by
  obtain ⟨V, hV, hsV, hVU⟩ := exists_isAffineOpen_mem_and_subset hs
  let f : Over.mk (V.ι ≫ (p.obj y).hom) ⟶ p.obj y := Over.homMk V.ι
  have : IsAffine V.toScheme := hV
  let ε : (p.obj (restrict p y f)).left ≅ V.toScheme :=
    (Over.forget B).mapIso (eqToIso (restrict_obj p y f))
  have hk : (p.map (restrictMap p y f)).left = ε.hom ≫ V.ι :=
    congrArg CommaMorphism.left (map_restrictMap p y f)
  have hr : Set.range (p.map (restrictMap p y f)).left = V := by
    rw [hk, ← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_comp_of_isIso, V.opensRange_ι]
  refine ⟨_, restrictMap p y f, .of_isIso ε.hom, ?_, hr ▸ hsV, hr ▸ hVU⟩
  rw [hk]
  infer_instance

namespace StackModule

/-- Sections on the pieces of a disjoint union glue. -/
theorem exists_restrictSection_eq {I : Type u} {x : I → Y} (m : ∀ i, x i ⟶ a)
    (hm : IsDisjointCover fun i => (p.map (m i)).left) (e : ∀ i, Γ(L.obj (x i), ⊤)) :
    ∃ e₀ : Γ(L.obj a, ⊤), ∀ i, restrictSection L (m i) e₀ = e i := by
  have := hm.isOpenImmersion
  let V (i : I) : (p.obj a).left.Opens := (p.map (m i)).left.opensRange
  have hV (i : I) : ⊤ ≤ (p.map (m i)).left ⁻¹ᵁ V i := fun t _ => ⟨t, rfl⟩
  have hbij (i : I) : Function.Bijective (L.pullSection (m i) (hV i)) := by
    have : IsIso ((L.map (m i)).app ⊤) := Scheme.Modules.Hom.isIso_iff_isIso_app.1 inferInstance ⊤
    exact (ConcreteCategory.bijective_of_isIso ((L.map (m i)).app ⊤)).comp
      (bijective_pullbackSection_of_isOpenImmersion _ _ (hV i)
        (Scheme.Hom.image_top_eq_opensRange _))
  choose s hs using fun i => (hbij i).2 (e i)
  obtain ⟨e₀, he₀, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨(L.obj a).presheaf, (L.obj a).isSheaf⟩ V
    ⊤ (fun i => homOfLE le_top) (fun t _ => Opens.mem_iSup.2 (hm.exists_mem t)) s fun i j => by
      obtain rfl | hij := eq_or_ne i j
      · rfl
      · refine TopCat.Sheaf.eq_of_locally_eq' ⟨(L.obj a).presheaf, (L.obj a).isSheaf⟩
          (fun t : Empty => t.elim) _ (fun t => t.elim) (fun t ht => ?_) _ _ fun t => t.elim
        obtain ⟨⟨t₁, h₁⟩, t₂, h₂⟩ := ht
        exact (hij (hm.eq_of_mem (h₁.trans h₂.symm))).elim
  refine ⟨e₀, fun i => ?_⟩
  rw [← hs i, ← show (L.obj a).res le_top e₀ = s i from he₀ i]
  exact (StackModule.pullSection_res (hV i) le_top e₀).symm

include hL

/-- A section that generates on an open cover generates. -/
theorem isGenerator_of_restrictSection {e : Γ(L.obj a, ⊤)}
    (h : ∀ s : (p.obj a).left, ∃ (z : Y) (k : z ⟶ a), IsOpenImmersion (p.map k).left ∧
      s ∈ Set.range (p.map k).left ∧ IsGenerator (L.obj z) (restrictSection L k e)) :
    IsGenerator (L.obj a) e := by
  refine isGenerator_of_locally fun s => ?_
  obtain ⟨z, k, hk, ⟨t, rfl⟩, h⟩ := h s
  obtain ⟨U, ht, g, hg⟩ := (StatementNotions.isInvertible_of_rank_one
    (hL.isLocallyFree a)).exists_isGenerator ((p.map k).left t)
  let W : (p.obj a).left.Opens := U ⊓ (p.map k).left.opensRange
  obtain ⟨r, hr⟩ := hg W inf_le_left |>.2 ((L.obj a).res le_top e)
  refine ⟨W, ⟨ht, ⟨t, rfl⟩⟩, hr ▸ (hg.res inf_le_left).smul ?_⟩
  have h1 := congrArg (L.pullSection k (le_refl ((p.map k).left ⁻¹ᵁ W))) hr
  rw [pullSection_smul, pullSection_res, pullSection_res] at h1
  have h2 : IsUnit ((p.map k).left.app W r) := by
    rw [Scheme.Hom.app_eq_appLE]
    refine (isGenerator_pullSection ((p.map k).left.preimage_mono inf_le_left) hL hg).isUnit_of_smul
      ?_
    rw [h1, ← res_restrictSection]
    exact h.res le_top
  have : IsIso ((p.map k).left.app W) := (p.map k).left.isIso_app W inf_le_right
  exact (isUnit_map_iff ((p.map k).left.app W).hom r).1 h2

end StackModule

end AlgebraicGeometry
