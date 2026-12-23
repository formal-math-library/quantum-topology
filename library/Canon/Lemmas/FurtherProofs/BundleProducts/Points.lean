/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicGeometry.SmoothGeometricallyReduced
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Atlas
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.PieceFrames
import Canon.Lemmas.FurtherProofs.BundleProducts.Basic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Sections of line bundles at points

On a smooth stack over an algebraically closed field sections of line bundles are determined at the
points of the stack, and generators over charts that agree at the points trivialise a line bundle.

## Main results

* `AlgebraicGeometry.StackModule.eq_zero_of_points`
* `AlgebraicGeometry.StackModule.nonempty_iso_const_of_points`
-/

noncomputable section

universe u v w

open CategoryTheory Limits StatementNotions
open AlgebraicGeometry.Scheme.Modules hiding pullback

namespace AlgebraicGeometry

/-- A function on an open part of a smooth scheme that vanishes at all points is zero. -/
theorem Scheme.eq_zero_of_forall_value {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] {U : X.Opens} {r : Γ(X, U)}
    (h : ∀ (x : Spec (.of k) ⟶ X) (hx : ⊤ ≤ x ⁻¹ᵁ U), x ≫ f = 𝟙 _ → x.value hx r = 0) :
    r = 0 := by
  have := isReduced_of_smooth f
  have := LocallyOfFiniteType.jacobsonSpace f
  refine (basicOpen_eq_bot_iff r).1 ?_
  by_contra hne
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints (Z := (X.basicOpen r : Set X))
    (Set.nonempty_iff_ne_empty.2 fun h0 ↦ hne (TopologicalSpace.Opens.ext h0))
    (X.basicOpen r).isOpen.isLocallyClosed
  obtain ⟨⟨p, hp⟩, hpx⟩ := (pointEquivClosedPoint f).surjective ⟨x, hxc⟩
  have hpx' (y : Spec (.of k)) : p y ∈ X.basicOpen r := by
    rw [Subsingleton.elim y (IsLocalRing.closedPoint k)]
    exact (show p (IsLocalRing.closedPoint k) = x from congrArg Subtype.val hpx).symm ▸ hx
  have h0 := h p (fun y _ ↦ X.basicOpen_le r (hpx' y)) hp
  have h1 := Scheme.basicOpen_appLE p ⊤ U (fun y _ ↦ X.basicOpen_le r (hpx' y)) r
  rw [show p.appLE U ⊤ _ r = 0 from h0, Scheme.basicOpen_zero] at h1
  exact (h1.ge ⟨trivial, hpx' (IsLocalRing.closedPoint k)⟩ :)

open Functor.IsFiberedInGroupoids in
/-- A point of the base of an object is the base of an object. -/
theorem exists_hom_of_point {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {p : Y ⥤ Over B}
    [p.IsFiberedInGroupoids] {y : Y} (x : B ⟶ (p.obj y).left) (hx : x ≫ (p.obj y).hom = 𝟙 _) :
    ∃ (z : Y) (f : z ⟶ y), IsIso (p.obj z).hom ∧ (p.map f).left = (p.obj z).hom ≫ x := by
  let q : Over.mk (𝟙 B) ⟶ p.obj y := Over.homMk x hx
  refine ⟨restrict p y q, restrictMap p y q, ?_, ?_⟩
  · rw [restrict_obj p y q]
    exact inferInstanceAs (IsIso (𝟙 B))
  · rw [map_restrictMap, Over.comp_left]
    refine congrArg (· ≫ x) ?_
    rw [← Over.w (eqToHom (restrict_obj p y q))]
    exact (Category.comp_id _).symm

/-- A function on an open part of a smooth base that vanishes at all points of the stack is zero. -/
theorem eq_zero_of_forall_hom {k : Type u} [Field k] [IsAlgClosed k] {Y : Type w} [Category.{v} Y]
    {p : Y ⥤ Over (Spec (CommRingCat.of k))} [p.IsFiberedInGroupoids] {y : Y}
    [Smooth (p.obj y).hom] {U : (p.obj y).left.Opens} {r : Γ((p.obj y).left, U)}
    (h : ∀ (z : Y) (f : z ⟶ y) (hf : ⊤ ≤ (p.map f).left ⁻¹ᵁ U), IsIso (p.obj z).hom →
      (p.map f).left.value hf r = 0) : r = 0 := by
  refine Scheme.eq_zero_of_forall_value (p.obj y).hom fun x hx hxk ↦ ?_
  obtain ⟨z, f, hz, hf⟩ := exists_hom_of_point x hxk
  have h0 := h z f (hf ▸ Scheme.top_le_of_comp hx _) hz
  rw [Scheme.value_congr hf _ (Scheme.top_le_of_comp hx _), ← Scheme.appTop_value _ _ hx] at h0
  have : IsIso (p.obj z).hom.appTop := inferInstanceAs (IsIso (Scheme.Γ.map (p.obj z).hom.op))
  exact (ConcreteCategory.bijective_of_isIso (p.obj z).hom.appTop).1 (h0.trans (map_zero _).symm)

namespace StackModule

variable {k : Type u} [Field k] {Y : Type w} [Category.{v} Y]
  {p : Y ⥤ Over (Spec (CommRingCat.of k))} {L : StackModule p} (hL : L.IsLineBundle)

include hL

/-- A section of a line bundle is zero if its functions for local generators are. -/
theorem eq_zero_of_generators {y : Y} {s : Γ(L.obj y, ⊤)}
    (h : ∀ (U : (p.obj y).left.Opens) (g : Γ(L.obj y, U)), IsGenerator (L.obj y) g →
      ∀ r : Γ((p.obj y).left, U), r • g = (L.obj y).res le_top s → r = 0) : s = 0 := by
  refine eq_of_nhds_res_eq fun x _ ↦ ?_
  obtain ⟨U, hx, g, hg⟩ :=
    (StatementNotions.isInvertible_of_rank_one (hL.isLocallyFree y)).exists_isGenerator x
  obtain ⟨r, hr⟩ := (hg U le_rfl).2 ((L.obj y).res le_top s)
  simp only [res_self] at hr
  exact ⟨U, le_top, hx, by
    rw [← hr, h U g hg r hr, zero_smul]
    exact (map_zero _).symm⟩

/-- A section of a line bundle whose inverse image along a smooth surjection is zero is zero. -/
theorem eq_zero_of_restrictSection {z y : Y} (f : z ⟶ y) [Flat (p.map f).left]
    [Surjective (p.map f).left] [LocallyOfFinitePresentation (p.map f).left] {s : Γ(L.obj y, ⊤)}
    (h : restrictSection L f s = 0) : s = 0 := by
  refine eq_zero_of_generators hL fun U g hg r hr ↦ Scheme.app_injective (p.map f).left U ?_
  rw [map_zero, Scheme.Hom.app_eq_appLE]
  refine (isGenerator_pullSection le_rfl hL hg (f := f)).smul_injective ?_
  rw [← pullSection_smul, hr, pullSection_res, ← res_restrictSection, h, zero_smul]
  exact map_zero _

/-- A section of a line bundle on a smooth scheme is zero if it is at all points. -/
theorem eq_zero_of_hom [IsAlgClosed k] [p.IsFiberedInGroupoids] {y : Y} [Smooth (p.obj y).hom]
    {s : Γ(L.obj y, ⊤)}
    (h : ∀ (z : Y) (f : z ⟶ y), IsIso (p.obj z).hom → restrictSection L f s = 0) : s = 0 := by
  refine eq_zero_of_generators hL fun U g hg r hr ↦ eq_zero_of_forall_hom fun z f hf hz ↦ ?_
  refine (isGenerator_pullSection hf hL hg (f := f)).smul_injective ?_
  refine (pullSection_smul hf r g).symm.trans ?_
  rw [hr, pullSection_res, ← res_restrictSection, h z f hz, zero_smul]
  exact map_zero _

end StackModule

section Points

variable {k : Type u} [Field k] {Y : Type w} [Category.{u} Y]
  {p : Y ⥤ Over (Spec (CommRingCat.of k))} [p.IsStackInGroupoids (Scheme.etaleTopology.over _)]
  {I : Type u} {x : I → Y}

/-- **An atlas from smooth charts**: their disjoint union. -/
theorem IsSmoothCover.exists_atlas (hx : IsSmoothCover p x) :
    ∃ (a : Y) (m : ∀ i, x i ⟶ a), Functor.IsDisjointCover (fun i ↦ (p.map (m i)).left) ∧
      p.IsSchematicAt (@Smooth ⊓ @Surjective) a ∧ Smooth (p.obj a).hom := by
  obtain ⟨a, m, hm, ha⟩ := Functor.exists_smoothAtlas ‹_› hx.exists_hom hx.isSchematicAt
  refine ⟨a, m, hm, ha, ?_⟩
  have : IsZariskiLocalAtSource @Smooth :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth)
    (Scheme.Cover.mkOfCovers I _ (fun i ↦ (p.map (m i)).left) hm.exists_mem hm.isOpenImmersion)]
  intro i
  change Smooth ((p.map (m i)).left ≫ (p.obj a).hom)
  rw [Over.w (p.map (m i))]
  exact hx.smooth i

variable [IsAlgClosed k] {L : StackModule p}

open FrameCocycle

namespace StackModule

/-- **Sections of a line bundle are determined at the points** of a smooth stack. -/
theorem eq_zero_of_points (hx : IsSmoothCover p x) (hL : L.IsLineBundle) {σ : ∀ y, Γ(L.obj y, ⊤)}
    (hσ : σ ∈ L.sections) (h : ∀ y, IsIso (p.obj y).hom → σ y = 0) : σ = 0 := by
  obtain ⟨a, -, -, ha, ha'⟩ := hx.exists_atlas
  have hσa : σ a = 0 := eq_zero_of_hom hL fun z f hz ↦ (mem_sections_iff.1 hσ f).trans (h z hz)
  refine funext fun y ↦ eq_zero_of_restrictSection hL (proj ha y) ?_
  rw [mem_sections_iff.1 hσ, ← mem_sections_iff.1 hσ (frame ha y), hσa]
  exact map_zero (L.pullSection (frame ha y) (U := ⊤) (V := ⊤) le_rfl)

/-- **Generators over the charts that agree at the points** trivialise a line bundle. -/
theorem nonempty_iso_const_of_points (hx : IsSmoothCover p x) (hL : L.IsLineBundle)
    (e : ∀ i, Γ(L.obj (x i), ⊤)) (he : ∀ i, IsGenerator (L.obj (x i)) (e i))
    (h : ∀ z, IsIso (p.obj z).hom → ∀ (i j : I) (f : z ⟶ x i) (g : z ⟶ x j),
      restrictSection L f (e i) = restrictSection L g (e j)) :
    Nonempty (L ≅ const p (structureModule (Spec (CommRingCat.of k)))) := by
  obtain ⟨a, m, hm, ha, ha'⟩ := hx.exists_atlas
  obtain ⟨e₀, he₀⟩ := exists_restrictSection_eq m hm e
  have hgen : IsGenerator _ e₀ := isGenerator_of_restrictSection hL fun s ↦ by
    obtain ⟨i, t, ht⟩ := hm.exists_mem s
    exact ⟨x i, m i, hm.isOpenImmersion i, ⟨t, ht⟩, he₀ i ▸ he i⟩
  obtain ⟨c, hc⟩ := exists_isFrame hL hgen
  have hc1 : c = 1 := by
    have hsm : Smooth (p.obj (cover ha a)).hom := by
      rw [← Over.w (p.map (proj ha a))]
      infer_instance
    refine eq_of_unit_eq ha (Units.ext (sub_eq_zero.1 (eq_zero_of_forall_hom fun z f hf hz ↦ ?_)))
    have : Subsingleton (p.obj z).left := (p.obj z).hom.homeomorph.subsingleton
    have key (q : z ⟶ a) : ∃ (i : I) (l : z ⟶ x i), l ≫ m i = q := by
      let s : (p.obj z).left := (inv (p.obj z).hom) (IsLocalRing.closedPoint k)
      obtain ⟨i, t, ht⟩ := hm.exists_mem ((p.map q).left s)
      have := hm.isOpenImmersion i
      obtain ⟨l, hl⟩ := Functor.exists_lift_of_range_subset (p := p) (m i) q (by
        rintro _ ⟨s', rfl⟩
        exact ⟨t, by rw [ht, Subsingleton.elim s s']⟩)
      exact ⟨i, l, hl⟩
    obtain ⟨i, l, hl⟩ := key (f ≫ frame ha a)
    obtain ⟨j, l', hl'⟩ := key (f ≫ proj ha a)
    have hr : restrictSection L (f ≫ proj ha a) e₀ = restrictSection L (f ≫ frame ha a) e₀ := by
      rw [← hl, ← hl', restrictSection_comp _ hL, restrictSection_comp _ hL, he₀, he₀, h z hz]
    rw [map_sub, sub_eq_zero, Scheme.value_top, c.map_unit, Scheme.value_top, map_unit]
    refine (isGenerator_restrictSection hL (f ≫ frame ha a) hgen).smul_injective ?_
    rw [← hc.restrict_eq, hr]
    exact (one_smul _ _).symm
  obtain ⟨φ, -⟩ := (hc1 ▸ hc).exists_iso ha hL (isFrame_const p a)
    (isLineBundle_const _ (isLocallyFreeOfRank_one_structureModule _))
  exact ⟨φ⟩

end StackModule

end Points

end AlgebraicGeometry
