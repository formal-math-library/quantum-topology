/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Equation
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Pieces
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Powers

/-!
# Frames from the pieces of an atlas

Let the atlas of a stack be a disjoint union.  Generators of a line bundle on the pieces which
change like a regular function on the atlas form a frame that changes by the cocycle of this
function.

## Main results

* `AlgebraicGeometry.FrameCocycle.exists_isGenerator_of_pieces`
-/

universe u w

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.FrameCocycle

open Functor Functor.IsFiberedInGroupoids StatementNotions
open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{u} Y] {p : Y ⥤ Over B} {a : Y}
  (ha : p.IsSchematicAt (@Smooth ⊓ @Surjective) a)

include ha in
/-- A cocycle is determined by its unit on the product of the atlas with itself. -/
theorem eq_of_unit_eq {c c' : FrameCocycle p a}
    (h : c.unit (frame ha a) (proj ha a) = c'.unit (frame ha a) (proj ha a)) : c = c' :=
  FrameCocycle.ext fun {z} f g => Units.ext (by
    have h1 := c.map_unit (coverLift ha f g) (frame ha a) (proj ha a)
    rw [h, c'.map_unit, coverLift_frame, coverLift_proj] at h1
    exact h1.symm)

variable [p.IsFiberedInGroupoids]

include ha in
/-- **A frame over the atlas from frames over its pieces** that change like a function. -/
theorem exists_isGenerator_of_pieces {I : Type u} {x : I → Y} (m : ∀ i, x i ⟶ a)
    (hm : IsDisjointCover fun i => (p.map (m i)).left) {f : Γ((p.obj a).left, ⊤)}
    (hf : Scheme.IsRegularFunction f) {c : FrameCocycle p a}
    (hc : ∀ {z : Y} (g g' : z ⟶ a),
      (p.map g).left.appTop f = (c.unit g g').val * (p.map g').left.appTop f)
    {L : StackModule p} (hL : L.IsLineBundle) {e : ∀ i, Γ(L.obj (x i), ⊤)}
    (he : ∀ i, IsGenerator _ (e i))
    (he' : ∀ (i j : I) {z : Y} [IsAffine (p.obj z).left] (g : z ⟶ x i) (g' : z ⟶ x j),
      ∃ u : Γ((p.obj z).left, ⊤)ˣ,
        restrictSection L g (e i) = u.val • restrictSection L g' (e j) ∧
        (p.map (g ≫ m i)).left.appTop f = u.val * (p.map (g' ≫ m j)).left.appTop f) :
    ∃ e₀ : Γ(L.obj a, ⊤), IsGenerator _ e₀ ∧ ∀ {z : Y} (g g' : z ⟶ a),
      restrictSection L g e₀ = (c.unit g g').val • restrictSection L g' e₀ := by
  obtain ⟨e₀, he₀⟩ := StackModule.exists_restrictSection_eq m hm e
  have hgen : IsGenerator _ e₀ := StackModule.isGenerator_of_restrictSection hL fun s => by
    obtain ⟨i, t, ht⟩ := hm.exists_mem s
    exact ⟨x i, m i, hm.isOpenImmersion i, ⟨t, ht⟩, he₀ i ▸ he i⟩
  obtain ⟨c', h⟩ := exists_isFrame hL hgen
  have hcc' : c'⁻¹ = c := by
    refine eq_of_unit_eq ha (Units.ext ((hf.appTop (p.map (proj ha a)).left).eq_of_mul_eq ?_))
    rw [← hc]
    refine Scheme.eq_of_appTop_eq fun s => ?_
    obtain ⟨i, t, ht⟩ := hm.exists_mem ((p.map (frame ha a)).left s)
    obtain ⟨j, t', ht'⟩ := hm.exists_mem ((p.map (proj ha a)).left s)
    have hi := hm.isOpenImmersion i
    have hj := hm.isOpenImmersion j
    obtain ⟨z, k, hz, hk, hs, hkr⟩ := exists_isAffine_mem (cover ha a) (s := s)
      (U := (p.map (frame ha a)).left ⁻¹ᵁ (p.map (m i)).left.opensRange ⊓
        (p.map (proj ha a)).left ⁻¹ᵁ (p.map (m j)).left.opensRange) ⟨⟨t, ht⟩, ⟨t', ht'⟩⟩
    have hrange (i : I) (q : cover ha a ⟶ a)
        (h : ∀ s ∈ Set.range (p.map k).left, (p.map q).left s ∈ Set.range (p.map (m i)).left) :
        Set.range (p.map (k ≫ q)).left ⊆ Set.range (p.map (m i)).left := by
      rintro _ ⟨t, rfl⟩
      rw [p.map_comp, Over.comp_left, Scheme.Hom.comp_apply]
      exact h _ ⟨t, rfl⟩
    obtain ⟨l, hl⟩ := exists_lift_of_range_subset (m i) (k ≫ frame ha a)
      (hrange i _ fun s hs => (hkr hs).1)
    obtain ⟨l', hl'⟩ := exists_lift_of_range_subset (m j) (k ≫ proj ha a)
      (hrange j _ fun s hs => (hkr hs).2)
    obtain ⟨u, hu, huf⟩ := he' i j l l'
    rw [← he₀, ← he₀, ← restrictSection_comp _ hL, ← restrictSection_comp _ hL, hl, hl'] at hu
    rw [hl, hl'] at huf
    have hcu : c'⁻¹.unit (k ≫ frame ha a) (k ≫ proj ha a) = u := by
      refine (c'.unit_symm (k ≫ frame ha a) (k ≫ proj ha a)).symm.trans (Units.ext
        ((isGenerator_restrictSection hL (k ≫ proj ha a) hgen).smul_injective ?_))
      rw [← h.restrict_eq, hu]
    have map_comp (g : cover ha a ⟶ a) : (p.map k).left.appTop ((p.map g).left.appTop f) =
        (p.map (k ≫ g)).left.appTop f := by
      rw [p.map_comp, Over.comp_left, Scheme.Hom.comp_appTop]
      rfl
    refine ⟨_, (p.map k).left, hk, hs, ?_⟩
    rw [map_mul, map_unit, map_comp, map_comp, hcu, huf]
  refine ⟨e₀, hgen, fun g g' => ?_⟩
  rw [← hcc', h.restrict_eq g' g, c'.unit_symm]
  rfl

end AlgebraicGeometry.FrameCocycle
