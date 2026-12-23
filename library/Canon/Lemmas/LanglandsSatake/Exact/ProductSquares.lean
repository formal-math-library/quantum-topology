/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.AlgebraicGeometry.Morphisms.Basic
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

/-!
# Cartesian squares of products and spectra over a field

In a category with binary products the product of a map with an identity is cartesian over the
second projections. The spectrum of an algebra is regarded as a scheme over the field.

## Main results

* `LanglandsSatake.parameterSpace`: the spectrum of an algebra over `k`.
* `LanglandsSatake.isPullback_prod_map_id`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace LanglandsSatake

/-- The product with an identity is cartesian over the second projections. -/
theorem isPullback_prod_map_id {C : Type*} [Category C] [HasBinaryProducts C] (A : C) {B B' : C}
    (g : B' ⟶ B) : IsPullback (prod.map (𝟙 A) g) prod.snd prod.snd g := by
  refine ⟨⟨prod.map_snd _ _⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => prod.lift (s.fst ≫ prod.fst) s.snd) (fun s => ?_) (fun s => prod.lift_snd _ _)
    fun s m h₁ h₂ => ?_⟩⟩
  · apply Limits.prod.hom_ext
    · rw [Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst]
    · rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.lift_snd]
      exact s.condition.symm
  · apply Limits.prod.hom_ext
    · rw [prod.lift_fst, ← h₁]; simp
    · rw [prod.lift_snd, ← h₂]

/-- The spectrum of an algebra, over `k`. -/
abbrev parameterSpace {k : Type u} [Field k] (K : Type u) [CommRing K] [Algebra k K] :
    Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))

end LanglandsSatake

end
