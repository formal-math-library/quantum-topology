/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.Gray.RealisationFunctor
import Canon.Lemmas.FurtherNotions.GrayDuals.Comparison

/-!
# Comparisons of Gray categories preserve evaluations and coevaluations

Two linear Gray categories with duals that are compared with the same operations are compared with
each other.  This comparison carries the evaluation and the coevaluation of a 2-morphism to those of
its image.

## Main results

* `FurtherNotions.GrayDuals.comparison_map_adj`: the evaluation and the coevaluation of the image.
-/

universe w v u u₀ uk

open CategoryTheory Bicategory DefectTQFT FurtherTheory.GrayComparison

namespace FurtherNotions.GrayDuals

/-- The evaluation and the coevaluation of a 2-morphism depend on the 2-morphism alone. -/
theorem adj_congr {G : GrayCategory.{w, v, u, u₀}} (D : G.Duals) {a a' b b' : G.Obj} (ha : a = a')
    (hb : b = b') {f g : G.Hom a b} {f' g' : G.Hom a' b'} (hf : HEq f f') (hg : HEq g g')
    {X : f ⟶ g} {X' : f' ⟶ g'} (hX : HEq X X') :
    HEq ((D.pivotal a b).adj X).counit ((D.pivotal a' b').adj X').counit ∧
      HEq ((D.pivotal a b).adj X).unit ((D.pivotal a' b').adj X').unit := by
  subst ha hb
  cases hf
  cases hg
  cases hX
  exact ⟨HEq.rfl, HEq.rfl⟩

/-- The comparison of two linear Gray categories with duals along the same operations carries the
evaluation and the coevaluation of a 2-morphism to those of its image. -/
theorem comparison_map_adj {k : Type uk} [Field k] {O : GrayDualOperations.{w, v, u, u₀} k False}
    (R S : Comparison O) {a b : R.G.Obj} {f g : R.G.Hom a b} (X : f ⟶ g) :
    HEq (((comparison R.toRealisation S.toRealisation).mapHom a b).map₂
        ((R.duals.pivotal a b).adj X).counit)
      ((S.duals.pivotal _ _).adj
        (((comparison R.toRealisation S.toRealisation).mapHom a b).map X)).counit ∧
      HEq (((comparison R.toRealisation S.toRealisation).mapHom a b).map₂
        ((R.duals.pivotal a b).adj X).unit)
      ((S.duals.pivotal _ _).adj
        (((comparison R.toRealisation S.toRealisation).mapHom a b).map X)).unit := by
  obtain ⟨x, rfl⟩ := R.e₀.surjective a
  obtain ⟨y, rfl⟩ := R.e₀.surjective b
  obtain ⟨p, rfl⟩ := R.e₁.surjective f
  obtain ⟨q, rfl⟩ := R.e₁.surjective g
  obtain ⟨U, rfl⟩ := R.e₂.surjective X
  have h := adj_congr S.duals (congrArg S.e₀ (R.e₀.symm_apply_apply x)).symm
    (congrArg S.e₀ (R.e₀.symm_apply_apply y)).symm
    (mapHom_obj R.toRealisation S.toRealisation rfl rfl HEq.rfl).symm
    (mapHom_obj R.toRealisation S.toRealisation rfl rfl HEq.rfl).symm
    (mapHom_map R.toRealisation S.toRealisation rfl rfl HEq.rfl HEq.rfl (HEq.refl (R.e₂ U))).symm
  have hd : R.e₂ (O.comp₂ U (O.dagger U)) = R.e₂ U ≫ (R.duals.pivotal _ _).dual (R.e₂ U) := by
    rw [R.map_comp₂, R.map_dagger]
  have hd' : R.e₂ (O.comp₂ (O.dagger U) U) = (R.duals.pivotal _ _).dual (R.e₂ U) ≫ R.e₂ U := by
    rw [R.map_comp₂, R.map_dagger]
  exact ⟨(mapHom_map₂ R.toRealisation S.toRealisation rfl rfl HEq.rfl HEq.rfl (heq_of_eq hd)
      (heq_of_eq (R.map_id₂ p)) (R.map_ev U)).trans ((S.map_ev U).trans h.1),
    (mapHom_map₂ R.toRealisation S.toRealisation rfl rfl HEq.rfl HEq.rfl
      (heq_of_eq (R.map_id₂ q)) (heq_of_eq hd') (R.map_coev U)).trans ((S.map_coev U).trans h.2)⟩

end FurtherNotions.GrayDuals
