import Canon.Lemmas.FurtherNotions.GrayDuals.Adjunctions

/-!
# Two Gray categories with the same operations with duals are isomorphic

Two linear Gray categories with duals that are compared with the same operations are compared with
each other, and this preserves the duals.

## Main results

* `FurtherTheory.GrayComparison.comparison_preservesDuals`: it carries sharps, daggers with their
  evaluations and coevaluations, folds and triangulators to one another.
-/

universe w v u u₀ uk

open CategoryTheory Bicategory DefectTQFT

namespace FurtherTheory.GrayComparison

section Congr

variable {G : GrayCategory.{w, v, u, u₀}} (E : G.Duals) {a a' b b' : G.Obj} (ha : a = a')
  (hb : b = b') {f g : G.Hom a b} {f' g' : G.Hom a' b'} (hf : HEq f f')
include ha hb hf

/-- Equal 2-morphisms have equal daggers. -/
theorem dual_congr (hg : HEq g g') {X : f ⟶ g} {X' : f' ⟶ g'} (hX : HEq X X') :
    HEq ((E.pivotal a b).dual X) ((E.pivotal a' b').dual X') := by
  subst ha hb; cases hf; cases hg; cases hX; rfl

/-- Equal 1-morphisms have equal sharps. -/
theorem sharp_congr : HEq (E.sharp f) (E.sharp f') := by
  subst ha hb; cases hf; rfl

/-- Equal 1-morphisms have equal folds. -/
theorem fold_congr : HEq (E.fold f) (E.fold f') := by
  subst ha hb; cases hf; rfl

/-- Equal 1-morphisms have equal Z-shaped 2-morphisms. -/
theorem zorro_congr : HEq (G.zorro E.pivotal E.sharp E.fold E.sharp_sharp f)
    (G.zorro E.pivotal E.sharp E.fold E.sharp_sharp f') := by
  subst ha hb; cases hf; rfl

/-- Equal 1-morphisms have equal triangulators. -/
theorem triangulator_congr : HEq (E.triangulator f).hom (E.triangulator f').hom := by
  subst ha hb; cases hf; rfl

end Congr

variable {k : Type uk} [Field k] {O : GrayDualOperations.{w, v, u, u₀} k False}
  (R S : FurtherNotions.GrayDuals.Comparison O)

/-- The identity 1-morphism, read in the operations. -/
theorem id_heq₁ {O : GrayOperations.{w, v, u, u₀} k False} (R : O.Realisation) (a : R.G.Obj) :
    HEq (R.e₁ (O.id₁ (R.e₀.symm a))) (R.G.id a) := by
  rw [R.map_id₁, R.e₀.apply_symm_apply]

/-- The comparison of two linear Gray categories with duals along the same operations preserves the
duals. -/
theorem comparison_preservesDuals :
    (comparison R.toRealisation S.toRealisation).PreservesDuals R.duals S.duals where
  pivotal a b := fun {f g} X => by
    refine eq_of_heq ((mapHom_map R.toRealisation S.toRealisation (R.e₀.apply_symm_apply a)
      (R.e₀.apply_symm_apply b) (e₁_name₁ R.toRealisation g) (e₁_name₁ R.toRealisation f)
      (X := O.dagger (name₂ R.toRealisation X)) ?_).trans (heq_of_eq (S.map_dagger _)))
    rw [R.map_dagger]
    exact dual_congr R.duals (R.e₀.apply_symm_apply a) (R.e₀.apply_symm_apply b)
      (e₁_name₁ R.toRealisation f) (e₁_name₁ R.toRealisation g) (e₂_name₂ R.toRealisation X)
  map_ev X := (FurtherNotions.GrayDuals.comparison_map_adj R S X).1
  map_coev X := (FurtherNotions.GrayDuals.comparison_map_adj R S X).2
  map_sharp {a b} f := by
    refine eq_of_heq ((mapHom_obj R.toRealisation S.toRealisation (R.e₀.apply_symm_apply b)
      (R.e₀.apply_symm_apply a) (f := O.sharp (name₁ R.toRealisation f)) ?_).trans
        (heq_of_eq (S.map_sharp _)))
    rw [R.map_sharp]
    exact sharp_congr R.duals (R.e₀.apply_symm_apply a) (R.e₀.apply_symm_apply b)
      (e₁_name₁ R.toRealisation f)
  map_fold {a b} f := by
    have h := e₁_name₁ R.toRealisation f
    refine (mapHom_map R.toRealisation S.toRealisation (R.e₀.apply_symm_apply b)
      (R.e₀.apply_symm_apply b) (id_heq₁ R.toRealisation b) ?_
      (X := O.fold (name₁ R.toRealisation f)) ((R.map_fold _).trans
        (fold_congr R.duals (R.e₀.apply_symm_apply a) (R.e₀.apply_symm_apply b) h))).trans
      (S.map_fold _)
    rw [R.map_comp₁, R.map_sharp]
    exact compObj_congr R.G (R.e₀.apply_symm_apply b) (R.e₀.apply_symm_apply a)
      (R.e₀.apply_symm_apply b)
      (sharp_congr R.duals (R.e₀.apply_symm_apply a) (R.e₀.apply_symm_apply b) h) h
  map_triangulator {a b} f := by
    have ha := R.e₀.apply_symm_apply a
    have hb := R.e₀.apply_symm_apply b
    have h := e₁_name₁ R.toRealisation f
    have hl : HEq (R.e₁ (O.comp₁ (name₁ R.toRealisation f) (O.id₁ (R.e₀.symm b))))
        ((R.G.comp a b b).obj (f, R.G.id b)) := by
      rw [R.map_comp₁]
      exact compObj_congr R.G ha hb hb h (id_heq₁ R.toRealisation b)
    have hr : HEq (R.e₁ (O.comp₁ (O.id₁ (R.e₀.symm a)) (name₁ R.toRealisation f)))
        ((R.G.comp a a b).obj (R.G.id a, f)) := by
      rw [R.map_comp₁]
      exact compObj_congr R.G ha ha hb (id_heq₁ R.toRealisation a) h
    refine (mapHom_map₂ R.toRealisation S.toRealisation ha hb hl hr
      ((R.map_zorro _).trans (zorro_congr R.duals ha hb h)) ?_ ((R.map_triangulator _).trans
        (triangulator_congr R.duals ha hb h))).trans (S.map_triangulator _)
    exact (R.map_straight _).trans ((one_congr R.G ha hb h).trans ((Pasting.id_heq
      (congrArg (fun F : R.G.Hom a b ⥤ᵖ R.G.Hom a b => F.obj f) (R.G.comp_id a b))).symm.trans
        (eqToHom_heq_id_dom _ _ _).symm))

end FurtherTheory.GrayComparison
