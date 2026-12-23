/-
Paths of two families along which the levels agree.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Families
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Comap
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Reparam

/-!
# Families that agree along paths

When the levels and co-orientations of two families agree along two paths, the second path is
transversal with the first, their level links are the same, and the two paths have one map, up to
the comparisons of parametrisations at the ends.

## Main results

* `LevelFamily.AgreeAlong.isTransversal`, `LevelFamily.AgreeAlong.isLevelLink`;
* `LevelFamily.AgreeAlong.pathMap_eq`, `LevelFamily.AgreeAlong.pathMap_relabel`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo.LevelFamily.AgreeAlong

variable {Q Q' : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup Q']
  [NormedSpace ℝ Q'] {W : LevelFamily Q} {W' : LevelFamily Q'} {γ : ℝ → Q} {γ' : ℝ → Q'}

/-- A path that agrees with a transversal one is transversal. -/
theorem isTransversal (hag : AgreeAlong W γ W' γ') (hγ : W.IsTransversal γ)
    (hs : ContDiff ℝ ∞ γ')
    (hrest : ∃ ε > 0, (∀ t < ε, γ' t = γ' 0) ∧ ∀ t > 1 - ε, γ' t = γ' 1)
    (hd : ∀ t, γ' t ∈ W'.dom) : W'.IsTransversal γ' := by
  refine ⟨hs, hrest, hd, fun U' g' hg' z hz => ?_⟩
  have hzW := (hag.1 z).1 hz.2
  obtain ⟨U, g, hg, hU⟩ := W.exists_equation' _ hzW (hγ.2.2.1 _)
  obtain ⟨a, ha⟩ := hγ.2.2.2 U g hg z ⟨hU, hzW⟩ (1, 0)
  obtain ⟨b, hb⟩ := hγ.2.2.2 U g hg z ⟨hU, hzW⟩ (0, 1)
  exact surjective_of_pairDet_ne_zero (fderiv ℝ (g' ∘ pathPoint γ') z).toLinearMap
    (hag.2 z hzW U g U' g' hg hg' hU hz.1 a b ha hb).ne'

/-- A parameter at which a family agrees with a regular one is regular. -/
theorem isRegular {q : Q} {q' : Q'} (hag : AgreeAlong W (fun _ => q) W' fun _ => q')
    (hr : W.IsRegular q) (hd : q' ∈ W'.dom) : W'.IsRegular q' :=
  (hag.isTransversal hr.isTransversal_const contDiff_const
    ⟨1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩ fun _ => hd).isRegular (t := 0) (by simp)

/-- Its level links are level links. -/
theorem isLevelLink {q : Q} {q' : Q'} (hag : AgreeAlong W (fun _ => q) W' fun _ => q')
    (hr : W.IsRegular q) (hr' : W'.IsRegular q') {L : SpaceLink} (hL : W.IsLevelLink q L) :
    W'.IsLevelLink q' L :=
  ((isPathCobordism_cylinder hr hL).congr hr.isTransversal_const hr'.isTransversal_const
    hag).isLevelLink_zero hr'.isTransversal_const

variable {k : Type} [Field k] (A : SpaceTheory k) {L M : SpaceLink}

/-- Two paths that agree have one map. -/
theorem pathMap_eq (hag : AgreeAlong W γ W' γ') (hW : W.IsTransversal γ)
    (hW' : W'.IsTransversal γ') (hL : W.IsLevelLink (γ 0) L) (hM : W.IsLevelLink (γ 1) M)
    (hL' : W'.IsLevelLink (γ' 0) L) (hM' : W'.IsLevelLink (γ' 1) M) (n : ℤ) :
    A.pathMap hW' hL' hM' n = A.pathMap hW hL hM n := by
  obtain ⟨S, hS⟩ := exists_pathCobordism hW hL hM
  rw [A.pathMap_eq hW hL hM hS, A.pathMap_eq hW' hL' hM' (hS.congr hW hW' hag)]

/-- **The maps of two paths that agree commute with the comparisons at the ends**, the ends
named. -/
theorem pathMap_relabel (hag : AgreeAlong W γ W' γ') {q₀ q₁ : Q'} (e₀ : γ' 0 = q₀) (e₁ : γ' 1 = q₁)
    (hW : W.IsTransversal γ) (hW' : W'.IsTransversal γ') (r₀ : W'.IsRegular q₀)
    (r₁ : W'.IsRegular q₁) {L' M' : SpaceLink} (hL : W.IsLevelLink (γ 0) L)
    (hM : W.IsLevelLink (γ 1) M) (hL₀ : W'.IsLevelLink q₀ L) (hM₁ : W'.IsLevelLink q₁ M)
    (hL' : W'.IsLevelLink q₀ L') (hM' : W'.IsLevelLink q₁ M') (n : ℤ) :
    A.pathMap hW' (e₀.symm ▸ hL') (e₁.symm ▸ hM') n ∘ₗ A.relabel r₀ hL₀ hL' n =
      A.relabel r₁ hM₁ hM' n ∘ₗ A.pathMap hW hL hM n := by
  subst e₀ e₁
  rw [A.pathMap_comp_relabel hW' r₀ hL₀ hL' hM' n, ← hag.pathMap_eq A hW hW' hL hM hL₀ hM₁ n,
    A.relabel_comp_pathMap hW' r₁ hL₀ hM₁ hM' n]

end Lasagna.GlTwo.LevelFamily.AgreeAlong

end
