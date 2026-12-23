/-
The lasagna machine over a commutative ring: agree along (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.AgreeAlong
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Evaluation.Families
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.LevelFamily.Reparam

/-!
# Over a commutative ring: agree along

The statements of
`Canon.Lemmas.Lasagna.GlTwo.LevelFamily.AgreeAlong`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `LevelFamily.AgreeAlong.pathMap_eq`: two paths that agree have one map.
* `LevelFamily.AgreeAlong.pathMap_relabel`: **The maps of two paths that agree commute with the
  comparisons at the ends**, the ends named.
-/

open Set
open scoped ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine.LevelFamily.AgreeAlong

open Lasagna.GlTwo.LevelFamily
open Lasagna.GlTwo.LevelFamily.AgreeAlong

variable {Q Q' : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup Q']
  [NormedSpace ℝ Q'] {W : LevelFamily Q} {W' : LevelFamily Q'} {γ : ℝ → Q} {γ' : ℝ → Q'}

variable {k : Type} [CommRing k] (A : SpaceTheory k) {L M : SpaceLink}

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
  rw [A.pathMap_comp_relabel hW' r₀ hL₀ hL' hM' n, ← LevelFamily.AgreeAlong.pathMap_eq A hag hW hW'
      hL hM hL₀ hM₁ n,
    A.relabel_comp_pathMap hW' r₁ hL₀ hM₁ hM' n]

end KhovanovStudies.RingMachine.LevelFamily.AgreeAlong

end
