/-
The lasagna machine over a commutative ring: agree (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Agree
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.LevelFamily.Reparam

/-!
# Over a commutative ring: agree

The statements of
`Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Agree`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `LevelFamily.AgreeOn.pathMap_eq`: a path in `O` has one map in the two families.
* `LevelFamily.AgreeOn.pathMap_relabel`: a path in `O`, the ends named, commutes with the
  comparisons of the two families.
-/

open Set
open scoped ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine.LevelFamily

open Lasagna.GlTwo.LevelFamily

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W W' : LevelFamily Q} {O : Set Q}
  {q : Q} {γ : ℝ → Q}

namespace AgreeOn

open Lasagna.GlTwo.LevelFamily.AgreeOn

variable [FiniteDimensional ℝ Q] (h : AgreeOn W W' O)
include h

/-- A path in `O` has one map in the two families. -/
theorem pathMap_eq {k : Type} [CommRing k] (A : SpaceTheory k) (hγ : ∀ t, γ t ∈ O)
    (hW : W.IsTransversal γ) (hW' : W'.IsTransversal γ) {L M : SpaceLink}
    (hL : W.IsLevelLink (γ 0) L) (hM : W.IsLevelLink (γ 1) M) (hL' : W'.IsLevelLink (γ 0) L)
    (hM' : W'.IsLevelLink (γ 1) M) (n : ℤ) :
    A.pathMap hW hL hM n = A.pathMap hW' hL' hM' n := by
  obtain ⟨S, hS⟩ := exists_pathCobordism hW' hL' hM'
  rw [A.pathMap_eq hW' hL' hM' hS,
    A.pathMap_eq hW hL hM (hS.congr hW' hW (h.agreeAlong hγ hW'.1))]

/-- A path in `O`, the ends named, commutes with the comparisons of the two families. -/
theorem pathMap_relabel {k : Type} [CommRing k] (A : SpaceTheory k) {q₀ q₁ : Q} (e₀ : γ 0 = q₀)
    (e₁ : γ 1 = q₁) (hγ : ∀ t, γ t ∈ O) (hW : W.IsTransversal γ) (hW' : W'.IsTransversal γ)
    (r₀ : W.IsRegular q₀) (r₁ : W.IsRegular q₁) {L M L' M' : SpaceLink}
    (hL : W.IsLevelLink q₀ L) (hM : W.IsLevelLink q₁ M) (hL₀ : W.IsLevelLink q₀ L')
    (hM₀ : W.IsLevelLink q₁ M') (hL' : W'.IsLevelLink q₀ L') (hM' : W'.IsLevelLink q₁ M')
    (n : ℤ) :
    A.pathMap hW (by rwa [e₀]) (by rwa [e₁]) n ∘ₗ A.relabel r₀ hL₀ hL n =
      A.relabel r₁ hM₀ hM n ∘ₗ
        A.pathMap hW' (L := L') (M := M') (by rwa [e₀]) (by rwa [e₁]) n := by
  subst e₀ e₁
  rw [A.pathMap_comp_relabel hW r₀ hL₀ hL hM, ← (LevelFamily.AgreeOn.pathMap_eq h) A hγ hW hW' hL₀
      hM₀ hL' hM',
    A.relabel_comp_pathMap hW r₁ hL₀ hM₀ hM]

end AgreeOn

end KhovanovStudies.RingMachine.LevelFamily

end
