/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CategoryTheory.StableSystem.Descent
import Canon.Lemmas.CategoryTheory.StableSystem.ExtendHom

/-!
# The descended functor on maps that come from a level

A map of stable systems extended from a level `n` acts on the classes spread from that level as the
functor at the level does. So a map at one high level with prescribed effect there gives a map of
systems with that effect on the colimit.

## Main results

* `LanglandsSatake.descend_map_extendHom_spreadGerm`: the effect of an extended map.
* `LanglandsSatake.exists_map_spreadGerm_eq`: a map of systems with prescribed effect.
-/

noncomputable section

universe t w v u

open CategoryTheory

namespace LanglandsSatake

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R]
  {k : Type t} [CommRing k] (H : ∀ n, C n ⥤ ModuleCat.{t} k)
  (τ : ∀ n, H n ⟶ F n ⋙ H (n + 1)) {A B : StableSystemCat R F} {n : ℕ}

/-- A map extended from level `n` acts on the classes spread from that level as it does there. -/
theorem descend_map_extendHom_spreadGerm (hA : StableSystem.start A ≤ n)
    (hB : StableSystem.start B ≤ n) (g : StableSystem.obj A n ⟶ StableSystem.obj B n)
    (x : (H n).obj (StableSystem.obj A n)) :
    ((StableSystemCat.descend (R := R) H τ).map (StableSystemCat.extendHom hA hB g)).hom
        (StableSystemCat.spreadGerm H τ A hA x) =
      StableSystemCat.spreadGerm H τ B hB (((H n).map g).hom x) := by
  obtain ⟨f, hf, hfc⟩ := StableSystemCat.exists_germ_extend (R := R) hA hB g
  subst hf
  rw [← StableSystemCat.germ_eq_extendHom hA hB hfc]
  refine StableSystemCat.germ_eq_iff.2 ⟨n, fun m hm => ?_⟩
  change ((H m).map (f.1 m)).hom (StableSystemCat.spread H τ A n x m) =
    StableSystemCat.spread H τ B n (((H n).map (f.1 n)).hom x) m
  induction m, hm using Nat.le_induction with
  | base =>
    exact (congrArg _ (StableSystemCat.spread_self H τ A n x)).trans
      (StableSystemCat.spread_self H τ B n (((H n).map (f.1 n)).hom x)).symm
  | succ m hm ih =>
    refine (congrArg _ (StableSystemCat.spread_succ H τ A x hm (hA.trans hm))).trans
      (Eq.trans ?_ (StableSystemCat.spread_succ H τ B _ hm (hB.trans hm)).symm)
    refine Eq.trans ?_ (congrArg _ ih)
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (StableSystemCat.transition_naturality f hfc hm (hA.trans hm) (hB.trans hm)))
      (StableSystemCat.spread H τ A n x m)).symm

/-- A map at a level where spreading reaches every class extends to a map of systems with the
prescribed effect on all classes. -/
theorem exists_map_spreadGerm_eq (hA : StableSystem.start A ≤ n)
    (hB : StableSystem.start B ≤ n)
    (hsurj : Function.Surjective (StableSystemCat.spreadGerm H τ A hA))
    (g : StableSystem.obj A n ⟶ StableSystem.obj B n)
    (φ : StableSystemCat.Germ H τ A →ₗ[k] StableSystemCat.Germ H τ B)
    (hφ : ∀ x, φ (StableSystemCat.spreadGerm H τ A hA x) =
      StableSystemCat.spreadGerm H τ B hB (((H n).map g).hom x)) :
    ∃ f : A ⟶ B, ((StableSystemCat.descend (R := R) H τ).map f).hom = φ := by
  refine ⟨StableSystemCat.extendHom hA hB g, LinearMap.ext fun z => ?_⟩
  obtain ⟨x, rfl⟩ := hsurj z
  exact (descend_map_extendHom_spreadGerm H τ hA hB g x).trans (hφ x).symm

end LanglandsSatake

end
