/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HigherFusion.Condensation.FreeComparison

/-!
# Freely generated higher categories are unique

A presentation freely generates only one `(∞, n)`-category, up to equivalence. So the walking chain
of bimodules is the only one that its condensations and its cell freely generate.

## Main results

* `HigherFusion.IsFreeOn.nonempty_iso`: two `(∞, n)`-categories that one presentation freely
  generates are equivalent.
* `HigherFusion.nonempty_iso_bimoduleShape`: the walking chain of bimodules.
-/

universe u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion

variable {n : ℕ}

/-- The map of free replacements along generators `i : P ⟶ R` of a free `(∞, n)`-category is an
equivalence at every level. -/
theorem IsFreeOn.isWeakEquivalence_map {P R : NUpleSimplicialSpace.{u} n} {i : P ⟶ R}
    (hi : IsFreeOn i) (K) : IsWeakEquivalence (((freeReplacement n).map i).app K) := by
  have hP := isFreeOn_freeReplacementUnit P
  have hR := isFreeOn_freeReplacementUnit R
  refine Condensation.isWeakEquivalence_app_of_precomp _ hP.1 hR.1 (fun C hC => ?_) K
  have h := (hR.2 C hC).comp (hi.2 C hC)
  rw [← coherentNat.precomp_comp] at h
  have e := (freeReplacementUnit n).naturality i
  rw [Functor.id_map] at e
  rw [e, coherentNat.precomp_comp] at h
  exact .of_comp_right (hP.2 C hC) h

/-- **Uniqueness of free higher categories**: two `(∞, n)`-categories that one presentation freely
generates are equivalent. -/
theorem IsFreeOn.nonempty_iso {P : NUpleSimplicialSpace.{u} n} {R R' : InftyNCat.{u} n}
    {i : P ⟶ R.space} {i' : P ⟶ R'.space} (hi : IsFreeOn i) (hi' : IsFreeOn i') :
    Nonempty ((HigherCat.levelwiseWeakEquivalences.{u} n).Q.obj R ≅
      (HigherCat.levelwiseWeakEquivalences.{u} n).Q.obj R') := by
  let F (A : NUpleSimplicialSpace.{u} n) : InftyNCat.{u} n :=
    ⟨(freeReplacement n).obj A, (isFreeOn_freeReplacementUnit A).1⟩
  have key {S : InftyNCat.{u} n} {j : P ⟶ S.space} (hj : IsFreeOn j) :
      Nonempty ((HigherCat.levelwiseWeakEquivalences.{u} n).Q.obj S ≅
        (HigherCat.levelwiseWeakEquivalences.{u} n).Q.obj (F P)) := by
    have hS := isFreeOn_freeReplacementUnit S.space
    let a : S ⟶ F S.space := ObjectProperty.homMk ((freeReplacementUnit n).app S.space)
    let b : F P ⟶ F S.space := ObjectProperty.homMk ((freeReplacement n).map j)
    have ha : HigherCat.levelwiseWeakEquivalences.{u} n a := fun K =>
      Condensation.isWeakEquivalence_app_of_precomp _ hj.1 hS.1 hS.2 _
    have hb : HigherCat.levelwiseWeakEquivalences.{u} n b := fun K => hj.isWeakEquivalence_map _
    exact ⟨Localization.isoOfHom _ _ a ha ≪≫ (Localization.isoOfHom _ _ b hb).symm⟩
  obtain ⟨e⟩ := key hi
  obtain ⟨e'⟩ := key hi'
  exact ⟨e ≪≫ e'.symm⟩

/-- **The walking chain of bimodules** is the only `(∞, n + 1)`-category, up to equivalence, that
its condensations `X_j` onto `Y_j` and the cell on the `Y_j` freely generate. -/
theorem nonempty_iso_bimoduleShape {k : Fin (n + 1) → SimplexCategory} {R : InftyNCat.{u} (n + 1)}
    {i : (NUpleSimplicialSpace.bimoduleShape.{u} n).obj k ⟶ R.space} (hi : IsFreeOn i) :
    Nonempty ((HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj R ≅
      (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj
        ((HigherFusion.bimoduleShape.{u} n).obj k)) :=
  hi.nonempty_iso (isFreeOn_freeReplacementUnit _)

end HigherFusion
