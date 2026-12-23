import Canon.Lemmas.TensorCat.VecG.CenterPermutation
import Canon.Published2.SetYangBaxter

/-!
# Moves of neighbouring entries and set-theoretical solutions of the Yang–Baxter equation

A bijection `σ` of `S × S` moves two neighbouring entries of the tuples of elements of `S`.  The
proofs on braids in the centre of a category of graded vector spaces let a letter of a braid word
act by this move or its inverse, and a word by the product of the moves of its letters.  For every
bijection `σ` the move of a letter is the official action `Published2.SetYangBaxter.act σ i` or its
inverse.  If `σ` is a set-theoretical solution of the Yang–Baxter equation, then a word acts as the
braid that it spells does in the official action `Published2.SetYangBaxter.braidAction`.  The
bijections that the proofs take from a braiding are such solutions.

## Main results

* `Published2.Links.SetYangBaxter.letterMove_true`, `letterMove_false`: the moves of the letters.
* `Published2.Links.SetYangBaxter.wordMove_eq_braidAction`: the moves of the words.
* `Published2.Links.SetYangBaxter.isSolution_of_isBasisMap`: a braiding that permutes a basis gives
  a solution of the Yang–Baxter equation.
-/

open Braid CategoryTheory MonoidalCategory groupCohomology TensorCat TensorCat.VecG
open Published2.SetYangBaxter

namespace Published2.Links.SetYangBaxter

variable {S : Type} {n : ℕ} (σ : S × S ≃ S × S)

/-- A positive letter acts by the official action in its place. -/
theorem letterMove_true (i : Fin (n - 1)) : letterMove σ (i, true) = act σ i := by
  refine Equiv.ext fun x => funext fun k => ?_
  let p : Fin n := ⟨i, by omega⟩
  let q : Fin n := ⟨i + 1, by omega⟩
  have h : p ≠ q := by simp [p, q]
  change pairMove σ p q x k =
    Function.update (Function.update x p (σ (x p, x q)).1) q (σ (x p, x q)).2 k
  rw [pairMove, Function.update_apply, Function.update_apply]
  by_cases h1 : k = p
  · rw [if_pos h1, if_neg (h1 ▸ h), if_pos h1]
  · rw [if_neg h1, if_neg h1]

/-- A negative letter acts by the inverse of the official action in its place. -/
theorem letterMove_false (i : Fin (n - 1)) : letterMove σ (i, false) = (act σ i)⁻¹ := by
  rw [← letterMove_true]
  rfl

/-- **A word acts as the braid that it spells**, for every set-theoretical solution of the
Yang–Baxter equation. -/
theorem wordMove_eq_braidAction {σ : S × S ≃ S × S} (hσ : IsSolution σ)
    (w : List (Fin (n - 1) × Bool)) :
    wordMove σ w = braidAction hσ n (BraidGroup.mk n (FreeGroup.mk w)) := by
  rw [braidAction, BraidGroup.lift_mk, FreeGroup.lift_mk, wordMove]
  refine congrArg List.prod (List.map_congr_left ?_)
  rintro ⟨i, _ | _⟩ -
  · exact letterMove_false σ i
  · exact letterMove_true σ i

variable {k : Type*} [CommRing k] [Nontrivial k] {G : Type} [Group G]

/-- A morphism sends the basis vectors to basis vectors in at most one way. -/
theorem isBasisMap_unique {ω : mulCocycles₃ G kˣ} {X Y : VecG k ω} {f : X ⟶ Y} {e e' : X.ι → Y.ι}
    (h : IsBasisMap f e) (h' : IsBasisMap f e') : e = e' := funext fun i => by
  have h1 := (h i (e i)).symm.trans (h' i (e i))
  rw [if_pos rfl] at h1
  by_contra hne
  exact one_ne_zero (h1.trans (if_neg (Ne.symm hne)))

variable {Z : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))}
  {τ : centerBasis Z × centerBasis Z ≃ centerBasis Z × centerBasis Z}

/-- **A braiding that permutes a basis gives a set-theoretical solution of the Yang–Baxter
equation.** -/
theorem isSolution_of_isBasisMap
    (h : IsBasisMap ((DrinfeldCenter.forget (VecG k (1 : mulCocycles₃ G kˣ))).map (β_ Z Z).hom) τ) :
    IsSolution τ := by
  let w : List (Fin (3 - 1) × Bool) := [(0, true), (1, true), (0, true)]
  let w' : List (Fin (3 - 1) × Bool) := [(1, true), (0, true), (1, true)]
  have hw : BraidGroup.mk 3 (FreeGroup.mk w) = BraidGroup.mk 3 (FreeGroup.mk w') := by
    simpa [BraidGroup.mk_eq_lift, w, w', mul_assoc] using
      BraidGroup.σ_braid (n := 3) (i := 0) (j := 1) rfl
  have key : wordMove τ w = wordMove τ w' := by
    refine Equiv.ext fun x => ?_
    have h1 : wordMove τ w (powBasis Z 3 ((powBasis Z 3).symm x)) =
        wordMove τ w' (powBasis Z 3 ((powBasis Z 3).symm x)) := (powBasis Z 3).symm.injective
      (congrFun (isBasisMap_unique (isBasisMap_rep h w) (hw ▸ isBasisMap_rep h w')) _)
    rwa [Equiv.apply_symm_apply] at h1
  rw [IsSolution, ← letterMove_true, ← letterMove_true]
  simpa [wordMove, w, w', mul_assoc] using key

end Published2.Links.SetYangBaxter
