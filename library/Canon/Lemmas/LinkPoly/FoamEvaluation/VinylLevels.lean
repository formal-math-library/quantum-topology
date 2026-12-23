/-
Evaluation of the bimodule of a word along the levels of its web.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylEvaluation
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Evaluation along levels

The web of a word has one level above each letter and one below the last.  A choice, at every
letter, to go straight or to cross turns the point at the top into points at all levels, and the
element of the bimodule into a number.  Colourings of the closed web are the choices at a point
with coordinates among `N` values whose lowest level is the highest, with two different values at
every letter.  At all other closed choices the invariant elements vanish.

* `GlFoam.Vinyl.consEquiv`: the bimodule of a word with a letter in front.
* `GlFoam.Vinyl.crossLevel`, `GlFoam.Vinyl.bottomLevel`: the levels of a choice.
* `GlFoam.Vinyl.wordEval`: the evaluation, with `GlFoam.Vinyl.isPointEval_wordEval`.
* `GlFoam.Vinyl.wordEval_eq_zero_of_mem_invariants`: vanishing off the colourings.
-/

open MvPolynomial

namespace GlFoam

namespace Vinyl

variable {k : ℕ}

/-- Equal bimodules are isomorphic. -/
noncomputable def eqEquiv {M M' : Bimodule k} (h : M = M') : M ≃ₗ[Sides k] M' :=
  h ▸ LinearEquiv.refl (Sides k) M

/-- The bimodule of a word with a letter in front. -/
noncomputable def consEquiv {a : ℕ} (w : List ℕ) (h : a + 1 < k) :
    bottSamelson k (a :: w) ≃ₗ[Sides k]
      thick ⟨a, by omega⟩ ⟨a + 1, h⟩ (bottSamelson k w) :=
  eqEquiv (bottSamelson_cons h)

section

variable {K : Type*}

/-- The level below the letter `a`: that above it, with the two strands of the letter exchanged
if the choice is to cross. -/
def crossLevel (a : ℕ) (b : Bool) (y : Fin k → K) : Fin k → K :=
  if h : a + 1 < k then
    if b then y ∘ Equiv.swap ⟨a, by omega⟩ ⟨a + 1, h⟩ else y
  else y

/-- The lowest level of a choice; missing choices are straight. -/
def bottomLevel : List ℕ → (Fin k → K) → List Bool → (Fin k → K)
  | [], y, _ => y
  | a :: w, y, bs => bottomLevel w (crossLevel a (bs.headD false) y) bs.tail

/-- A map of values commutes with crossing a level. -/
theorem comp_crossLevel {L : Type*} (f : K → L) (a : ℕ) (b : Bool) (y : Fin k → K) :
    crossLevel a b (f ∘ y) = f ∘ crossLevel a b y := by
  unfold crossLevel
  split_ifs <;> rfl

/-- A map of values commutes with passing to the bottom level. -/
theorem comp_bottomLevel {L : Type*} (f : K → L) :
    ∀ (w : List ℕ) (y : Fin k → K) (bs : List Bool),
      bottomLevel w (f ∘ y) bs = f ∘ bottomLevel w y bs
  | [], _, _ => rfl
  | a :: w, y, bs => by
    rw [bottomLevel, bottomLevel, comp_crossLevel, comp_bottomLevel f w]

/-- Crossing a level twice gives it back. -/
theorem crossLevel_crossLevel (a : ℕ) (b : Bool) (y : Fin k → K) :
    crossLevel a b (crossLevel a b y) = y := by
  unfold crossLevel
  split_ifs <;> ext <;> simp

/-- Crossing changes a level exactly when the two values at the letter differ. -/
theorem crossLevel_eq_iff_of_lt {a : ℕ} (h : a + 1 < k) (y : Fin k → K) :
    crossLevel a true y = crossLevel a false y ↔ y ⟨a, by omega⟩ = y ⟨a + 1, h⟩ := by
  simp only [crossLevel, dif_pos h, if_true, Bool.false_eq_true, if_false]
  constructor
  · intro e
    simpa using (congrFun e ⟨a, by omega⟩).symm
  · intro e
    ext p
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with h₁ h₂
    exacts [h₁ ▸ e.symm, h₂ ▸ e, rfl]

/-- Passing to the bottom level is injective. -/
theorem bottomLevel_injective : ∀ (w : List ℕ) (bs : List Bool),
    Function.Injective fun y : Fin k → K => bottomLevel w y bs
  | [], _ => fun _ _ h => h
  | a :: w, bs => fun y y' h => by
    have := congrArg (crossLevel a (bs.headD false)) (bottomLevel_injective w bs.tail h)
    rwa [crossLevel_crossLevel, crossLevel_crossLevel] at this

end

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The value of an element of the bimodule of a word at the levels of a choice from the point
`y` at the top; missing choices are straight. -/
noncomputable def wordEval :
    ∀ (w : List ℕ), (Fin k → K) → List Bool → (bottSamelson k w →+ K)
  | [], y, _ => regularEval y
  | a :: w, y, bs =>
    if h : a + 1 < k then
      (thickEval ⟨a, by omega⟩ ⟨a + 1, h⟩ y
        (wordEval w (crossLevel a (bs.headD false) y) bs.tail)).comp
          (consEquiv w h).toLinearMap.toAddMonoidHom
    else
      (wordEval w (crossLevel a (bs.headD false) y) bs.tail).comp
        (eqEquiv (bottSamelson_cons_of_le h)).toLinearMap.toAddMonoidHom

/-- The evaluation of the empty word evaluates the polynomial at the point. -/
theorem wordEval_nil (y : Fin k → K) (bs : List Bool) (m : regular k) :
    wordEval [] y bs m = aeval y (toPolynomial m) := rfl

/-- The evaluation of a word is that of its first edge applied to that of the rest. -/
theorem wordEval_cons {a : ℕ} (w : List ℕ) (h : a + 1 < k) (y : Fin k → K) (bs : List Bool)
    (m : bottSamelson k (a :: w)) :
    wordEval (a :: w) y bs m = thickEval ⟨a, by omega⟩ ⟨a + 1, h⟩ y
      (wordEval w (crossLevel a (bs.headD false) y) bs.tail) (consEquiv w h m) := by
  rw [wordEval, dif_pos h]
  rfl

/-- The evaluation along levels is an evaluation at the highest and the lowest of them. -/
theorem isPointEval_wordEval : ∀ (w : List ℕ) (y : Fin k → K) (bs : List Bool),
    IsPointEval (wordEval w y bs) y (bottomLevel w y bs)
  | [], y, _ => isPointEval_regularEval y
  | a :: w, y, bs => by
    have ih := isPointEval_wordEval w (crossLevel a (bs.headD false) y) bs.tail
    by_cases h : a + 1 < k
    · rw [wordEval, dif_pos h]
      refine (ih.thickEval (by simp [Fin.ext_iff]) ?_).comp _
      simp only [crossLevel, dif_pos h]
      split_ifs <;> simp
    · rw [wordEval, dif_neg h]
      have hy : crossLevel a (bs.headD false) y = y := by simp [crossLevel, h]
      rw [hy] at ih ⊢
      rw [bottomLevel, hy]
      exact ih.comp _

/-- Evaluations along levels commute with maps of rings. -/
theorem wordEval_comp {L : Type*} [CommRing L] [Algebra ℚ L] (f : K →ₐ[ℚ] L) :
    ∀ (w : List ℕ) (y : Fin k → K) (bs : List Bool) (m : bottSamelson k w),
      wordEval w (f ∘ y) bs m = f (wordEval w y bs m)
  | [], y, _, m => (comp_aeval_apply y f (toPolynomial m)).symm
  | a :: w, y, bs, m => by
    by_cases h : a + 1 < k
    · simp only [wordEval_cons w h, thickEval_apply, comp_crossLevel,
        wordEval_comp f w _ bs.tail, map_add, map_mul, Function.comp_apply]
    · simp only [wordEval, dif_neg h, comp_crossLevel]
      exact wordEval_comp f w _ bs.tail _

/-- A choice at a point with two equal coordinates at some letter. -/
def HasEqualLetter : List ℕ → (Fin k → K) → List Bool → Prop
  | [], _, _ => False
  | a :: w, y, bs => (∃ h : a + 1 < k, y ⟨a, by omega⟩ = y ⟨a + 1, h⟩) ∨
      HasEqualLetter w (crossLevel a (bs.headD false) y) bs.tail

/-- At a choice with an equal letter the opposite choice there has the same values and, over a
point with different coordinates, another lowest level. -/
theorem exists_toggle {L : Type*} (f : L → K) :
    ∀ (w : List ℕ) (x : Fin k → L), Function.Injective x → ∀ bs, HasEqualLetter w (f ∘ x) bs →
      ∃ bs', bottomLevel w x bs' ≠ bottomLevel w x bs ∧
        ∀ m, wordEval w (f ∘ x) bs' m = wordEval w (f ∘ x) bs m
  | [], _, _, _, h => h.elim
  | a :: w, x, hx, bs, h => by
    rcases h with ⟨ha, he⟩ | h
    · have hcross : crossLevel a (!bs.headD false) (f ∘ x) =
          crossLevel a (bs.headD false) (f ∘ x) := by
        have := (crossLevel_eq_iff_of_lt ha (f ∘ x)).2 he
        cases bs.headD false
        exacts [this, this.symm]
      have hne : crossLevel a (!bs.headD false) x ≠ crossLevel a (bs.headD false) x := by
        have : crossLevel a true x ≠ crossLevel a false x := by
          rw [Ne, crossLevel_eq_iff_of_lt ha, hx.eq_iff]
          simp [Fin.ext_iff]
        cases bs.headD false
        exacts [this, this.symm]
      refine ⟨(!bs.headD false) :: bs.tail, fun e => hne ?_, fun m => ?_⟩
      · exact bottomLevel_injective w bs.tail e
      · rw [wordEval_cons w ha, wordEval_cons w ha, List.headD_cons, List.tail_cons, hcross]
    · rw [comp_crossLevel] at h
      have hx' : Function.Injective (crossLevel a (bs.headD false) x) := by
        unfold crossLevel
        split_ifs
        exacts [hx.comp (Equiv.injective _), hx, hx]
      obtain ⟨cs, h₁, h₂⟩ := exists_toggle f w _ hx' bs.tail h
      refine ⟨bs.headD false :: cs, by simpa [bottomLevel] using h₁, fun m => ?_⟩
      rw [← comp_crossLevel] at h₂
      by_cases ha : a + 1 < k
      · simp only [wordEval_cons w ha, thickEval_apply, List.headD_cons, List.tail_cons, h₂]
      · simp only [wordEval, dif_neg ha, List.headD_cons, List.tail_cons]
        exact h₂ _

/-- Invariant elements vanish at every choice with an equal letter, and at every choice whose
lowest level is not the highest. -/
theorem wordEval_eq_zero_of_mem_invariants [IsDomain K] (w : List ℕ) (y : Fin k → K)
    (bs : List Bool) (hbs : bottomLevel w y bs ≠ y ∨ HasEqualLetter w y bs)
    {m : bottSamelson k w} (hm : m ∈ invariants (bottSamelson k w)) :
    wordEval w y bs m = 0 := by
  rcases hbs with hbs | hbs
  · exact (isPointEval_wordEval w y bs).eq_zero_of_mem_invariants hbs.symm hm
  have hy : y = (aeval y : MvPolynomial (Fin k) ℚ →ₐ[ℚ] K) ∘ X := by
    ext p
    simp
  rw [hy] at hbs ⊢
  obtain ⟨bs', h₁, h₂⟩ := exists_toggle _ w X (X_injective) bs hbs
  have hgen : ∀ cs, bottomLevel w (X : Fin k → MvPolynomial (Fin k) ℚ) cs ≠ X →
      wordEval w ((aeval y : MvPolynomial (Fin k) ℚ →ₐ[ℚ] K) ∘ X) cs m = 0 := fun cs hcs => by
    rw [wordEval_comp, (isPointEval_wordEval w X cs).eq_zero_of_mem_invariants (Ne.symm hcs) hm,
      map_zero]
  by_cases h : bottomLevel w (X : Fin k → MvPolynomial (Fin k) ℚ) bs = X
  · rw [← h₂]
    exact hgen bs' fun e => h₁ (e.trans h.symm)
  · exact hgen bs h

end Vinyl

end GlFoam
