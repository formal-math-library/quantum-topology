/-
Algebra maps and brackets on generators.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Reduction
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Brackets on generators

An algebra map between Poisson algebras respects the brackets when it does so on generators.

## Main results

* `GarsideBaxter.MooreTachikawa.map_bracket_of_adjoin_eq_top`: brackets are fixed by generators.
-/

noncomputable section

namespace GarsideBaxter.MooreTachikawa

/-- An algebra map that respects brackets on a generating set respects them everywhere. -/
theorem map_bracket_of_adjoin_eq_top {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B]
    [Algebra ℂ B] (P : PoissonAlgebra ℂ A) (Q : PoissonAlgebra ℂ B) (e : A →ₐ[ℂ] B) {s : Set A}
    (hs : Algebra.adjoin ℂ s = ⊤)
    (h : ∀ x ∈ s, ∀ y ∈ s, e (P.bracket x y) = Q.bracket (e x) (e y)) (x y : A) :
    e (P.bracket x y) = Q.bracket (e x) (e y) := by
  have hconst : ∀ (r : ℂ) (a : A), P.bracket a (algebraMap ℂ A r) = 0 := fun r a ↦ by
    have h1 : P.bracket a 1 = 0 := by simpa using P.leibniz a 1 1
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
  have hconst' : ∀ (r : ℂ) (b : B), Q.bracket b (algebraMap ℂ B r) = 0 := fun r b ↦ by
    have h1 : Q.bracket b 1 = 0 := by simpa using Q.leibniz b 1 1
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
  have hright : ∀ x, (∀ y ∈ s, e (P.bracket x y) = Q.bracket (e x) (e y)) →
      ∀ y, e (P.bracket x y) = Q.bracket (e x) (e y) := fun x hx y ↦ by
    have hy : y ∈ Algebra.adjoin ℂ s := hs ▸ Algebra.mem_top
    induction hy using Algebra.adjoin_induction with
    | mem y hy => exact hx y hy
    | algebraMap r => rw [hconst, map_zero, e.commutes, hconst']
    | add a b _ _ ha hb => simp only [map_add, ha, hb]
    | mul a b _ _ ha hb => simp only [map_mul, P.leibniz, Q.leibniz, map_add, ha, hb]
  refine hright x (fun z hz ↦ ?_) y
  rw [P.bracket_swap, Q.bracket_swap, map_neg, hright z (fun w hw ↦ h z hz w hw) x]

end GarsideBaxter.MooreTachikawa
