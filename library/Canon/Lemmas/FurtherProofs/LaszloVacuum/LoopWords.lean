/-
Products of the flows of root loops.
-/
import Canon.Lemmas.ConformalBlock.Integrable.RootLoops
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Flow

/-!
# Words of root loops on a module

On a module of affine `sl_N` on which the root loops act locally nilpotently, a word of root loops
acts by the product of the exponentials.  The values of a linear form at a word are polynomials in
the coefficients of the word.

## Main definitions

* `LaszloVacuum.wordFlow`: the product of the exponentials.

## Main results

* `LaszloVacuum.apply_wordFlow_mem`: values at words whose coefficients lie in an algebra of
  functions.
-/

noncomputable section

open Finset LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloVacuum

variable {N : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin N) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin N) ℂ)} {hκs : κ.IsSymm} {ℓ : ℂ}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : LevelModule hκ hκs ℓ W}
  (hnil : ∀ (i j : Fin N) (h : i ≠ j) (m : ℤ) (w : W),
    ∃ k, (ρ.toLieHom (rootLoop hκ hκs i j h m) ^ k) w = 0)

/-- The product of the exponentials of the root loops of a word. -/
def wordFlow : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × ℂ) → End ℂ W
  | [] => 1
  | f :: a => flow (hnil f.1.1.1 f.1.1.2 f.1.2 f.2.1) f.2.2 * wordFlow a

/-- The product of a word that is composed of two. -/
theorem wordFlow_append (a b : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × ℂ)) :
    wordFlow hnil (a ++ b) = wordFlow hnil a * wordFlow hnil b := by
  induction a with
  | nil => exact (one_mul _).symm
  | cons f a ih => rw [List.cons_append, wordFlow, wordFlow, ih, mul_assoc]

/-- A word with vanishing coefficients acts trivially. -/
theorem wordFlow_map_zero (a : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × ℂ)) :
    wordFlow hnil (a.map fun f => (f.1, f.2.1, 0 * f.2.2)) = 1 := by
  induction a with
  | nil => rfl
  | cons f a ih => rw [List.map_cons, wordFlow, ih, zero_mul, flow_zero, one_mul]

/-- **The values of a linear form at words** whose coefficients lie in an algebra of functions lie
in that algebra. -/
theorem apply_wordFlow_mem {X : Type*} (R : Subalgebra ℂ (X → ℂ))
    (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (X → ℂ))) (hL : ∀ f ∈ L, f.2.2 ∈ R)
    (T : Dual ℂ W) (w : W) :
    (fun t => T (wordFlow hnil (L.map fun f => (f.1, f.2.1, f.2.2 t)) w)) ∈ R := by
  induction L using List.reverseRecOn generalizing w with
  | nil => exact R.algebraMap_mem (T w)
  | append_singleton L f ih =>
    obtain ⟨n, hn⟩ := hnil f.1.1.1 f.1.1.2 f.1.2 f.2.1 w
    have h1 : (fun t => T (wordFlow hnil ((L ++ [f]).map fun f => (f.1, f.2.1, f.2.2 t)) w)) =
        ∑ j ∈ range n, ((j.factorial : ℂ)⁻¹ • f.2.2 ^ j) * fun t =>
          T (wordFlow hnil (L.map fun f => (f.1, f.2.1, f.2.2 t))
            ((ρ.toLieHom (rootLoop hκ hκs f.1.1.1 f.1.1.2 f.1.2 f.2.1) ^ j) w)) := by
      ext t
      rw [List.map_append, wordFlow_append, End.mul_apply, List.map_singleton, wordFlow, wordFlow,
        mul_one, flow_apply _ _ hn, map_sum, map_sum, Finset.sum_apply]
      exact sum_congr rfl fun j _ => by rw [map_smul, map_smul]; rfl
    rw [h1]
    exact sum_mem fun j _ => R.mul_mem (R.smul_mem (R.pow_mem (hL f (by simp)) j) _)
      (ih (fun f hf => hL f (by simp [hf])) _)

end LaszloVacuum

end
