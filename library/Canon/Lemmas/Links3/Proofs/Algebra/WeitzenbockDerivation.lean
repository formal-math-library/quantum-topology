import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.OneOperator
import Canon.Published3.Algebra.WeitzenbockDerivation

/-!
# The derivation of a shift of variables

The derivation of the proofs shifts the variables of several blocks of the size `p`. It is the
official Weitzenböck derivation of these blocks.

## Main results

* `Published3.Links.WeitzenbockDerivation.shiftDerivation_eq`
-/

namespace Published3.Links.WeitzenbockDerivation

open GarsideBaxter.FiniteGeneration MvPolynomial

/-- **The derivations agree**, with the variables `x(i, a)` in the place of `x⟨i, a⟩`. -/
theorem shiftDerivation_eq {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : MvPolynomial (Σ _ : ι, Fin p) k) :
    shiftDerivation k p ι (rename (Equiv.sigmaEquivProd ι (Fin p)) f) =
      rename (Equiv.sigmaEquivProd ι (Fin p)) (weitzenbockDerivation k (fun _ : ι => p) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f x hf =>
    have hx : shiftDerivation k p ι (X (Equiv.sigmaEquivProd ι (Fin p) x)) =
        rename (Equiv.sigmaEquivProd ι (Fin p))
          (weitzenbockDerivation k (fun _ : ι => p) (X x)) := by
      rw [weitzenbockDerivation, mkDerivation_X]
      refine (shiftDerivation_X p x.1 x.2).trans ?_
      split_ifs <;> simp
    rw [map_mul, rename_X, Derivation.leibniz, Derivation.leibniz, hf, hx, map_add, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, rename_X]

end Published3.Links.WeitzenbockDerivation
