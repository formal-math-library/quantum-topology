import Canon.Lemmas.Links2.Proofs.TemperleyLieb.PartialTrace
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StableClosure

/-!
# Closing all common strands of a Temperley–Lieb morphism

The proofs turn a morphism from `n` to `N + n` into one from no points to `N`: all `n` strands on
the right are closed, each for one loop value. This is the official conditional expectation over
the last `n` strands.

## Main results

* `homEquiv_closeRight`: the two closures agree.
-/

namespace Published2.Links.TemperleyLieb

open CategoryTheory Canon

universe u

variable {K : Type u} [Field K] {δ : K}

private theorem partialTrace_one_eqToHom_comp {a b m : ℕ} (h : a = b)
    (x : TemperleyLiebB.TLCat.obj K δ (b + 1) ⟶ TemperleyLiebB.TLCat.obj K δ (m + 1)) :
    Published2.TemperleyLieb.partialTrace δ a m 1
        (eqToHom (congrArg (fun a => TemperleyLiebB.TLCat.obj K δ (a + 1)) h) ≫ x) =
      eqToHom (congrArg (TemperleyLiebB.TLCat.obj K δ) h) ≫
        Published2.TemperleyLieb.partialTrace δ b m 1 x := by
  subst h
  simp only [eqToHom_refl, Category.id_comp]

/-- For every loop value of a field, the closure of the last `n` strands of a morphism from `n` to
`N + n`, each divided by the loop value, is its official partial trace over `n` strands times the
power `δ⁻¹ ^ n`, where the inverse of zero is zero. -/
theorem homEquiv_closeRight_eq_smul (N n : ℕ) (g : TLCat.of δ n ⟶ TLCat.of δ (N + n)) :
    homEquiv δ 0 N (TL.closeRight N n g) =
      δ⁻¹ ^ n • Published2.TemperleyLieb.partialTrace δ 0 N n
        (eqToHom (congrArg (TemperleyLiebB.TLCat.obj K δ) (zero_add n)) ≫
          homEquiv δ n (N + n) g) := by
  induction n with
  | zero =>
    rw [eqToHom_refl, Category.id_comp, pow_zero, one_smul]
    rfl
  | succ n ih =>
    change homEquiv δ 0 N (δ⁻¹ • TL.closeRight N n (TL.closeLast n (N + n) g)) = _
    rw [map_smul, ih, homEquiv_closeLast, smul_smul, ← pow_succ',
      ← partialTrace_one_eqToHom_comp (zero_add n)]
    rfl

/-- **Closing all common strands.** At a loop value that is not zero, the closure of the last `n`
strands of a morphism from `n` to `N + n`, each divided by the loop value, is its official
conditional expectation over `n` strands. -/
theorem homEquiv_closeRight (hδ : δ ≠ 0) (N n : ℕ) (g : TLCat.of δ n ⟶ TLCat.of δ (N + n)) :
    homEquiv δ 0 N (TL.closeRight N n g) =
      Published2.TemperleyLieb.expectation (Units.mk0 δ hδ) 0 N n
        (eqToHom (congrArg (TemperleyLiebB.TLCat.obj K δ) (zero_add n)) ≫
          homEquiv δ n (N + n) g) :=
  homEquiv_closeRight_eq_smul N n g

end Published2.Links.TemperleyLieb
