/-
The even Kirby colouring and the combination of the even weights of quantum `sl₂`.
-/
import Canon.Bridge.Proofs.QuantumLie.EvenColourBracket
import Canon.Export.Invariant.EvenKirbyColouring
import Canon.Lemmas.Skein.SolidTorusCopies

/-!
# The even Kirby colouring

The proofs write the even colour at a level as a combination `Canon.RankOneBridge.evenColour` of
the modules of quantum `sl₂`.  The official `Export.evenKirbyColouring` is a polynomial in the core
of the solid torus.  The module of highest weight `n` stands for the Chebyshev polynomial `S_n`,
which identifies the colours with the polynomials; this takes the one to the value of the other at
`A = z`.

## Main statements

* `Published2.Links.EvenColour.bijective_solidTorus`: colours are polynomials.
* `Published2.Links.EvenColour.solidTorus_evenColour_eq`: every colour is an even Kirby colouring.
* `Published2.Links.EvenColour.solidTorus_evenColour`: at odd levels the two have the same level.
-/

noncomputable section

open Polynomial

namespace Published2.Links.EvenColour

/-- The polynomial in the core of the solid torus of a colour of quantum `sl₂`: the module of
highest weight `n` gives the Chebyshev polynomial `S_n`. -/
def solidTorus : Canon.CartanDatum.Colour (Fin 1) ℂ →ₗ[ℂ] ℂ[X] :=
  Finsupp.linearCombination ℂ fun w => Chebyshev.S ℂ (w 0 : ℕ)

/-- The polynomial of a multiple of a module. -/
theorem solidTorus_single (n : ℕ) (c : ℂ) :
    solidTorus (Finsupp.single (fun _ => n) c) = C c * Chebyshev.S ℂ (n : ℕ) := by
  rw [solidTorus, Finsupp.linearCombination_single, smul_eq_C_mul]

/-- Every polynomial comes from exactly one colour. -/
theorem bijective_solidTorus : Function.Bijective solidTorus := by
  obtain ⟨b, hb⟩ := Chebyshev.exists_basis_S ℂ
  convert ((Finsupp.domLCongr (Equiv.funUnique (Fin 1) ℕ)) ≪≫ₗ b.repr.symm).bijective using 1
  funext x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]; exact (map_add _ x y).symm
  | single w c => simp [solidTorus, hb]

/-- The combination of the even weights at most `k` is the even Kirby colouring of the odd level
`2 m + 3`, `m` the integer part of `k / 2`, at `A = z`. -/
theorem solidTorus_evenColour_eq (k : ℕ) (z : ℂˣ) :
    solidTorus (Canon.RankOneBridge.evenColour k z) =
      (Export.evenKirbyColouring (2 * (k / 2) + 3)).map
        (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z) := by
  have hA : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z
      (-LaurentPolynomial.T 2 - LaurentPolynomial.T (-2)) =
        -(((z ^ 2 : ℂˣ) : ℂ) + (((z ^ 2)⁻¹ : ℂˣ) : ℂ)) := by
    simp
    ring
  rw [Canon.RankOneBridge.evenColour, map_sum, Export.evenKirbyColouring, Polynomial.map_sum,
    show (2 * (k / 2) + 3 - 1) / 2 = k / 2 + 1 by omega, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [solidTorus_single, Polynomial.map_mul, map_C, Chebyshev.map_S, ← Polynomial.eval₂_at_apply,
    hA, ← Polynomial.eval_map, Chebyshev.map_S, Canon.chebyshevS_eval_neg_eq_qInt]
  rfl

/-- **The even Kirby colourings agree**: at an odd level `k + 2` the combination of the even weights
of quantum `sl₂` at `z` is the official even Kirby colouring at `A = z`. -/
theorem solidTorus_evenColour {k : ℕ} (hk : Odd k) (z : ℂˣ) :
    solidTorus (Canon.RankOneBridge.evenColour k z) =
      (Export.evenKirbyColouring (k + 2)).map
        (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z) := by
  rw [solidTorus_evenColour_eq]
  congr 2
  obtain ⟨m, rfl⟩ := hk
  omega

end Published2.Links.EvenColour

end
