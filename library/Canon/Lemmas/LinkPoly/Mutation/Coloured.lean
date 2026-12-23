import Canon.Lemmas.LinkPoly.ChebyshevBasis
import Canon.Lemmas.LinkPoly.ColoredJones
import Canon.Lemmas.LinkPoly.Mutation.BracketTurn
import Canon.Lemmas.LinkPoly.Mutation.Turn

/-!
# Coloured Jones polynomials and cables of a mutant of a knot

A diagram of a knot and the diagram with a disc turned over have the same multi-bracket with
every colour, so the same coloured Jones polynomials and cables with the same Kauffman bracket.

* `Diagram.PD.DiscMutation.multiBracketAt_eq`: the multi-brackets agree in every colour.
* `Diagram.PD.DiscMutation.bracketAt_cable_eq`: so do the brackets of the cables.
* `Diagram.PD.DiscMutation.coloredJones_eq`: so do the coloured Jones polynomials.
-/

namespace Diagram

namespace PD

open Polynomial LinkPoly LaurentPolynomial

namespace DiscMutation

variable {D D' : PD} (M : DiscMutation D D')

include M in
/-- **The multi-bracket of a knot in every colour is kept by a turn of a disc.** -/
theorem multiBracketAt_eq (h1 : D.numComponentsB = 1) {R : Type*} [CommRing R] (A : Rˣ)
    (p : R[X]) :
    multiBracketAt A D (fun _ => p) = multiBracketAt A D' fun _ => p := by
  classical
  have h1' : D'.numComponentsB = 1 := M.numComponentsB_eq.trans h1
  nontriviality R
  have huniq : ∀ {E : PD}, E.numComponentsB = 1 → Nonempty (Unique E.Component) := fun {E} h => by
    rw [← Fintype.card_eq_one_iff_nonempty_unique, E.card_component, h]
  obtain ⟨hu⟩ := huniq h1
  obtain ⟨hu'⟩ := huniq h1'
  set F : R[X] →ₗ[R] R := Polynomial.lsum fun k =>
    LinearMap.mulRight R (bracketAt A (D.cable fun _ => k) - bracketAt A (D'.cable fun _ => k))
  have hF : ∀ q : R[X], F q =
      multiBracketAt A D (fun _ => q) - multiBracketAt A D' fun _ => q := fun q => by
    rw [multiBracketAt_of_unique, multiBracketAt_of_unique, ← Finset.sum_sub_distrib]
    simp only [F, Polynomial.lsum_apply, Polynomial.sum_def, LinearMap.mulRight_apply, mul_sub]
  have hS : ∀ n : ℕ, F (Chebyshev.S R (n : ℤ)) = 0 := fun n => by
    have h := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom R) A)
      (M.multiBracket_chebyshevS_eq h1 h1' n)
    rw [eval₂_multiBracket, eval₂_multiBracket] at h
    simp only [Polynomial.Chebyshev.map_S] at h
    rw [hF, h, sub_self]
  have key : ∀ (n : ℕ) (q : R[X]), q.degree < n → F q = 0 := by
    intro n
    induction n with
    | zero => intro q hq; rw [Polynomial.degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 hq), map_zero]
    | succ n ih =>
      intro q hq
      have hlt : (q - q.coeff n • Chebyshev.S R (n : ℤ)).degree < n := by
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro k hk
        rw [Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul]
        rcases hk.eq_or_lt with rfl | hk'
        · have hc : (Chebyshev.S R (n : ℤ)).coeff n = 1 := by
            have h := (monic_chebyshevS_map R n).coeff_natDegree
            rwa [Polynomial.natDegree_eq_of_degree_eq_some (degree_chebyshevS_map R n)] at h
          rw [hc, mul_one, sub_self]
        · rw [Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hq (by exact_mod_cast hk')),
            Polynomial.coeff_eq_zero_of_degree_lt (p := Chebyshev.S R (n : ℤ))
              (by rw [degree_chebyshevS_map]; exact_mod_cast hk'), mul_zero, sub_zero]
      have h := ih _ hlt
      rwa [map_sub, map_smul, hS, smul_zero, sub_zero] at h
  have h := key (p.natDegree + 1) p (lt_of_le_of_lt Polynomial.degree_le_natDegree
    (by exact_mod_cast Nat.lt_succ_self _))
  rw [hF] at h
  exact sub_eq_zero.1 h

include M in
/-- **Cables of a knot and of its mutant have the same bracket.** -/
theorem bracketAt_cable_eq (h1 : D.numComponentsB = 1) {R : Type*} [CommRing R] (A : Rˣ) (k : ℕ) :
    bracketAt A (D.cable fun _ => k) = bracketAt A (D'.cable fun _ => k) := by
  nontriviality R
  rw [← multiBracketAt_monomial, ← multiBracketAt_monomial]
  exact M.multiBracketAt_eq h1 A _

include M in
/-- **The coloured Jones polynomials of a knot are kept by a turn of a disc** that keeps the signs
of the crossings. -/
theorem coloredJones_eq (h1 : D.numComponentsB = 1) {o : D.Orientation} {o' : D'.Orientation}
    (hsign : ∀ c, D'.sign o' (M.crossing c) = D.sign o c) (n : ℕ) :
    coloredJones D o n = coloredJones D' o' n := by
  have hw : D'.writhe o' = D.writhe o :=
    (Fintype.sum_equiv M.crossing (fun c => D.sign o c) _ fun c => (hsign c).symm).symm
  rw [coloredJones_eq_multiBracket, coloredJones_eq_multiBracket, hw,
    D.card_component, D'.card_component, M.numComponentsB_eq]
  unfold multiBracket
  rw [M.multiBracketAt_eq h1]

end DiscMutation

end PD

end Diagram
