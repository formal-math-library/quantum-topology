/-
The linear marked relations in the quiver Hecke algebra of two neighbouring colours.
-/
import Canon.Lemmas.FoamCategories.Invariance.MarkedSlide
import Canon.Lemmas.KacMoody.HalfMarkedStrand

/-!
# A linear double crossing in the quiver Hecke algebra

For colours `s ≠ t` with `Q_st(u, v) = a u + b v` and `Q_ts(u, v) = Q_st(v, u)`, as for
neighbouring nodes, the marked idempotents, dots and crossings of the opposite of
`R(N s + t)` satisfy `FoamCat.IsLinearMarked` (`FoamCat.isLinearMarked_markedLetters`).
-/

universe u w

namespace FoamCat

open KacMoody KLRAlgebra MulOpposite

variable {I : Type u} {k : Type w} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} {s t : I}

/-- In the opposite of `R(N s + t)`, for `Q_st(u, v) = a u + b v` and `Q_ts(u, v) = Q_st(v, u)`,
the marked elements satisfy `FoamCat.IsLinearMarked`. -/
theorem isLinearMarked_markedLetters (N : ℕ) (hst : s ≠ t) {a b : k}
    (hQ : Q s t = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1)
    (hQs : Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t)) :
    IsLinearMarked a b (markedP Q s t N) (markedX Q s t N) (markedT Q s t N) (N + 1) := by
  have hcard := card_markedLetters s t N
  have hv : ∀ {j : ℕ} (hj : j ≤ N) (x : Fin (Multiset.card (markedLetters s t N))),
      markedSeq s t N hj x = if x.1 = j then t else s := fun hj x => markedSeq_apply s t N hj x
  have key : ∀ j c : ℕ, c + 1 < N + 1 → (j = c ∨ j = c + 1) →
      markedP Q s t N j * (markedT Q s t N c * markedX Q s t N c) =
          markedP Q s t N j * (markedX Q s t N (c + 1) * markedT Q s t N c) ∧
        markedP Q s t N j * (markedT Q s t N c * markedX Q s t N (c + 1)) =
          markedP Q s t N j * (markedX Q s t N c * markedT Q s t N c) := by
    intro j c hc hjc
    have hj : j ≤ N := by omega
    have hne : markedSeq s t N hj (lo ⟨c, by rw [hcard]; omega⟩) ≠
        markedSeq s t N hj (hi ⟨c, by rw [hcard]; omega⟩) := by
      simp only [hv, lo_val, hi_val]
      rcases hjc with rfl | rfl
      · simp only [Nat.succ_ne_self, if_true, if_false]
        exact hst.symm
      · simp only [(Nat.succ_ne_self c).symm, if_true, if_false]
        exact hst
    have hP : wordIdem Q (markedLetters s t N) (markedWord s t N j) =
        idem Q (markedSeq s t N hj) := wordIdem_of_eq _
    have h1 := crossSum_mul_dotSum_lo_of_ne Q hne
    have h2 := crossSum_mul_dotSum_hi_of_ne Q hne
    simp only [markedP, markedT, markedX, ← op_mul, hP,
      crossAt_of_lt Q (show c < Multiset.card (markedLetters s t N) - 1 by rw [hcard]; omega),
      dotAt_of_lt Q (show c < Multiset.card (markedLetters s t N) by rw [hcard]; omega),
      dotAt_of_lt Q (show c + 1 < Multiset.card (markedLetters s t N) by rw [hcard]; omega)]
    exact ⟨congrArg op h2.symm, congrArg op h1.symm⟩
  exact
    { toIsMarkedHecke := hQ ▸ isMarkedHecke_markedLetters Q s t N hst hQs
      dot_slide := fun j c hc hjc => (key j c hc hjc).1
      dot_slide' := fun j c hc hjc => (key j c hc hjc).2 }

end FoamCat
