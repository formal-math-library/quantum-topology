/-
Move I on wirings from its core: the crossing with a curl after the contraction of the curl.
-/
import Canon.Lemmas.KhovanovRozansky.Moves.CrossingSwap
import Canon.Lemmas.KhovanovRozansky.Moves.CurlGlobal

/-!
# Move I on wirings from its core

Move I on wirings, `KhovanovRozansky.WiringCurl n`, is about one crossing with its four variables
and an arc along the curl.  Contracting that arc leaves a crossing at three variables, two of
whose ends carry the same variable `t`, over its two other ends.  For the left curl this is the
crossing `crossing s t v u t`, whose upper left and lower left ends are joined; for the right
curl it is `crossing s v t t u`, which is the former turned over.

So move I on wirings follows from its *core*, the statement that the complex of
`crossing s t (f 1) (f 0) t` over a boundary `f` that misses only `t` is the complex of an arc
with the parity shifted once, and from the symmetry of the complex of a crossing under turning
it over (`KhovanovRozansky.WiringCalculus.wiringCurl`).  The core is taken as a hypothesis, like
the calculus of wirings.
-/

open MatrixFactorization

namespace KhovanovRozansky

variable {n : ℕ}

/-- **Move I on wirings from its core.**  Given the calculus of wirings and move I for a crossing
whose upper left and lower left ends carry one variable (`hcore`), the complex of a crossing with
a left or a right curl, over its two free ends, is equivalent to the complex of an arc with the
parity shifted once. -/
theorem WiringCalculus.wiringCurl (C : WiringCalculus n)
    (hcore : ∀ (s : Bool) {ι : Type} (f : Fin 2 → ι), Function.Injective f → ∀ {t : ι},
      (∀ x, x ∉ Set.range f ↔ x = t) →
      ComplexEquiv
        (wiringComplex n [PieceCode.crossing s t (f 1) (f 0) t] f
          ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (n + 1) - MvPolynomial.X 0 ^ (n + 1)))
        (shiftIter 1 (wiringComplex n [PieceCode.arc (0 : Fin 2) 1] id
          ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (n + 1) -
            MvPolynomial.X 0 ^ (n + 1))))) :
    WiringCurl n := by
  intro s left
  cases left
  · -- the right curl: contract the arc from `0` to `3`, then turn the crossing over
    have e₁ : (![2, 1] : Fin 2 → ZMod 4) = (![0, 1, 2] : Fin 3 → ZMod 4) ∘ ![2, 1] := by
      funext x; fin_cases x <;> rfl
    have h₀ : ([PieceCode.crossing s (1 : ZMod 4) 0 3 2, .arc 0 3]).Perm
        [.arc 0 3, .crossing s 1 0 3 2] := List.Perm.swap _ _ _
    have h₁ := C.contract (![0, 1, 2] : Fin 3 → ZMod 4)
      (by decide) (i := 3) (j := 0) (by decide) (by decide) (![0, 1, 2, 0] : Fin 4 → Fin 3)
      (by decide) (by decide) (![2, 1] : Fin 2 → Fin 3) (by decide)
      ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (n + 1) - MvPolynomial.X 0 ^ (n + 1))
      [.crossing s 1 0 3 2] (by
        simp [wiringPiece_fst, PieceCode.potential, crossingPotential]
        ring)
    have h₂ := complexEquiv_wiringComplex_crossing_swap n s (1 : Fin 3) 0 0 2 [] []
      (![2, 1] : Fin 2 → Fin 3)
      ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (n + 1) - MvPolynomial.X 0 ^ (n + 1))
    have h₃ := hcore s (![2, 1] : Fin 2 → Fin 3) (by decide) (t := 0) (by decide)
    rw [← e₁] at h₁
    exact (((C.perm h₀ _ _).trans h₁).trans h₂).trans h₃
  · -- the left curl: contract the arc from `1` to `2`
    have e₁ : (![3, 0] : Fin 2 → ZMod 4) = (![0, 1, 3] : Fin 3 → ZMod 4) ∘ ![2, 0] := by
      funext x; fin_cases x <;> rfl
    have h₀ : ([PieceCode.crossing s (1 : ZMod 4) 0 3 2, .arc 1 2]).Perm
        [.arc 1 2, .crossing s 1 0 3 2] := List.Perm.swap _ _ _
    have h₁ := C.contract (![0, 1, 3] : Fin 3 → ZMod 4)
      (by decide) (i := 2) (j := 1) (by decide) (by decide) (![0, 1, 1, 2] : Fin 4 → Fin 3)
      (by decide) (by decide) (![2, 0] : Fin 2 → Fin 3) (by decide)
      ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (n + 1) - MvPolynomial.X 0 ^ (n + 1))
      [.crossing s 1 0 3 2] (by
        simp [wiringPiece_fst, PieceCode.potential, crossingPotential]
        ring)
    have h₃ := hcore s (![2, 0] : Fin 2 → Fin 3) (by decide) (t := 1) (by decide)
    rw [← e₁] at h₁
    exact ((C.perm h₀ _ _).trans h₁).trans h₃

end KhovanovRozansky
