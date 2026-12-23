/-
An arc from a variable to itself is a circle.
-/
import Canon.Lemmas.KhovanovRozansky.Moves.Locality
import Canon.Lemmas.MatrixFactorization.RankOneRestrict

/-!
# An arc from a variable to itself is a circle

The factorization `L^t_t` of an arc whose two ends are one variable `x_t` is the Koszul
factorization of the pair `((n + 1) x_tⁿ, 0)`.  Over the polynomial ring in the variables other
than `x_t` its differential matches `x_tⁱ` times the first basis element with `(n + 1) x_tⁱ⁺ⁿ`
times the second, so it is homotopy equivalent to the free module on `x_tⁱ` times the second
basis element for `i < n`, with zero differential: the factorization `A⟨1⟩` of a circle.

## Main results

* `KhovanovRozansky.complexEquiv_wiringComplex_arc_self`: the wiring that consists of one arc
  from `t` to `t`, over the variables other than `t`, has the complex of the circle.
* `KhovanovRozansky.complexEquiv_wiringComplex_loop`: in any wiring, an arc from `t` to `t`,
  where `t` occurs in no other factor and is not on the boundary, may be replaced by a circle.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {ι ι' κ : Type} {n : ℕ}

/-- The polynomial `π` of an arc whose two ends are one variable `x_t` is `(n + 1) x_tⁿ`. -/
theorem arcPoly_X_self (n : ℕ) (t : ι) :
    arcPoly n (MvPolynomial.X t : MvPolynomial ι ℚ) (MvPolynomial.X t)
      = MvPolynomial.monomial (Finsupp.single t n) ((n : ℚ) + 1) := by
  unfold arcPoly
  rw [Finset.sum_congr rfl (fun k hk => by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, MvPolynomial.X_pow_eq_monomial,
    ← map_natCast (MvPolynomial.C : ℚ →+* MvPolynomial ι ℚ), MvPolynomial.C_mul_monomial,
    mul_one]
  push_cast
  rfl

section

variable {t : ι} {w : MvPolynomial ι ℚ}
  (h : (MvPolynomial.X t ^ (n + 1) - MvPolynomial.X t ^ (n + 1) : MvPolynomial ι ℚ) = w)

/-- The differential of the factorization of an arc from a variable `x_t` to itself takes the
first basis element to `(n + 1) x_tⁿ` times the second. -/
theorem arcFactorizationB_self_d_zero :
    ((arcFactorizationB n t t).ofEq h).d (((arcFactorizationB n t t).ofEq h).basis (0 : Fin 2))
      = (MvPolynomial.monomial (Finsupp.single t n) ((n : ℚ) + 1) : MvPolynomial ι ℚ) •
        ((arcFactorizationB n t t).ofEq h).basis (1 : Fin 2) := by
  rw [← arcPoly_X_self]
  show Matrix.toLin' !![0, (MvPolynomial.X t - MvPolynomial.X t : MvPolynomial ι ℚ);
      arcPoly n (MvPolynomial.X t) (MvPolynomial.X t), 0]
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) 0)
    = arcPoly n (MvPolynomial.X t : MvPolynomial ι ℚ) (MvPolynomial.X t)
      • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) 1
  funext i
  fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec]

/-- The differential of the factorization of an arc from a variable to itself vanishes on the
second basis element. -/
theorem arcFactorizationB_self_d_one :
    ((arcFactorizationB n t t).ofEq h).d (((arcFactorizationB n t t).ofEq h).basis (1 : Fin 2))
      = 0 := by
  show Matrix.toLin' !![0, (MvPolynomial.X t - MvPolynomial.X t : MvPolynomial ι ℚ);
      arcPoly n (MvPolynomial.X t) (MvPolynomial.X t), 0]
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) 1) = 0
  funext i
  fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec]

end

/-- **An arc from a variable to itself is a circle.**  Let `t` be the only variable outside the
image of `e`.  Over the polynomial ring in the variables other than `t`, the complex of the
wiring that consists of one arc from `t` to `t` is equivalent to the complex of the wiring that
consists of one circle. -/
theorem complexEquiv_wiringComplex_arc_self {e : ι' → ι} (he : Function.Injective e) {t : ι}
    (ht : ∀ x, x ∉ Set.range e ↔ x = t) :
    ComplexEquiv (wiringComplex n [PieceCode.arc t t] e 0)
      (wiringComplex n [PieceCode.circle] id 0) := by
  have h : (MvPolynomial.X t ^ (n + 1) - MvPolynomial.X t ^ (n + 1) : MvPolynomial ι ℚ)
      = MvPolynomial.rename e 0 := by
    rw [map_zero, sub_self]
  have h' : (0 : MvPolynomial ι' ℚ) = MvPolynomial.rename id 0 := (map_zero _).symm
  rw [wiringComplex_of (n := n) [PieceCode.arc t t] e 0 he h,
    wiringComplex_of (n := n) [PieceCode.circle] id 0 Function.injective_id h']
  have : IsEmpty {i // i ∉ Set.range (id : ι' → ι')} := ⟨fun x => x.2 ⟨x.1, rfl⟩⟩
  let c : Fin n ≃ Fin n × ({i // i ∉ Set.range (id : ι' → ι')} →₀ ℕ) :=
    ⟨fun i => (i, 0), fun y => y.1, fun _ => rfl, fun _ => Prod.ext rfl (Subsingleton.elim _ _)⟩
  obtain ⟨i⟩ := GradedFactorization.nonempty_hmfIso_restrict_of_two he
    ((arcFactorizationB n t t).ofEq h) ht (g₀ := (0 : Fin 2)) (g₁ := (1 : Fin 2))
    (show (0 : Fin 2) ≠ 1 by decide) (show ∀ g : Fin 2, g = 0 ∨ g = 1 by decide)
    (q := (n : ℚ) + 1) (by positivity) (arcFactorizationB_self_d_zero h)
    (arcFactorizationB_self_d_one h) (show (0 : ZMod 2) = 1 + 1 by decide)
    (show ((n : ℤ) + 1 - 2 * n) + 2 * n = 0 + (n + 1) by ring)
    (((loopFactor ι' n).ofEq h').restrict id Function.injective_id)
    (LinearMap.ext fun _ => rfl) c (fun _ => rfl) (fun i => by
      show (2 * ((i : ℕ) : ℤ) + 1 - n)
          + 2 * ((Finsupp.degree (0 : {i // i ∉ Set.range (id : ι' → ι')} →₀ ℕ) : ℕ) : ℤ)
        = ((n : ℤ) + 1 - 2 * n) + 2 * ((i : ℕ) : ℤ)
      rw [map_zero]
      push_cast
      ring)
  exact (ComplexEquiv.of_iso ((HomologicalComplex.singleMapHomologicalComplex
      (ofEqFunctor h ⋙ restrictFunctor e he n 0) (ComplexShape.up ℤ) 0).app
        (arcFactorizationB n t t))).trans
    ((ComplexEquiv.single_of_hmfIso i).trans
      (ComplexEquiv.of_iso ((HomologicalComplex.singleMapHomologicalComplex
        (ofEqFunctor h' ⋙ restrictFunctor id Function.injective_id n 0) (ComplexShape.up ℤ)
          0).app (loopFactor ι' n))).symm)

/-- **The circle.**  An arc from a variable `t` to itself, where `t` occurs in no other factor
and is not on the boundary, may be replaced by a circle, the variable `t` being removed. -/
theorem complexEquiv_wiringComplex_loop (e : ι' → ι) (he : Function.Injective e) {t : ι}
    (ht : ∀ x, x ∉ Set.range e ↔ x = t) (f' : κ → ι') (hf' : Function.Injective f')
    (w : MvPolynomial κ ℚ) (l : List (PieceCode ι'))
    (hw : (wiringPiece n l).1 = MvPolynomial.rename f' w) :
    ComplexEquiv
      (wiringComplex n (PieceCode.arc t t :: l.map (PieceCode.map e)) (e ∘ f') w)
      (wiringComplex n (PieceCode.circle :: l) f' w) := by
  have hl : l.map (PieceCode.map id) = l := by
    rw [List.map_congr_left fun p _ => p.map_id, List.map_id']
  have hpot : (wiringPiece n ([PieceCode.arc t t].map (PieceCode.map id)
      ++ l.map (PieceCode.map e))).1 = MvPolynomial.rename (e ∘ f') w := by
    rw [wiringPiece_fst] at hw ⊢
    have h₁ : ([PieceCode.arc t t].map (PieceCode.potential n ∘ PieceCode.map id)).sum = 0 := by
      simp [PieceCode.map, PieceCode.potential]
    have h₂ : l.map (PieceCode.potential n ∘ PieceCode.map e)
        = (l.map (PieceCode.potential n)).map (MvPolynomial.rename e) := by
      rw [List.map_map]
      exact List.map_congr_left fun p _ => p.potential_map e
    rw [← MvPolynomial.rename_rename, ← hw, map_list_sum, List.map_append, List.sum_append,
      List.map_map, List.map_map, h₁, h₂, zero_add]
  have key := complexEquiv_wiringComplex_of_local (n := n) (jν := e) (jν' := id) (iν := id)
    (iν' := id) (g := e) (g' := id) (k := id) (f₀ := f') Function.injective_id
    Function.injective_id he Function.injective_id Function.injective_id hf' (fun _ => rfl)
    (fun _ => rfl) (fun x => Or.inl ⟨x, rfl⟩) (fun x => Or.inl ⟨x, rfl⟩)
    (fun x y hxy => ⟨y, hxy.symm⟩) (fun x _ _ => ⟨x, rfl⟩) [PieceCode.arc t t]
    [PieceCode.circle] l 0 w 0 (by rw [map_zero]; exact sub_self _) (map_zero _).symm hpot
    (complexEquiv_wiringComplex_arc_self he ht)
  rw [hl] at key
  exact key

end KhovanovRozansky
