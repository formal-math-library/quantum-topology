import Canon.Lemmas.KLR.Basic

/-!
# Double crossings for a matrix that is not symmetric in its variables

In `KLRAlgebra Q ν` the double crossing of two strands of different colours `i`, `j` is
`Q i j` evaluated at the dots of the two strands. This file records the case of the polynomials
`u² + v` and `u + v²`, which tell the two variables apart: for `Q i j = u² + v` the double
crossing is `x_a² + x_{a+1}`, and for `Q i j = u + v²` it is `x_a + x_{a+1}²`. For two colours
`0`, `1` and `Q 0 1 = u² + v` over `ℤ`, the elements `x_a² + x_{a+1}` and `x_a + x_{a+1}²` of
`R(i + j)` on the sequence `0 1` are different (`KLRAlgebra.sq_add_ne_add_sq`), by the
one-dimensional representation at a zero of `Q 0 1` (`KLRAlgebra.pairPoint`).  For `Q i j = u - v`,
the polynomial of an arrow, the double crossing is `x_a - x_{a+1}`, which is not `x_a + x_{a+1}`.
-/

universe u v

open Finset

namespace KLRAlgebra

section Eval

variable {k : Type v} [CommRing k] {A : Type*} [Semiring A] [Algebra k A]

/-- The value of `u²` at `x`, `y`, with `e` in the place of `1`. -/
theorem evalTwo_X_zero_sq (e x y : A) :
    evalTwo (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) k) e x y = e * x ^ 2 := by
  have := evalTwo_monomial (k := k) (Finsupp.single 0 2) 1 e x y
  simpa [MvPolynomial.X_pow_eq_monomial] using this

/-- The value of `v²` at `x`, `y`, with `e` in the place of `1`. -/
theorem evalTwo_X_one_sq (e x y : A) :
    evalTwo (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) k) e x y = e * y ^ 2 := by
  have := evalTwo_monomial (k := k) (Finsupp.single 1 2) 1 e x y
  simpa [MvPolynomial.X_pow_eq_monomial] using this

end Eval

section DoubleCrossing

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {ν : Multiset I}

/-- If `Q i j = u² + v` for the colours `i`, `j` of the strands `a`, `a + 1`, their double
crossing is `x_a² + x_{a+1}`. -/
theorem cross_mul_cross_of_sq_add {a : Fin (Multiset.card ν - 1)} {s : Seq ν}
    (h : s (lo a) ≠ s (hi a))
    (hQ : Q (s (lo a)) (s (hi a)) = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1) :
    cross Q a (s.swap a) * cross Q a s = dot Q (lo a) s ^ 2 + dot Q (hi a) s := by
  rw [cross_mul_cross_of_ne Q h, hQ, evalTwo_add, evalTwo_X_zero_sq, evalTwo_X_one,
    idem_mul_dot, pow_two, ← mul_assoc, idem_mul_dot]

/-- If `Q i j = u + v²` for the colours `i`, `j` of the strands `a`, `a + 1`, their double
crossing is `x_a + x_{a+1}²`. -/
theorem cross_mul_cross_of_add_sq {a : Fin (Multiset.card ν - 1)} {s : Seq ν}
    (h : s (lo a) ≠ s (hi a))
    (hQ : Q (s (lo a)) (s (hi a)) = MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2) :
    cross Q a (s.swap a) * cross Q a s = dot Q (lo a) s + dot Q (hi a) s ^ 2 := by
  rw [cross_mul_cross_of_ne Q h, hQ, evalTwo_add, evalTwo_X_one_sq, evalTwo_X_zero,
    idem_mul_dot, pow_two, ← mul_assoc, idem_mul_dot]

/-- If `Q i j = u - v` for the colours `i`, `j` of the strands `a`, `a + 1`, their double
crossing is `x_a - x_{a+1}`. -/
theorem cross_mul_cross_of_sub {a : Fin (Multiset.card ν - 1)} {s : Seq ν}
    (h : s (lo a) ≠ s (hi a))
    (hQ : Q (s (lo a)) (s (hi a)) = MvPolynomial.X 0 - MvPolynomial.X 1) :
    cross Q a (s.swap a) * cross Q a s = dot Q (lo a) s - dot Q (hi a) s := by
  have e := evalTwo_add (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) k)
    (MvPolynomial.X 1) (idem Q s) (dot Q (lo a) s) (dot Q (hi a) s)
  rw [sub_add_cancel, evalTwo_X_zero, evalTwo_X_one, idem_mul_dot, idem_mul_dot] at e
  rw [cross_mul_cross_of_ne Q h, hQ, eq_sub_of_add_eq e.symm]

end DoubleCrossing

section Point

/-- The values of the two dots in the one-dimensional representation `pairPoint`: `x` on the first
strand and `y` on the second. -/
def pairDot (x y : ℤ) (b : Fin (Multiset.card ({0, 1} : Multiset (Fin 2)))) : ℤ :=
  if b.1 = 0 then x else y

/-- The images of the idempotents in the one-dimensional representation `pairPoint`: `1` for
the sequence that starts with the colour `0`, and `0` for the other one. -/
def pairIdem (s : Seq ({0, 1} : Multiset (Fin 2))) : ℤ :=
  if s.1 ⟨0, by decide⟩ = 0 then 1 else 0

/-- The sequence `0 1` of `Seq(i + j)`, as a function. -/
def pairCol (b : Fin (Multiset.card ({0, 1} : Multiset (Fin 2)))) : Fin 2 :=
  if b.1 = 0 then 0 else 1

/-- A function on the two strands whose values form the multiset `{0, 1}` and whose value on the
first strand is `0` is `pairCol`. -/
theorem pairCol_of_map_eq : ∀ f : Fin (Multiset.card ({0, 1} : Multiset (Fin 2))) → Fin 2,
    (univ : Finset (Fin (Multiset.card ({0, 1} : Multiset (Fin 2))))).val.map f = {0, 1} →
    f ⟨0, by decide⟩ = 0 → f = pairCol := by
  decide

/-- The values of `pairCol` form the multiset `{0, 1}`. -/
theorem map_pairCol : (univ : Finset (Fin (Multiset.card ({0, 1} : Multiset (Fin 2))))).val.map
    pairCol = {0, 1} := by
  decide

/-- `R(i + j)` has one pair of neighbouring strands. -/
theorem pair_pos : ∀ a : Fin (Multiset.card ({0, 1} : Multiset (Fin 2)) - 1), a.1 = 0 := by
  decide

variable (Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℤ)

section Zero

variable {x y : ℤ} (hQ : evalTwo (Q 0 1) 1 x y = 0)

include hQ in
/-- If `Q 0 1` vanishes at `x`, `y`, the map that sends the idempotents to `pairIdem`, the dots to
`pairDot x y` and the crossings to `0` takes the same value on the two sides of every relation of
`R(i + j)`. -/
theorem pairPoint_rel ⦃p q : FreeAlgebra ℤ (Gen ({0, 1} : Multiset (Fin 2)))⦄
    (h : Rel Q ({0, 1} : Multiset (Fin 2)) p q) :
    FreeAlgebra.lift ℤ (genMap pairIdem (pairDot x y) (fun _ => 0)) p =
      FreeAlgebra.lift ℤ (genMap pairIdem (pairDot x y) (fun _ => 0)) q := by
  have hν : ({0, 1} : Multiset (Fin 2)).Nodup := by decide
  have inj : ∀ (s : Seq ({0, 1} : Multiset (Fin 2)))
      (a : Fin (Multiset.card ({0, 1} : Multiset (Fin 2)) - 1)), s (lo a) ≠ s (hi a) :=
    fun s a h' => lo_ne_hi a (Seq.injective_of_nodup hν s h')
  have hE' : ∀ s t : Seq ({0, 1} : Multiset (Fin 2)), s ≠ t → pairIdem s * pairIdem t = 0 := by
    intro s t hst
    unfold pairIdem
    split_ifs with h1 h2
    · exact absurd (Subtype.ext ((pairCol_of_map_eq s.1 s.2 h1).trans
        (pairCol_of_map_eq t.1 t.2 h2).symm)) hst
    all_goals simp
  have hε : ∑ s : Seq ({0, 1} : Multiset (Fin 2)), pairIdem s = 1 := by
    refine (Fintype.sum_eq_single (f := pairIdem)
      (⟨pairCol, map_pairCol⟩ : Seq ({0, 1} : Multiset (Fin 2))) fun t ht => ?_).trans rfl
    unfold pairIdem
    rw [if_neg]
    exact fun h0 => ht (Subtype.ext (pairCol_of_map_eq t.1 t.2 h0))
  have := genMap_rel Q pairIdem (pairDot x y) (fun _ => (0 : ℤ)) 1
    (fun s => by unfold pairIdem; split_ifs <;> simp) hE' hε
    (fun _ _ => mul_comm _ _) (fun _ _ => by simp)
    (fun _ _ _ => by rw [mul_comm (pairDot x y _)]) (fun a s h' => absurd h' (inj s a))
    (fun a s _ => by
      rw [zero_mul, zero_mul]
      unfold pairIdem
      split_ifs with h1
      · have hs := pairCol_of_map_eq s.1 s.2 h1
        have ha := pair_pos a
        have e0 : s (lo a) = 0 := by
          show s.1 (lo a) = 0
          rw [hs]; simp [pairCol, ha]
        have e1 : s (hi a) = 1 := by
          show s.1 (hi a) = 1
          rw [hs]; simp [pairCol]
        rw [e0, e1, show pairDot x y (lo a) = x by simp [pairDot, ha],
          show pairDot x y (hi a) = y by simp [pairDot], hQ]
      · rw [evalTwo_eq_mul, zero_mul])
    (fun _ _ _ _ => by simp) (fun _ _ _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp)
    (fun a s h' => absurd h' (inj s a)) (fun a s h' => absurd h' (inj s a))
    (fun _ _ _ _ _ => by simp)
    (fun a b s h' h1 _ => by
      exfalso
      have := Seq.injective_of_nodup hν s h1
      have := congrArg Fin.val this
      simp only [lo_val, hi_val] at this
      omega) h
  simpa using this

/-- The one-dimensional representation of `R(i + j)` over `ℤ` at a zero `x`, `y` of `Q 0 1`: the
idempotent of the sequence `0 1` goes to `1`, its two dots to `x` and `y`, and the other idempotent
and the crossings to `0`. -/
noncomputable def pairPoint : KLRAlgebra Q ({0, 1} : Multiset (Fin 2)) →ₐ[ℤ] ℤ :=
  lift Q _ (pairPoint_rel Q hQ)

/-- The values of the representation at the dots of the sequence `0 1`. -/
theorem pairPoint_dot (a : Fin (Multiset.card ({0, 1} : Multiset (Fin 2)) - 1))
    {s : Seq ({0, 1} : Multiset (Fin 2))} (h0 : s (lo a) = 0) :
    pairPoint Q hQ (dot Q (lo a) s) = x ∧ pairPoint Q hQ (dot Q (hi a) s) = y := by
  have ha := pair_pos a
  have hlo : lo a = ⟨0, by decide⟩ := Fin.ext ha
  have h1 : pairIdem s = 1 := by
    unfold pairIdem
    rw [if_pos (by rw [← hlo]; exact h0)]
  constructor <;> simp [pairPoint, lift_dot, genMap, h1, pairDot, ha]

end Zero

section Values

variable {Q} (a : Fin (Multiset.card ({0, 1} : Multiset (Fin 2)) - 1))
  {s : Seq ({0, 1} : Multiset (Fin 2))} (h0 : s (lo a) = 0)

include h0 in
/-- The colours of the sequence `0 1`. -/
theorem pair_colours : s (lo a) ≠ s (hi a) ∧ Q (s (lo a)) (s (hi a)) = Q 0 1 := by
  have hne : s (lo a) ≠ s (hi a) := fun h' =>
    lo_ne_hi a (Seq.injective_of_nodup (by decide) s h')
  have h2 : ∀ x : Fin 2, (0 : Fin 2) ≠ x → x = 1 := by decide
  rw [h0, h2 _ fun h => hne (h0.trans h)]
  exact ⟨by decide, rfl⟩

end Values

/-- In `R(i + j)` over `ℤ`, for a matrix with `Q 0 1 = u² + v` and on the sequence `0 1`, the
element `x_a² + x_{a+1}` is different from `x_a + x_{a+1}²`. -/
theorem sq_add_ne_add_sq (hQ : Q 0 1 = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1)
    (a : Fin (Multiset.card ({0, 1} : Multiset (Fin 2)) - 1))
    (s : Seq ({0, 1} : Multiset (Fin 2))) (h0 : s (lo a) = 0) :
    dot Q (lo a) s ^ 2 + dot Q (hi a) s ≠ dot Q (lo a) s + dot Q (hi a) s ^ 2 := by
  intro h
  have hz : evalTwo (Q 0 1) 1 (1 : ℤ) (-1) = 0 := by
    rw [hQ, evalTwo_add, evalTwo_X_zero_sq, evalTwo_X_one]
    rfl
  have h2 := congrArg (pairPoint Q hz) h
  rw [map_add, map_add, map_pow, map_pow, (pairPoint_dot Q hz a h0).1,
    (pairPoint_dot Q hz a h0).2] at h2
  norm_num at h2

/-- In `R(i + j)` over `ℤ`, for a matrix with `Q 0 1 = u² + v`, the double crossing on the
sequence `0 1` is not `x_a + x_{a+1}²`, the element that `Q 0 1` with its two variables
exchanged would give. -/
theorem cross_mul_cross_ne_add_sq (hQ : Q 0 1 = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1)
    (a : Fin (Multiset.card ({0, 1} : Multiset (Fin 2)) - 1))
    (s : Seq ({0, 1} : Multiset (Fin 2))) (h0 : s (lo a) = 0) :
    cross Q a (s.swap a) * cross Q a s ≠ dot Q (lo a) s + dot Q (hi a) s ^ 2 := by
  obtain ⟨h, h'⟩ := pair_colours (Q := Q) a h0
  rw [cross_mul_cross_of_sq_add Q h (h'.trans hQ)]
  exact sq_add_ne_add_sq Q hQ a s h0

/-- In `R(i + j)` over `ℤ`, for a matrix with `Q 0 1 = u - v`, the double crossing on the sequence
`0 1` is not `x_a + x_{a+1}`. -/
theorem cross_mul_cross_ne_add (hQ : Q 0 1 = MvPolynomial.X 0 - MvPolynomial.X 1)
    (a : Fin (Multiset.card ({0, 1} : Multiset (Fin 2)) - 1))
    (s : Seq ({0, 1} : Multiset (Fin 2))) (h0 : s (lo a) = 0) :
    cross Q a (s.swap a) * cross Q a s ≠ dot Q (lo a) s + dot Q (hi a) s := by
  obtain ⟨h, h'⟩ := pair_colours (Q := Q) a h0
  rw [cross_mul_cross_of_sub Q h (h'.trans hQ)]
  intro e
  have hz : evalTwo (Q 0 1) 1 (1 : ℤ) 1 = 0 := by
    have := evalTwo_add (Q 0 1) (MvPolynomial.X 1) 1 (1 : ℤ) 1
    rw [hQ, sub_add_cancel, evalTwo_X_zero, evalTwo_X_one] at this
    rw [hQ]
    exact left_eq_add.1 (this.trans (add_comm _ _))
  have h2 := congrArg (pairPoint Q hz) e
  rw [map_sub, map_add, (pairPoint_dot Q hz a h0).1, (pairPoint_dot Q hz a h0).2] at h2
  norm_num at h2

end Point

end KLRAlgebra
