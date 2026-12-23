import Canon.Lemmas.JonesApproximation.AnswerBound
import Canon.Lemmas.JonesApproximation.PlatFormula.Parity

/-!
# Codes of instances and short answers

Two facts about the strings of the additive approximation problem for the Jones polynomial of
a plat closure whose instances carry an orientation and an accuracy: the code of an instance
determines what the problem asks, and every string has a valid answer whose length is bounded
by a polynomial in the length of the string.

## Main statements

* `JonesApproximation.instanceCode_inj`: an instance is determined by its code.
* `JonesApproximation.norm_eval₂_jones_platClosure_exp_le`: the value of the Jones polynomial
  of the plat closure of a word on `2n` strands, with `e^{πi/r}` as the square root of the
  variable, has absolute value at most `d ^ (n - 1)`, `d = 2 cos(π/r)`.
* `JonesApproximation.exists_polynomial_short_answer_instance`: there is a polynomial `B₀` such
  that every string `x` has an answer of length at most `B₀` of the length of `x` that lies in
  the window `(1 / M) d ^ (n - 1)` around the value of the Jones polynomial for every instance
  that `x` is the code of.
-/

namespace JonesApproximation

open JonesRep Diagram LinkPoly LaurentPolynomial

/-- The letters of a braid word are written by twice as many numbers. -/
theorem wordCode.length_wordNumbers {n : ℕ} (w : List (Fin (2 * n - 1) × Bool)) :
    (wordCode.wordNumbers w).length = 2 * w.length := by
  unfold wordCode.wordNumbers
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_cons,
      List.length_cons, List.length_nil]
    omega

/-- Two lists made of two values for each member of the same list are equal only if the values
agree at each member. -/
theorem eq_of_flatMap_pair_eq {ι α : Type*} {f g f' g' : ι → α} {l : List ι}
    (h : (l.flatMap fun c => [f c, g c]) = l.flatMap fun c => [f' c, g' c]) :
    ∀ c ∈ l, f c = f' c ∧ g c = g' c := by
  induction l with
  | nil => intro c hc; simp at hc
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons] at h
    have h1 : f a = f' a := List.head_eq_of_cons_eq h
    have h2 : g a = g' a := List.head_eq_of_cons_eq (List.tail_eq_of_cons_eq h)
    have h3 := List.tail_eq_of_cons_eq (List.tail_eq_of_cons_eq h)
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨h1, h2⟩
    · exact ih h3 c hc

/-- **An orientation is determined by the numbers that write it.** -/
theorem instanceCode.orientationNumbers_inj {D : PD} {o o' : D.Orientation} :
    orientationNumbers o = orientationNumbers o' ↔ o = o' := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have hb : ∀ a b : Bool, a.toNat = b.toNat → a = b := by decide
  obtain ⟨h₁, h₂⟩ := List.append_inj' h (by simp)
  have hl : o.loopDir = o'.loopDir :=
    funext fun i => hb _ _ (List.map_inj_left.1 h₂ i (List.mem_finRange i))
  have hd : o.out = o'.out := funext fun ⟨c, i⟩ => by
    obtain ⟨h0, h1⟩ := eq_of_flatMap_pair_eq h₁ c (List.mem_finRange c)
    fin_cases i
    · exact hb _ _ h0
    · exact hb _ _ h1
    · exact (o.out_opp (c, 0)).trans ((congrArg not (hb _ _ h0)).trans (o'.out_opp (c, 0)).symm)
    · exact (o.out_opp (c, 1)).trans ((congrArg not (hb _ _ h1)).trans (o'.out_opp (c, 1)).symm)
  cases o
  cases o'
  cases hl
  cases hd
  rfl

/-- **An instance is determined by its code**: by its accuracy, the number of strands, the braid
word and the orientation of the plat closure. -/
theorem instanceCode_inj {n n' : ℕ} {w : List (Fin (2 * n - 1) × Bool)}
    {w' : List (Fin (2 * n' - 1) × Bool)} {o : (Braid.platClosure n w).Orientation}
    {o' : (Braid.platClosure n' w').Orientation} {N N' : ℕ} :
    instanceCode n w o N = instanceCode n' w' o' N' ↔
      N = N' ∧ (⟨n, w, o⟩ : Σ (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)),
        (Braid.platClosure n w).Orientation) = ⟨n', w', o'⟩ := by
  refine ⟨fun h => ?_, fun ⟨hN, h⟩ => by cases hN; cases h; rfl⟩
  have e : ∀ (m : ℕ) (v : List (Fin (2 * m - 1) × Bool))
      (p : (Braid.platClosure m v).Orientation) (L : ℕ),
      instanceCode m v p L = wordCode.unaryCode (L :: m :: v.length ::
        (wordCode.wordNumbers v ++ instanceCode.orientationNumbers p)) := by
    intro m v p L
    simp [instanceCode, wordCode, wordCode.unaryCode]
  rw [e, e, wordCode.unaryCode_inj] at h
  obtain ⟨hN, h⟩ := List.cons.inj h
  obtain ⟨rfl, h⟩ := List.cons.inj h
  obtain ⟨hl, h⟩ := List.cons.inj h
  obtain ⟨hw, ho⟩ := List.append_inj h
    (by rw [wordCode.length_wordNumbers, wordCode.length_wordNumbers, hl])
  obtain rfl := wordCode.wordNumbers_inj.1 hw
  obtain rfl := instanceCode.orientationNumbers_inj.1 ho
  exact ⟨hN, rfl⟩

/-- Two instances with the same code have the same accuracy, the same number of strands and the same
Jones polynomial. -/
theorem instanceCode_eq_instanceCode {n n' : ℕ} {w : List (Fin (2 * n - 1) × Bool)}
    {w' : List (Fin (2 * n' - 1) × Bool)} {o : (Braid.platClosure n w).Orientation}
    {o' : (Braid.platClosure n' w').Orientation} {N N' : ℕ}
    (h : instanceCode n w o N = instanceCode n' w' o' N') :
    N = N' ∧ n = n' ∧ jones (Braid.platClosure n w) o = jones (Braid.platClosure n' w') o' := by
  obtain ⟨hN, h⟩ := instanceCode_inj.1 h
  cases h
  exact ⟨hN, rfl, rfl⟩

/-- The Jones polynomial of the plat closure of a braid word on `2n` strands, evaluated with
`e^{πi/r}` as the square root of the variable, has absolute value at most `d ^ (n - 1)`, where
`d = 2 cos(π/r)`: it is a number of absolute value one times `d ^ (n - 1)` times an entry of a
unitary matrix. -/
theorem norm_eval₂_jones_platClosure_exp_le {r : ℕ} (hr : 3 ≤ r) {n : ℕ} (hn : 1 ≤ n)
    (w : List (Fin (2 * n - 1) × Bool)) (o : (Braid.platClosure n w).Orientation) :
    ‖eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / r)))
        (jones (Braid.platClosure n w) o)‖ ≤ (2 * Real.cos (Real.pi / r)) ^ (n - 1) := by
  have hd := two_mul_cos_pos hr
  have hD : ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (n - 1) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.2 hd.ne')
  have h := eval₂_jones_platClosure_exp r n hr hn w o
  rw [div_eq_iff hD] at h
  have hprod : ‖∏ c : Fin w.length, Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^
      crossingExponent r (w.get c).2 (o.out (c, 0) == o.out (c, 1))‖ = 1 := by
    rw [norm_prod]
    refine Finset.prod_eq_one fun c _ => ?_
    rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [h, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hprod,
    one_mul, norm_star, norm_pow, Complex.norm_real, Real.norm_of_nonneg hd.le]
  exact mul_le_of_le_one_left (pow_nonneg hd.le _)
    (entry_norm_bound_of_unitary (wordMatrix_mem_unitaryGroup w) _ _)

/-- **Short answers for an instance.** Let `r ≥ 3`. Every instance made of a braid word `w` on
`2n` strands, `n ≥ 1`, an orientation of its plat closure and an accuracy `M ≥ 1` has a string
of at most three times the length of its code plus seven bits that writes a complex number at
distance less than `(1 / M) d ^ (n - 1)` from the Jones polynomial of the plat closure,
evaluated with `e^{πi/r}` as the square root of the variable, where `d = 2 cos(π/r)`. -/
theorem exists_short_answer_instanceCode {r : ℕ} (hr : 3 ≤ r) {n : ℕ} (hn : 1 ≤ n)
    (w : List (Fin (2 * n - 1) × Bool)) (o : (Braid.platClosure n w).Orientation) {M : ℕ}
    (hM : 1 ≤ M) :
    ∃ y : List Bool, y.length ≤ 3 * (instanceCode n w o M).length + 7 ∧
      ‖dyadicOfBits y - eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / r)))
          (jones (Braid.platClosure n w) o)‖ <
        1 / (M : ℝ) * (2 * Real.cos (Real.pi / r)) ^ (n - 1) := by
  have hd := two_mul_cos_pos hr
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hd1 : 1 ≤ 2 * Real.cos (Real.pi / r) := by
    have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
    have h1 : 0 ≤ Real.pi / r := (div_pos Real.pi_pos (by linarith)).le
    have h2 : Real.pi / r ≤ Real.pi / 3 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hr'
    have h3 := Real.cos_le_cos_of_nonneg_of_le_pi h1 (by linarith [Real.pi_pos]) h2
    rw [Real.cos_pi_div_three] at h3
    linarith
  have hd2 : 2 * Real.cos (Real.pi / r) ≤ 2 := by linarith [Real.cos_le_one (Real.pi / r)]
  have hV : ‖eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / r)))
      (jones (Braid.platClosure n w) o)‖ ≤ 2 ^ n :=
    (norm_eval₂_jones_platClosure_exp_le hr hn w o).trans
      ((pow_le_pow_left₀ hd.le hd2 _).trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)))
  have he : ((2 : ℝ) ^ M)⁻¹ ≤ 1 / (M : ℝ) * (2 * Real.cos (Real.pi / r)) ^ (n - 1) / 2 := by
    have h2 : (M : ℝ) * 2 ≤ 2 ^ M := by
      have h3 : M * 2 ≤ 2 ^ M := by
        have h5 : 2 ^ M = 2 * 2 ^ (M - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hM]
        have h6 := Nat.lt_two_pow_self (n := M - 1)
        omega
      exact_mod_cast h3
    have h4 : ((2 : ℝ) ^ M)⁻¹ ≤ 1 / (M : ℝ) / 2 := by
      rw [div_div, one_div]
      exact inv_anti₀ (by positivity) h2
    refine h4.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hd1)
  obtain ⟨y, hy, hyV⟩ := exists_dyadicOfBits_near_of_norm_le _ M n hV he
  refine ⟨y, ?_, hyV⟩
  have hlen := add_two_le_length_wordCode n w
  rw [hy]
  unfold instanceCode
  rw [List.length_append, List.length_append, wordCode.unaryCode_cons_eq]
  simp only [List.length_append, List.length_replicate, List.length_cons]
  omega

/-- **Short answers.** Let `r ≥ 3`. There is a polynomial `B₀` such that every string `x` has an
answer `y` of length at most `B₀` of the length of `x` that is valid for the additive
approximation problem of the Jones polynomial with an accuracy in unary: whenever `x` is the code
of a braid word `w` on `2n` strands, `n ≥ 1`, an orientation of its plat closure and an accuracy
`M ≥ 1`, the string `y` writes a complex number at distance less than `(1 / M) d ^ (n - 1)` from
the Jones polynomial of the plat closure, evaluated with `e^{πi/r}` as the square root of the
variable, where `d = 2 cos(π/r)`. -/
theorem exists_polynomial_short_answer_instance {r : ℕ} (hr : 3 ≤ r) :
    ∃ B₀ : Polynomial ℕ, ∀ x : List Bool, ∃ y : List Bool, y.length ≤ B₀.eval x.length ∧
      ∀ (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)) (o : (Braid.platClosure n w).Orientation)
        (M : ℕ), 1 ≤ n → 1 ≤ M → x = instanceCode n w o M →
          ‖dyadicOfBits y -
              eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / r)))
                (jones (Braid.platClosure n w) o)‖ <
            1 / (M : ℝ) * (2 * Real.cos (Real.pi / r)) ^ (n - 1) := by
  refine ⟨3 * Polynomial.X + Polynomial.C 7, fun x => ?_⟩
  by_cases hx : ∃ (n : ℕ) (w : List (Fin (2 * n - 1) × Bool))
      (o : (Braid.platClosure n w).Orientation) (M : ℕ),
      1 ≤ n ∧ 1 ≤ M ∧ x = instanceCode n w o M
  · obtain ⟨n, w, o, M, hn, hM, rfl⟩ := hx
    obtain ⟨y, hy, hyV⟩ := exists_short_answer_instanceCode hr hn w o hM
    refine ⟨y, ?_, fun n' w' o' M' _ _ h => ?_⟩
    · simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_C] using hy
    · obtain ⟨h1, h2, h3⟩ := instanceCode_eq_instanceCode h
      subst h1 h2
      rw [← h3]
      exact hyV
  · exact ⟨[], Nat.zero_le _, fun n w o M hn hM h => absurd ⟨n, w, o, M, hn, hM, h⟩ hx⟩

end JonesApproximation
