/-
A constant field extension over an imperfect field of constants.
-/
import Canon.Lemmas.Links3.FunctionField.ConstantExtension
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Localization.Integer

/-!
# A constant field extension over an imperfect field of constants

Let `K` be a field of characteristic two and `k` a subfield that contains the squares of two
elements `α` and `β`.  If `1`, `α`, `β` are linearly independent over `k`, then `k` is algebraically
closed in the function field `F` that `X` and `α + β X` generate over `k`.  The composite of `F` and
`K` is the field of rational functions over `K`.  There `1`, `X` and `α + β X` are linearly
dependent over `K`, although they are linearly independent over `k`.

## Main result

* `Published3.FunctionField.Imperfect.exists_isConstantExtension_not_linearIndependent`: such a
  constant field extension, for the rational functions in two variables over the field with two
  elements and their squares.
-/

namespace Published3.FunctionField.Imperfect

section MvPolynomial

open MvPolynomial

/-- A sum of squares of polynomials over the field with two elements, multiplied with `1`, `X` and
`Y`, vanishes only if the squares do. -/
theorem eq_zero_of_squares {A B C : MvPolynomial (Fin 2) (ZMod 2)}
    (h : A ^ 2 + B ^ 2 * X 0 + C ^ 2 * X 1 = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← expand_zmod, ← expand_zmod, ← expand_zmod] at h
  have hodd (P : MvPolynomial (Fin 2) (ZMod 2)) {m : Fin 2 →₀ ℕ} (i : Fin 2) (hi : m i % 2 = 1) :
      coeff m (expand 2 P) = 0 := coeff_expand_of_not_dvd P (i := i) (by omega)
  have heven (P : MvPolynomial (Fin 2) (ZMod 2)) (m : Fin 2 →₀ ℕ) :
      coeff (2 • m) (expand 2 P) = coeff m P := coeff_expand_smul 2 two_ne_zero P m
  refine ⟨MvPolynomial.ext _ _ fun m => ?_, MvPolynomial.ext _ _ fun m => ?_,
    MvPolynomial.ext _ _ fun m => ?_⟩
  · have h1 := congrArg (coeff (2 • m)) h
    rw [coeff_add, coeff_add, heven, coeff_mul_X', coeff_mul_X'] at h1
    split_ifs at h1 with h2 h3 h3
    all_goals
      simp only [Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul] at *
      try rw [hodd B 0 (by simp; omega)] at h1
      try rw [hodd C 1 (by simp; omega)] at h1
      simpa using h1
  · have h1 := congrArg (coeff (2 • m + Finsupp.single 0 1)) h
    rw [coeff_add, coeff_add, hodd A 0 (by simp), coeff_mul_X, heven, coeff_mul_X'] at h1
    split_ifs at h1
    · rw [hodd C 0 (by simp)] at h1
      simpa using h1
    · simpa using h1
  · have h1 := congrArg (coeff (2 • m + Finsupp.single 1 1)) h
    rw [coeff_add, coeff_add, hodd A 1 (by simp), coeff_mul_X, heven, coeff_mul_X'] at h1
    split_ifs at h1
    · rw [hodd B 1 (by simp)] at h1
      simpa using h1
    · simpa using h1

end MvPolynomial

open IntermediateField Polynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Linear independence of `1`, `α`, `β`. -/
theorem eq_zero_of_linearIndependent {α β : K} (hli : LinearIndependent k ![1, α, β]) (x y z : k)
    (h : algebraMap k K x + algebraMap k K y * α + algebraMap k K z * β = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have := Fintype.linearIndependent_iff.1 hli ![x, y, z]
    (by simpa [Fin.sum_univ_three, Algebra.smul_def] using h)
  exact ⟨this 0, this 1, this 2⟩

/-- If `1`, `α`, `β` are linearly independent over `k`, then a constant `c` of the form
`(U + V (α + β X)) / W`, with polynomials over `k`, lies in `k`. -/
theorem mem_range_of_eq {α β c : K} (hli : LinearIndependent k ![1, α, β]) {U V W : k[X]}
    (hW : W ≠ 0) (h : C c * W.map (algebraMap k K) =
      U.map (algebraMap k K) + V.map (algebraMap k K) * (C α + C β * X)) :
    c ∈ Set.range (algebraMap k K) := by
  have hli' := eq_zero_of_linearIndependent hli
  have hc (n : ℕ) : c * algebraMap k K (W.coeff n) = algebraMap k K (U.coeff n) +
      algebraMap k K (V.coeff n) * α +
        (if n = 0 then 0 else algebraMap k K (V.coeff (n - 1))) * β := by
    have := congrArg (coeff · n) h
    rcases n with _ | n
    · simpa [mul_add, ← mul_assoc] using this
    · simpa [mul_add, ← mul_assoc, coeff_mul_X, add_assoc] using this
  by_cases hV : V = 0
  · have h1 : algebraMap k K W.leadingCoeff ≠ 0 := by simpa using hW
    have h2 := hc W.natDegree
    simp only [hV, coeff_zero, map_zero, zero_mul, ite_self, add_zero] at h2
    exact ⟨U.coeff W.natDegree / W.leadingCoeff, by
      rw [map_div₀, div_eq_iff h1]
      exact h2.symm⟩
  · have h1 := hc (V.natDegree + 1)
    rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), if_neg (Nat.succ_ne_zero _),
      Nat.add_sub_cancel, map_zero, zero_mul, add_zero] at h1
    have h2 := hc V.natTrailingDegree
    have h3 : (if V.natTrailingDegree = 0 then 0 else
        algebraMap k K (V.coeff (V.natTrailingDegree - 1))) = 0 := by
      split_ifs with h0
      · rfl
      · rw [coeff_eq_zero_of_lt_natTrailingDegree (by omega), map_zero]
    rw [h3, zero_mul, add_zero] at h2
    set w := V.coeff V.natTrailingDegree
    have hw : w ≠ 0 := trailingCoeff_nonzero_iff_nonzero.2 hV
    set v := V.coeff V.natDegree
    have hv : v ≠ 0 := leadingCoeff_ne_zero.2 hV
    set Wm := W.coeff V.natTrailingDegree
    set Wn := W.coeff (V.natDegree + 1)
    set Um := U.coeff V.natTrailingDegree
    set Un := U.coeff (V.natDegree + 1)
    have h4 := hli' (Un * Wm - Um * Wn) (-(w * Wn)) (v * Wm) (by
      simp only [map_sub, map_mul, map_neg]
      linear_combination algebraMap k K Wn * h2 - algebraMap k K Wm * h1)
    have h5 : Wm = 0 := (mul_eq_zero.1 h4.2.2).resolve_left hv
    rw [h5, map_zero, mul_zero] at h2
    exact (hw (hli' Um w 0 (by simpa using h2.symm)).2.1).elim

variable (k) in
/-- A polynomial over `k` as a rational function over `K`. -/
noncomputable def toRatFunc : k[X] →+* RatFunc K :=
  (algebraMap K[X] (RatFunc K)).comp (mapRingHom (algebraMap k K))

theorem toRatFunc_injective : Function.Injective (toRatFunc k (K := K)) :=
  (RatFunc.algebraMap_injective K).comp (map_injective _ (algebraMap k K).injective)

theorem aeval_ratFunc_X (P : k[X]) : aeval (RatFunc.X : RatFunc K) P = toRatFunc k P := by
  rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_eq_map]
  rfl

variable (α β : K)

/-- The function `α + β X`. -/
noncomputable def line : RatFunc K := RatFunc.C α + RatFunc.C β * RatFunc.X

variable (k) in
/-- The field that the functions `X` and `α + β X` generate over `k`. -/
noncomputable def lineField : IntermediateField k (RatFunc K) := adjoin k {RatFunc.X, line α β}

/-- If the squares of `α` and `β` lie in `k`, every element of the field is a quotient
`(U + V (α + β X)) / W` with polynomials over `k`. -/
theorem exists_of_mem_lineField [CharP K 2] {a b : k} (ha : algebraMap k K a = α ^ 2)
    (hb : algebraMap k K b = β ^ 2) {f : RatFunc K} (hf : f ∈ lineField k α β) : ∃ U V W : k[X],
      W ≠ 0 ∧ f * toRatFunc k W = toRatFunc k U + toRatFunc k V * line α β := by
  have : CharP (RatFunc K) 2 := charP_of_injective_algebraMap (algebraMap K (RatFunc K)).injective 2
  let N : k[X] := C a + C b * X ^ 2
  have hN : line α β ^ 2 = toRatFunc k N := by
    rw [line, add_pow_char, mul_pow]
    simp [toRatFunc, N, ha, hb]
  induction hf using adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨X, 0, 1, one_ne_zero, by simp [toRatFunc]⟩
    · exact ⟨0, 1, 1, one_ne_zero, by simp⟩
  | algebraMap c =>
    refine ⟨C c, 0, 1, one_ne_zero, ?_⟩
    rw [IsScalarTower.algebraMap_apply k K (RatFunc K)]
    simp [toRatFunc, RatFunc.algebraMap_eq_C]
  | add f g _ _ hf hg =>
    obtain ⟨U, V, W, hW, h⟩ := hf
    obtain ⟨U', V', W', hW', h'⟩ := hg
    refine ⟨U * W' + U' * W, V * W' + V' * W, W * W', mul_ne_zero hW hW', ?_⟩
    simp only [map_mul, map_add]
    linear_combination toRatFunc k W' * h + toRatFunc k W * h'
  | mul f g _ _ hf hg =>
    obtain ⟨U, V, W, hW, h⟩ := hf
    obtain ⟨U', V', W', hW', h'⟩ := hg
    refine ⟨U * U' + V * V' * N, U * V' + U' * V, W * W', mul_ne_zero hW hW', ?_⟩
    simp only [map_mul, map_add, ← hN]
    linear_combination g * toRatFunc k W' * h + (toRatFunc k U + toRatFunc k V * line α β) * h'
  | inv f _ hf =>
    obtain ⟨U, V, W, hW, h⟩ := hf
    by_cases h0 : f = 0
    · exact ⟨0, 0, 1, one_ne_zero, by simp [h0]⟩
    · have h1 : toRatFunc k (U ^ 2 + V ^ 2 * N) = (f * toRatFunc k W) ^ 2 := by
        rw [h, add_pow_char, mul_pow, hN]
        simp
      refine ⟨W * U, W * V, U ^ 2 + V ^ 2 * N, ?_, ?_⟩
      · rintro h2
        rw [h2, map_zero] at h1
        exact mul_ne_zero h0 ((map_ne_zero_iff _ toRatFunc_injective).2 hW)
          (pow_eq_zero_iff two_ne_zero |>.1 h1.symm)
      · rw [h1]
        field_simp
        simp only [map_mul]
        linear_combination toRatFunc k W * h

/-- **The constants**: if `1`, `α`, `β` are linearly independent over `k`, then `k` is algebraically
closed in the field that `X` and `α + β X` generate. -/
theorem isIntegrallyClosedIn_lineField [CharP K 2] [Algebra.IsAlgebraic k K] {a b : k}
    (ha : algebraMap k K a = α ^ 2) (hb : algebraMap k K b = β ^ 2)
    (hli : LinearIndependent k ![1, α, β]) :
    IsIntegrallyClosedIn k (lineField k α β) := by
  refine isIntegrallyClosedIn_iff.2 ⟨(algebraMap k _).injective, fun {f} hf => ?_⟩
  have h1 : IsAlgebraic K (f : RatFunc K) :=
    (hf.isAlgebraic.algHom (lineField k α β).val).tower_top K
  obtain ⟨c, hc⟩ : ∃ c, (f : RatFunc K) = RatFunc.C c := by
    by_contra h
    exact RatFunc.transcendental_of_ne_C _ h h1
  obtain ⟨U, V, W, hW, h⟩ := exists_of_mem_lineField α β ha hb f.2
  obtain ⟨d, rfl⟩ := mem_range_of_eq hli hW (c := c) (U := U) (V := V) (by
    apply RatFunc.algebraMap_injective K
    simpa [hc, line, toRatFunc] using h)
  exact ⟨d, Subtype.ext (by
    rw [hc, ← RatFunc.algebraMap_eq_C]
    exact IsScalarTower.algebraMap_apply k K (RatFunc K) d)⟩

/-- The field that `X` and `α + β X` generate is a function field over `k`. -/
theorem isFunctionField_lineField [CharP K 2] [Algebra.IsAlgebraic k K] {a b : k}
    (ha : algebraMap k K a = α ^ 2) (hb : algebraMap k K b = β ^ 2) :
    IsFunctionField k (lineField k α β) := by
  let t : lineField k α β := ⟨RatFunc.X, subset_adjoin _ _ (Or.inl rfl)⟩
  let ℓ : lineField k α β := ⟨line α β, subset_adjoin _ _ (Or.inr rfl)⟩
  refine ⟨t, fun h => RatFunc.transcendental_X (K := K)
    ((h.algHom (lineField k α β).val).tower_top K),
    ⟨Submodule.fg_def.2 ⟨{1, ℓ}, Set.toFinite _, top_le_iff.1 fun f _ => ?_⟩⟩⟩
  obtain ⟨U, V, W, hW, h⟩ := exists_of_mem_lineField α β ha hb f.2
  let e (P : k[X]) : k⟮t⟯ := aeval (AdjoinSimple.gen k t) P
  have he (P : k[X]) : ((e P : lineField k α β) : RatFunc K) = toRatFunc k P := by
    change (lineField k α β).val (k⟮t⟯.val (aeval _ P)) = _
    rw [← aeval_algHom_apply, ← aeval_algHom_apply]
    exact aeval_ratFunc_X P
  have h1 : f = (e U / e W) • (1 : lineField k α β) + (e V / e W) • ℓ := by
    refine Subtype.ext ?_
    have h0 : toRatFunc k W (K := K) ≠ 0 := (map_ne_zero_iff _ toRatFunc_injective).2 hW
    rw [← mul_left_inj' h0, h]
    change _ =
      ((e U / e W : lineField k α β) * 1 + (e V / e W : lineField k α β) * ℓ : RatFunc K) * _
    rw [IntermediateField.coe_div, IntermediateField.coe_div, he, he, he]
    change _ = (_ * 1 + _ * line α β) * _
    field_simp
  rw [h1]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- The rational functions over `K` are a constant field extension of this field. -/
theorem isConstantExtension_lineField [CharP K 2] [Algebra.IsAlgebraic k K] {a b : k}
    (ha : algebraMap k K a = α ^ 2) (hb : algebraMap k K b = β ^ 2)
    (hli : LinearIndependent k ![1, α, β]) :
    IsConstantExtension k K (lineField k α β) (RatFunc K) := by
  refine ⟨isFunctionField_lineField α β ha hb, isIntegrallyClosedIn_lineField α β ha hb hli,
    ⟨RatFunc.X, RatFunc.transcendental_X, Module.finite_of_finrank_pos ?_⟩, ?_⟩
  · rw [RatFunc.adjoin_X, IntermediateField.finrank_top]
    exact one_pos
  · refine top_le_iff.1 (RatFunc.adjoin_X.symm.trans_le (adjoin_simple_le_iff.2 ?_))
    exact subset_adjoin _ _ ⟨⟨RatFunc.X, subset_adjoin _ _ (Or.inl rfl)⟩, rfl⟩

/-- The functions `1`, `X` and `α + β X` are linearly independent over `k`, but not over `K`. -/
theorem not_isConstantExtension_lineField (hli : LinearIndependent k ![1, α, β]) :
    ¬ CurveField.Descent.IsConstantExtension k (lineField k α β) K (RatFunc K) := by
  intro h
  let t : lineField k α β := ⟨RatFunc.X, subset_adjoin _ _ (Or.inl rfl)⟩
  let ℓ : lineField k α β := ⟨line α β, subset_adjoin _ _ (Or.inr rfl)⟩
  have h1 : LinearIndependent k ![1, t, ℓ] := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    have h2 : C (algebraMap k K (g 0)) + C (algebraMap k K (g 1)) * X +
        C (algebraMap k K (g 2)) * (C α + C β * X) = 0 := by
      apply RatFunc.algebraMap_injective K
      have h3 := congrArg (lineField k α β).val hg
      have h4 (c : k) : algebraMap k (RatFunc K) c = RatFunc.C (algebraMap k K c) := by
        rw [IsScalarTower.algebraMap_apply k K (RatFunc K), RatFunc.algebraMap_eq_C]
      simp only [Fin.sum_univ_three, map_add, Algebra.smul_def] at h3
      simpa [line, t, ℓ, h4] using h3
    have h3 := congrArg (coeff · 0) h2
    have h4 := congrArg (coeff · 1) h2
    simp only [mul_add, coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero, add_zero,
      coeff_zero, coeff_X_one, mul_one, coeff_C_succ, zero_add] at h3 h4
    obtain ⟨h5, h6, -⟩ := eq_zero_of_linearIndependent hli (g 0) (g 2) 0 (by simpa using h3)
    rw [h6, map_zero, zero_mul, add_zero] at h4
    intro i
    fin_cases i
    · exact h5
    · exact (map_eq_zero _).1 h4
    · exact h6
  have h2 := Fintype.linearIndependent_iff.1 (h.linearIndependent h1) ![α, β, -1] (by
    change _ = (0 : RatFunc K)
    simp only [Fin.sum_univ_three, Algebra.smul_def, RatFunc.algebraMap_eq_C]
    change RatFunc.C α * 1 + RatFunc.C β * RatFunc.X + RatFunc.C (-1) * line α β = 0
    rw [line, map_neg, map_one]
    ring) 2
  simp at h2

/-- The field of fractions of a polynomial ring in two variables over the field with two elements.
-/
abbrev Frac : Type := FractionRing (MvPolynomial (Fin 2) (ZMod 2))

/-- The subfield of the squares. -/
noncomputable abbrev Squares : Subfield Frac := (frobenius Frac 2).fieldRange

/-- Over the squares the elements `1` and the two variables are linearly independent. -/
theorem linearIndependent_squares : LinearIndependent Squares
    ![1, algebraMap (MvPolynomial (Fin 2) (ZMod 2)) Frac (MvPolynomial.X 0),
      algebraMap (MvPolynomial (Fin 2) (ZMod 2)) Frac (MvPolynomial.X 1)] := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  choose r hr using fun i => (g i).2
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (MvPolynomial (Fin 2) (ZMod 2))) r
  choose P hP using hd
  let ι := algebraMap (MvPolynomial (Fin 2) (ZMod 2)) Frac
  have hP' (i : Fin 3) : ι (P i) ^ 2 = ι d ^ 2 * g i := by
    rw [hP, ← hr i, Algebra.smul_def, mul_pow]
    rfl
  have h1 : P 0 ^ 2 + P 1 ^ 2 * MvPolynomial.X 0 + P 2 ^ 2 * MvPolynomial.X 1 = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin 2) (ZMod 2)) Frac
    change ι _ = ι 0
    have h2 : (g 0 : Frac) + g 1 * ι (MvPolynomial.X 0) + g 2 * ι (MvPolynomial.X 1) = 0 := by
      simpa [Fin.sum_univ_three, Subfield.smul_def] using hg
    simp only [map_add, map_mul, map_pow, hP', map_zero]
    linear_combination ι d ^ 2 * h2
  obtain ⟨h2, h3, h4⟩ := eq_zero_of_squares h1
  have h5 (i : Fin 3) (hi : P i = 0) : g i = 0 := by
    have h6 := hP' i
    have h7 : ι d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
    rw [hi, map_zero, zero_pow two_ne_zero, eq_comm, mul_eq_zero] at h6
    exact Subtype.ext (h6.resolve_left (pow_ne_zero 2 h7))
  intro i
  fin_cases i
  · exact h5 0 h2
  · exact h5 1 h3
  · exact h5 2 h4

/-- Every element is algebraic over the squares, since its square is one. -/
theorem isAlgebraic_squares : Algebra.IsAlgebraic Squares Frac :=
  ⟨fun x => (IsIntegral.of_pow two_pos (x := x)
    (isIntegral_algebraMap (x := (⟨x ^ 2, x, rfl⟩ : Squares)))).isAlgebraic⟩

/-- **Perfect fields of constants are needed**: over the imperfect field `k` of the squares of
rational functions in two variables there is a function field `F`, in which `k` is algebraically
closed, and a constant field extension of `F` in which linearly independent functions become
dependent. -/
theorem exists_isConstantExtension_not_linearIndependent :
    ∃ F : IntermediateField Squares (RatFunc Frac),
      IsConstantExtension Squares Frac F (RatFunc Frac) ∧
        ¬ CurveField.Descent.IsConstantExtension Squares F Frac (RatFunc Frac) := by
  have := isAlgebraic_squares
  let ι := algebraMap (MvPolynomial (Fin 2) (ZMod 2)) Frac
  exact ⟨lineField Squares (ι (MvPolynomial.X 0)) (ι (MvPolynomial.X 1)),
    isConstantExtension_lineField _ _ (a := ⟨_, _, rfl⟩) (b := ⟨_, _, rfl⟩) rfl rfl
      linearIndependent_squares, not_isConstantExtension_lineField _ _ linearIndependent_squares⟩

end Published3.FunctionField.Imperfect
