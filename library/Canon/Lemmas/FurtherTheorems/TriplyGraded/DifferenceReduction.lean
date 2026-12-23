import Canon.Lemmas.Soergel.Cartan.Tensor
import Canon.Lemmas.Soergel.RouquierModel
import Canon.QuantumGroup.GlCartan

/-!
# Rouquier complexes over the ring of differences

The Rouquier complex of a braid word on `n` strands can be formed over the polynomial ring in
`x_1, …, x_n` or over its subring of polynomials in the differences `y_q = x_q - x_{q+1}`. The
second ring is the quotient of the first by the sum `x_1 + … + x_n`, and the complex over the
second ring is the quotient of the complex over the first by the sum of the left multiplications.
This file proves it for the explicit models of the two complexes.

## Main definitions

* `FurtherTheorems.TriplyGraded.diffCoeff`: the coefficients of `x_p`, modulo the sum of the
  variables, in the differences.
* `FurtherTheorems.TriplyGraded.IsReduction`: a map of complexes of bimodules over the two rings that
  is the quotient by the sum of the left multiplications.
* `FurtherTheorems.TriplyGraded.diffModel`: the model of the Rouquier complex over the differences.

## Main results

* `FurtherTheorems.TriplyGraded.exists_isReduction_rouquierModel`: the model over the differences is
  the quotient of the model over all the variables.
* `FurtherTheorems.TriplyGraded.htpyEquiv_rouquierCartan_diffModel`: it is a model of the Rouquier
  complex of the realization of type `A`.
-/

open MvPolynomial Soergel Soergel.BimoduleComplex

noncomputable section

namespace FurtherTheorems.TriplyGraded

variable (k : Type) [Field k] {n : ℕ}

/-- The coefficient of the difference `y_q = x_q - x_{q+1}` in the variable `x_p`, modulo the sum
of the variables: `1 - (q + 1) / n` for `p ≤ q` and `-(q + 1) / n` for `q < p`. -/
def diffCoeff (p : Fin n) (q : Fin (n - 1)) : k :=
  (if (p : ℕ) ≤ q then 1 else 0) - ((q : ℕ) + 1 : k) / n

/-- The coefficients of two consecutive variables differ in one difference. -/
theorem diffCoeff_lo_sub_hi (i q : Fin (n - 1)) :
    diffCoeff k (lo n i) q - diffCoeff k (hi n i) q = if q = i then 1 else 0 := by
  have h1 : ((lo n i : Fin n) : ℕ) = i := rfl
  have h2 : ((hi n i : Fin n) : ℕ) = i + 1 := rfl
  unfold diffCoeff
  rw [h1, h2]
  rcases lt_trichotomy (q : ℕ) i with h | h | h
  · have hne : q ≠ i := fun e => by rw [e] at h; exact lt_irrefl _ h
    rw [if_neg (by omega), if_neg (by omega), if_neg hne]
    ring
  · have he : q = i := Fin.ext h
    rw [if_pos (by omega), if_neg (by omega), if_pos he]
    ring
  · have hne : q ≠ i := fun e => by rw [e] at h; exact lt_irrefl _ h
    rw [if_pos (by omega), if_pos (by omega), if_neg hne]
    ring

/-- The coefficients of the variables in a difference add up to zero. -/
theorem sum_diffCoeff [CharZero k] (q : Fin (n - 1)) : ∑ p : Fin n, diffCoeff k p q = 0 := by
  have hn : (n : k) ≠ 0 := by
    have := q.isLt
    exact Nat.cast_ne_zero.2 (by omega)
  have hc : ((Finset.univ.filter fun p : Fin n => (p : ℕ) ≤ q).card : k) = (q : ℕ) + 1 := by
    have : (Finset.univ.filter fun p : Fin n => (p : ℕ) ≤ q).card = (q : ℕ) + 1 := by
      have hq : (q : ℕ) < n := by have := q.isLt; omega
      have : (Finset.univ.filter fun p : Fin n => (p : ℕ) ≤ q) = Finset.Iic ⟨q, hq⟩ := by
        ext p
        simp [Fin.le_def]
      rw [this, Fin.card_Iic]
    rw [this]
    push_cast
    ring
  unfold diffCoeff
  rw [Finset.sum_sub_distrib, Finset.sum_boole, hc, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn, sub_self]

/-- The coefficients of a variable in the differences, extended by zero at both ends, have the
second differences of the pairing of the variable with a coroot. -/
theorem sum_diffCoeff_mul_cartan [CharZero k] (i : Fin (n - 1)) (p : Fin n) :
    ∑ q, diffCoeff k p q * halfCartan k (QuantumGroup.glCartan n) i q =
      eps k (lo n i) (hi n i) p / 2 := by
  have hi' : (i : ℕ) + 1 < n := by have := i.isLt; omega
  have hn : (n : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  -- the coefficients as a function of natural numbers
  set f : ℕ → k := fun q => (if (p : ℕ) ≤ q then 1 else 0) - ((q : k) + 1) / n with hf
  have hfq : ∀ q : Fin (n - 1), diffCoeff k p q = f q := fun q => rfl
  have hlast : f (n - 1) = 0 := by
    have h1 : (p : ℕ) ≤ n - 1 := by have := p.isLt; omega
    have h2 : ((n - 1 : ℕ) : k) + 1 = n := by
      have : ((n - 1 + 1 : ℕ) : k) = n := by congr 1; omega
      rw [← this]
      push_cast
      ring
    simp only [hf]
    rw [if_pos h1, h2, div_self hn, sub_self]
  have hcartan : ∀ q : Fin (n - 1), halfCartan k (QuantumGroup.glCartan n) i q =
      (if q = i then 1 else 0) - (if (q : ℕ) = i + 1 then 1 / 2 else 0) -
        (if (q : ℕ) + 1 = i then 1 / 2 else 0) := by
    intro q
    have h0 : (QuantumGroup.glCartan n).cartan i q = if i = q then 2
        else if i.val + 1 = q.val ∨ q.val + 1 = i.val then -1 else 0 := rfl
    unfold halfCartan
    rw [h0]
    by_cases h1 : i = q
    · subst h1
      rw [if_pos rfl, if_pos rfl, if_neg (by omega), if_neg (by omega)]
      norm_num
    · have h1' : (i : ℕ) ≠ q := fun h => h1 (Fin.ext h)
      rw [if_neg h1, if_neg (Ne.symm h1)]
      by_cases h2 : (q : ℕ) = i + 1
      · rw [if_pos (Or.inl h2.symm), if_pos h2, if_neg (by omega)]
        norm_num
      · by_cases h3 : (q : ℕ) + 1 = i
        · rw [if_pos (Or.inr h3), if_neg h2, if_pos h3]
          norm_num
        · rw [if_neg (by omega), if_neg h2, if_neg h3]
          norm_num
  have hsum1 : ∑ q : Fin (n - 1), f q * (if q = i then 1 else 0) = f i := by
    simp
  have hsum2 : ∑ q : Fin (n - 1), f q * (if (q : ℕ) = i + 1 then 1 / 2 else 0) = f (i + 1) / 2 := by
    by_cases h : (i : ℕ) + 1 < n - 1
    · rw [Finset.sum_eq_single (⟨i + 1, h⟩ : Fin (n - 1))]
      · simp [div_eq_mul_inv]
      · intro q _ hq
        rw [if_neg fun h' => hq (Fin.ext h'), mul_zero]
      · simp
    · have he : (i : ℕ) + 1 = n - 1 := by have := i.isLt; omega
      rw [he, hlast, zero_div]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [if_neg (by have := q.isLt; omega), mul_zero]
  have hsum3 : ∑ q : Fin (n - 1), f q * (if (q : ℕ) + 1 = i then 1 / 2 else 0) =
      (if (p : ℕ) + 1 ≤ i then 1 / 2 else 0) - (i : k) / n / 2 := by
    by_cases h : (i : ℕ) = 0
    · rw [h, if_neg (by omega)]
      simp
    · have hlt : (i : ℕ) - 1 < n - 1 := by omega
      rw [Finset.sum_eq_single (⟨i - 1, hlt⟩ : Fin (n - 1))]
      · have h1 : ((i : ℕ) - 1 : ℕ) + 1 = i := by omega
        have h2 : (((i : ℕ) - 1 : ℕ) : k) + 1 = (i : ℕ) := by
          rw [← Nat.cast_succ, Nat.succ_eq_add_one, h1]
        simp only [hf]
        rw [if_pos h1, h2]
        by_cases h3 : (p : ℕ) + 1 ≤ i
        · rw [if_pos h3, if_pos (by omega)]
          ring
        · rw [if_neg h3, if_neg (by omega)]
          ring
      · intro q _ hq
        rw [if_neg fun h' => hq (Fin.ext (by simp; omega)), mul_zero]
      · simp
  have hsplit : ∑ q, diffCoeff k p q * halfCartan k (QuantumGroup.glCartan n) i q =
      f i - f (i + 1) / 2 - ((if (p : ℕ) + 1 ≤ i then 1 / 2 else 0) - (i : k) / n / 2) := by
    rw [← hsum1, ← hsum2, ← hsum3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hfq, hcartan]
    ring
  rw [hsplit]
  have hlo : p = lo n i ↔ (p : ℕ) = i := Fin.ext_iff
  have hhi : p = hi n i ↔ (p : ℕ) = i + 1 := Fin.ext_iff
  simp only [hf, eps, hlo, hhi]
  push_cast
  rcases lt_trichotomy (p : ℕ) i with h | h | h
  · rw [if_pos h.le, if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  · rw [if_pos h.le, if_pos (by omega), if_neg (by omega), if_pos h, if_neg (by omega)]
    ring
  · rw [if_neg (by omega), if_neg (by omega : ¬ (p : ℕ) + 1 ≤ i), if_neg (by omega : ¬ (p : ℕ) = i)]
    by_cases h' : (p : ℕ) = i + 1
    · rw [if_pos h'.le, if_pos h']
      ring
    · rw [if_neg (by omega), if_neg h']
      ring

/-- A map `π` from a complex `M` of bimodules over the polynomials in `x_1, …, x_n` to a complex
`N` over the polynomials in their differences is a reduction when it is the quotient by the sum
of the left multiplications: it is onto, its kernel is the image of this sum, each variable acts
on `N` as its expression in the differences on both sides, and `π` preserves the degrees and
commutes with the differentials. -/
structure IsReduction (M : BimoduleComplex k n) (N : BimoduleComplex k (n - 1))
    (π : M.carrier →ₗ[k] N.carrier) : Prop where
  xl : ∀ p u, π (M.xl p u) = ∑ q, diffCoeff k p q • N.xl q (π u)
  xr : ∀ p u, π (M.xr p u) = ∑ q, diffCoeff k p q • N.xr q (π u)
  d : ∀ u, π (M.d u) = N.d (π u)
  mem : ∀ a b u, u ∈ M.piece a b → π u ∈ N.piece a b
  surjective : Function.Surjective π
  ker : ∀ u, π u = 0 → ∃ v, u = ∑ p, M.xl p v

namespace IsReduction

variable {k} {M : BimoduleComplex k n} {N : BimoduleComplex k (n - 1)}
  {π : M.carrier →ₗ[k] N.carrier}

/-- The difference of two consecutive variables acts on the left as the difference. -/
theorem xl_sub (h : IsReduction k M N π) (i : Fin (n - 1)) (u : M.carrier) :
    π (M.xl (lo n i) u) - π (M.xl (hi n i) u) = N.xl i (π u) := by
  rw [h.xl, h.xl, ← Finset.sum_sub_distrib]
  simp only [← sub_smul, diffCoeff_lo_sub_hi, ite_smul, one_smul, zero_smul]
  simp

/-- The difference of two consecutive variables acts on the right as the difference. -/
theorem xr_sub (h : IsReduction k M N π) (i : Fin (n - 1)) (u : M.carrier) :
    π (M.xr (lo n i) u) - π (M.xr (hi n i) u) = N.xr i (π u) := by
  rw [h.xr, h.xr, ← Finset.sum_sub_distrib]
  simp only [← sub_smul, diffCoeff_lo_sub_hi, ite_smul, one_smul, zero_smul]
  simp

/-- The sum of the left multiplications is zero in the quotient. -/
theorem sum_xl [CharZero k] (h : IsReduction k M N π) (u : M.carrier) :
    π (∑ p, M.xl p u) = 0 := by
  rw [map_sum]
  simp only [h.xl]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [← Finset.sum_smul, sum_diffCoeff, zero_smul]

end IsReduction

/-- The differences, with the coefficients of a variable, add up to the variable minus the mean of
all the variables. -/
theorem sum_diffCoeff_smul_sub {V : Type*} [AddCommGroup V] [Module k V] [CharZero k] (p : Fin n)
    (x : Fin n → V) :
    ∑ q, diffCoeff k p q • (x (lo n q) - x (hi n q)) = x p - (n : k)⁻¹ • ∑ r, x r := by
  have hn0 : 0 < n := p.pos
  have hn : (n : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set f : ℕ → k := fun q => (if (p : ℕ) ≤ q then 1 else 0) - ((q : k) + 1) / n with hf
  set g : ℕ → V := fun r => if h : r < n then x ⟨r, h⟩ else 0 with hg
  have hgx : ∀ r : Fin n, g r = x r := fun r => by simp [hg]
  have key : ∀ N : ℕ, ∑ q ∈ Finset.range N, f q • (g q - g (q + 1)) =
      ∑ q ∈ Finset.range (N + 1), ((if q = (p : ℕ) then 1 else 0) - (n : k)⁻¹) • g q -
        f N • g N := by
    intro N
    induction N with
    | zero =>
      have h0 : f 0 = (if 0 = (p : ℕ) then 1 else 0) - (n : k)⁻¹ := by
        simp only [hf, Nat.le_zero, eq_comm (a := (0 : ℕ)), Nat.cast_zero, zero_add, one_div]
      simp [h0]
    | succ N ih =>
      have hstep : f (N + 1) = f N + ((if N + 1 = (p : ℕ) then 1 else 0) - (n : k)⁻¹) := by
        simp only [hf]
        push_cast
        by_cases h1 : (p : ℕ) ≤ N
        · rw [if_pos h1, if_pos (by omega), if_neg (by omega)]
          ring
        · by_cases h2 : N + 1 = (p : ℕ)
          · rw [if_neg h1, if_pos (by omega), if_pos h2]
            ring
          · rw [if_neg h1, if_neg (by omega), if_neg h2]
            ring
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (N + 1), hstep, add_smul, smul_sub]
      abel
  have hlast : f (n - 1) = 0 := by
    have h1 : (p : ℕ) ≤ n - 1 := by have := p.isLt; omega
    have h2 : ((n - 1 : ℕ) : k) + 1 = n := by
      rw [← Nat.cast_succ]
      congr 1
      omega
    simp only [hf]
    rw [if_pos h1, h2, div_self hn, sub_self]
  have h1 : ∑ q, diffCoeff k p q • (x (lo n q) - x (hi n q)) =
      ∑ q ∈ Finset.range (n - 1), f q • (g q - g (q + 1)) := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← hgx (lo n q), ← hgx (hi n q)]
    rfl
  rw [h1, key, hlast, zero_smul, sub_zero, Nat.sub_add_cancel hn0, Finset.sum_range]
  simp only [hgx, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    rw [if_neg fun h => hq (Fin.ext h), zero_smul]
  · simp

/-- The homomorphism from the polynomials in the variables to those in the differences, the
quotient by the sum of the variables. -/
def toDiff (n : ℕ) : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin (n - 1)) k :=
  aeval fun p => ∑ q, diffCoeff k p q • X q

/-- The inclusion of the polynomials in the differences into the polynomials in the variables. -/
def ofDiff (n : ℕ) : MvPolynomial (Fin (n - 1)) k →ₐ[k] MvPolynomial (Fin n) k :=
  aeval fun q => X (lo n q) - X (hi n q)

/-- The inclusion of the differences is a section of the quotient. -/
theorem toDiff_ofDiff (f : MvPolynomial (Fin (n - 1)) k) : toDiff k n (ofDiff k n f) = f := by
  have h : (toDiff k n).comp (ofDiff k n) = AlgHom.id k _ := by
    refine algHom_ext fun q => ?_
    simp only [AlgHom.comp_apply, ofDiff, toDiff, aeval_X, map_sub, AlgHom.id_apply]
    rw [← Finset.sum_sub_distrib]
    simp only [← sub_smul, diffCoeff_lo_sub_hi, ite_smul, one_smul, zero_smul]
    simp
  exact DFunLike.congr_fun h f

/-- A polynomial differs from its expression in the differences by a multiple of the sum of the
variables. -/
theorem sub_ofDiff_toDiff_mem [CharZero k] (f : MvPolynomial (Fin n) k) :
    f - ofDiff k n (toDiff k n f) ∈ Ideal.span {∑ p, (X p : MvPolynomial (Fin n) k)} := by
  rw [← Ideal.Quotient.eq]
  have h : (Ideal.Quotient.mkₐ k (Ideal.span {∑ p, (X p : MvPolynomial (Fin n) k)})) =
      (Ideal.Quotient.mkₐ k _).comp ((ofDiff k n).comp (toDiff k n)) := by
    refine algHom_ext fun p => ?_
    have h1 : ofDiff k n (toDiff k n (X p)) = X p - (n : k)⁻¹ • ∑ r, X r := by
      rw [← sum_diffCoeff_smul_sub k p (fun r => (X r : MvPolynomial (Fin n) k))]
      simp [toDiff, ofDiff]
    simp only [AlgHom.comp_apply]
    rw [h1, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, sub_sub_cancel, smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  exact DFunLike.congr_fun h f

/-- Substituting elements of degree two for the variables preserves the degree. -/
theorem aeval_mem_polyPiece {n' : ℕ} {g : Fin n → MvPolynomial (Fin n') k}
    (hg : ∀ p, g p ∈ polyPiece k n' 2) {a : ℤ} {f : MvPolynomial (Fin n) k}
    (hf : f ∈ polyPiece k n a) : aeval g f ∈ polyPiece k n' a := by
  rw [polyPiece, mem_weightedHomogeneousSubmodule] at hf ⊢
  rw [f.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial]
  have hprod : IsWeightedHomogeneous (fun _ : Fin n' => (2 : ℤ)) (d.prod fun j e => g j ^ e)
      (∑ j ∈ d.support, d j • (2 : ℤ)) :=
    IsWeightedHomogeneous.prod _ _ _ fun j _ =>
      ((mem_weightedHomogeneousSubmodule k _ _ _).1 (hg j)).pow (d j)
  have ha : (∑ j ∈ d.support, d j • (2 : ℤ)) = a := by
    rw [← hf (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.sum]
  rw [← ha]
  exact hprod.C_mul _

/-- The quotient map on the product with a variable. -/
theorem toDiff_X_mul (p : Fin n) (u : MvPolynomial (Fin n) k) :
    toDiff k n (X p * u) = ∑ q, diffCoeff k p q • (X q * toDiff k n u) := by
  rw [map_mul, toDiff, aeval_X, Finset.sum_mul]
  simp only [smul_mul_assoc]

/-- The ring of differences is the quotient of the ring of the variables. -/
theorem isReduction_regular [CharZero k] (n : ℕ) :
    IsReduction k (regular k n) (regular k (n - 1)) (toDiff k n).toLinearMap where
  xl := toDiff_X_mul k
  xr := toDiff_X_mul k
  d u := by
    change toDiff k n 0 = 0
    exact map_zero _
  mem a b (u : MvPolynomial (Fin n) k) hu := by
    change u ∈ (if b = 0 then polyPiece k n a else ⊥) at hu
    change toDiff k n u ∈ (if b = 0 then polyPiece k (n - 1) a else ⊥)
    by_cases hb : b = 0
    · rw [if_pos hb] at hu ⊢
      exact aeval_mem_polyPiece k (fun p => sum_mem fun q _ =>
        Submodule.smul_mem _ _ (X_mem_polyPiece k _ q)) hu
    · rw [if_neg hb, Submodule.mem_bot] at hu ⊢
      rw [hu, map_zero]
  surjective f := ⟨ofDiff k n f, toDiff_ofDiff k f⟩
  ker (u : MvPolynomial (Fin n) k) hu := by
    have h := sub_ofDiff_toDiff_mem k u
    rw [show toDiff k n u = 0 from hu, map_zero, sub_zero, Ideal.mem_span_singleton'] at h
    obtain ⟨v, hv⟩ := h
    refine ⟨v, ?_⟩
    change u = ∑ p, X p * v
    rw [← hv, ← Finset.sum_mul, mul_comm]

/-- The coefficients of the Demazure operator on the variables add up to zero. -/
theorem sum_eps (i j : Fin n) : ∑ p, eps k i j p = 0 := by
  simp [eps, Finset.sum_sub_distrib]

namespace IsReduction

variable {k} [CharZero k] {M : BimoduleComplex k n} {N : BimoduleComplex k (n - 1)}
  {π : M.carrier →ₗ[k] N.carrier}

/-- The tensor product of a reduction with the Rouquier complex of a generator. -/
theorem exists_fp (h : IsReduction k M N π) (i : Fin (n - 1)) :
    ∃ π' : (Fp (lo n i) (hi n i) M).carrier →ₗ[k] (CFp (QuantumGroup.glCartan n) i N).carrier,
      IsReduction k (Fp (lo n i) (hi n i) M) (CFp (QuantumGroup.glCartan n) i N) π' := by
  set a := lo n i with ha
  set b := hi n i with hb
  set C := QuantumGroup.glCartan n with hC
  have hxl : ∀ z, N.xl i (π z) = π (M.xl a z) - π (M.xl b z) := fun z => (h.xl_sub i z).symm
  have hxr : ∀ z, N.xr i (π z) = π (M.xr a z) - π (M.xr b z) := fun z => (h.xr_sub i z).symm
  -- the map, in the bases `1 ⊗ 1`, `x_i ⊗ 1` and `1 ⊗ 1`, `α ⊗ 1`
  let P : (Fp a b M).carrier →ₗ[k] (CFp C i N).carrier := CFp.lift C i
    (π ∘ₗ (Fp.p0 a b + (2⁻¹ : k) • (M.xl a + M.xl b) ∘ₗ Fp.p1 a b))
    ((2⁻¹ : k) • π ∘ₗ Fp.p1 a b) (π ∘ₗ Fp.p2 a b)
  have hP0 : ∀ u, CFp.p0 C i (P u) = π (Fp.p0 a b u) +
      (2⁻¹ : k) • (π (M.xl a (Fp.p1 a b u)) + π (M.xl b (Fp.p1 a b u))) := fun u => by
    change π (Fp.p0 a b u + (2⁻¹ : k) • (M.xl a (Fp.p1 a b u) + M.xl b (Fp.p1 a b u))) = _
    simp only [map_add, map_smul]
  have hP1 : ∀ u, CFp.p1 C i (P u) = (2⁻¹ : k) • π (Fp.p1 a b u) := fun u => rfl
  have hP2 : ∀ u, CFp.p2 C i (P u) = π (Fp.p2 a b u) := fun u => rfl
  have hcomm : ∀ p q u, M.xl p (M.xl q u) = M.xl q (M.xl p u) := M.xl_comm_apply
  have h2 : ∀ {V : Type} [AddCommGroup V] [Module k V] (v : V), (2⁻¹ : k) • (2 : k) • v = v :=
    fun v => by rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p u
    refine CFp.ext C i ?_ ?_ ?_
    · rw [map_sum]
      simp only [map_smul, CFp.p0_xl, smul_add, Finset.sum_add_distrib, smul_smul]
      rw [← Finset.sum_smul, ← Finset.sum_smul, sum_diffCoeff_mul_cartan, hP0, hP0, hP1]
      simp only [map_add, map_smul, smul_add, Finset.sum_add_distrib, smul_comm _ (2⁻¹ : k),
        ← Finset.smul_sum, ← h.xl, hxl, map_sub, Fp.p0_xl, Fp.p1_xl, map_neg, hcomm b a,
        hcomm p a, hcomm p b]
      module
    · rw [map_sum]
      simp only [map_smul, CFp.p1_xl, smul_add, Finset.sum_add_distrib, smul_smul]
      rw [← Finset.sum_smul, sum_diffCoeff_mul_cartan, hP1, hP0, hP1]
      simp only [map_add, map_smul, smul_add, smul_comm _ (2⁻¹ : k),
        ← Finset.smul_sum, ← h.xl, hxl, Fp.p1_xl]
      module
    · rw [map_sum]
      simp only [map_smul, CFp.p2_xl]
      rw [hP2, hP2, Fp.p2_xl, h.xl]
  · intro p u
    refine CFp.ext C i ?_ ?_ ?_
    · rw [map_sum]
      simp only [map_smul, CFp.p0_xr]
      rw [hP0, hP0]
      simp only [map_add, map_smul, smul_add, Finset.sum_add_distrib, smul_comm _ (2⁻¹ : k),
        ← Finset.smul_sum, ← h.xr, Fp.p0_xr, Fp.p1_xr, M.xl_xr_comm_apply]
    · rw [map_sum]
      simp only [map_smul, CFp.p1_xr]
      rw [hP1, hP1]
      simp only [map_smul, smul_comm _ (2⁻¹ : k), ← Finset.smul_sum, ← h.xr, Fp.p1_xr]
    · rw [map_sum]
      simp only [map_smul, CFp.p2_xr]
      rw [hP2, hP2, Fp.p2_xr, h.xr]
  · intro u
    refine CFp.ext C i ?_ ?_ ?_
    · rw [CFp.p0_d, hP0, hP0]
      simp only [map_add, map_smul, ← h.d, Fp.p0_d, Fp.p1_d, M.d_xl_apply]
    · rw [CFp.p1_d, hP1, hP1]
      simp only [map_smul, ← h.d, Fp.p1_d]
    · rw [CFp.p2_d, hP0, hP1, hP2, hP2, Fp.p2_d]
      simp only [map_add, map_smul, map_sub, ← h.d, hxl]
      module
  · intro p q u hu
    rw [Fp.mem_piece_iff] at hu
    obtain ⟨h0, h1, h3⟩ := hu
    rw [CFp.mem_piece_iff, hP0, hP1, hP2]
    have e : ∀ r, M.xl r (Fp.p1 a b u) ∈ M.piece (p + 1) q := fun r => by
      have := M.xl_mem r _ _ _ h1
      rwa [show p - 1 + 2 = p + 1 by ring] at this
    exact ⟨add_mem (h.mem _ _ _ h0) (Submodule.smul_mem _ _
      (add_mem (h.mem _ _ _ (e a)) (h.mem _ _ _ (e b)))),
      Submodule.smul_mem _ _ (h.mem _ _ _ h1), h.mem _ _ _ h3⟩
  · intro v
    obtain ⟨b1, hb1⟩ := h.surjective (CFp.p1 C i v)
    obtain ⟨b0, hb0⟩ := h.surjective (CFp.p0 C i v)
    obtain ⟨b2, hb2⟩ := h.surjective (CFp.p2 C i v)
    refine ⟨Fp.i0 a b (b0 - (M.xl a b1 + M.xl b b1)) + Fp.i1 a b ((2 : k) • b1) + Fp.i2 a b b2,
      CFp.ext C i ?_ ?_ ?_⟩
    · rw [hP0]
      simp only [map_add, Fp.p0_i0, Fp.p0_i1, Fp.p0_i2, Fp.p1_i0, Fp.p1_i1, Fp.p1_i2, add_zero,
        map_zero, map_sub, map_smul, hb0, smul_add, smul_zero, h2]
      module
    · rw [hP1]
      simp only [map_add, Fp.p1_i0, Fp.p1_i1, Fp.p1_i2, add_zero, zero_add, map_smul, hb1, h2]
    · rw [hP2]
      simp only [map_add, Fp.p2_i0, Fp.p2_i1, Fp.p2_i2, zero_add, hb2]
  · intro u hu
    have e1 : π (Fp.p1 a b u) = 0 := by
      have := hP1 u
      rw [hu, map_zero] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (inv_ne_zero two_ne_zero)
    have e0 : π (Fp.p0 a b u + (2⁻¹ : k) • (M.xl a (Fp.p1 a b u) + M.xl b (Fp.p1 a b u))) = 0 := by
      have := hP0 u
      rw [hu, map_zero] at this
      simp only [map_add, map_smul]
      exact this.symm
    have e2 : π (Fp.p2 a b u) = 0 := by
      have := hP2 u
      rw [hu, map_zero] at this
      exact this.symm
    obtain ⟨v1, hv1⟩ := h.ker _ e1
    obtain ⟨v0, hv0⟩ := h.ker _ e0
    obtain ⟨v2, hv2⟩ := h.ker _ e2
    refine ⟨Fp.i0 a b (v0 - (2⁻¹ : k) • (M.xl a v1 + M.xl b v1)) + Fp.i1 a b v1 + Fp.i2 a b v2,
      Fp.ext ?_ ?_ ?_⟩
    · simp only [map_sum, Fp.p0_xl, Finset.sum_add_distrib, ← Finset.sum_smul, sum_eps, zero_smul,
        add_zero, map_add, Fp.p0_i0, Fp.p0_i1, Fp.p0_i2, map_sub, map_smul, map_zero,
        Finset.sum_const_zero, Finset.sum_sub_distrib, ← Finset.smul_sum, ← hv0]
      simp only [hcomm _ a, hcomm _ b, ← map_sum, ← hv1]
      abel
    · simp only [map_sum, Fp.p1_xl, Finset.sum_add_distrib, ← Finset.sum_smul, sum_eps, zero_smul,
        add_zero, map_add, Fp.p1_i0, Fp.p1_i1, Fp.p1_i2, zero_add, map_zero, ← hv1]
    · simp only [map_sum, Fp.p2_xl, map_add, Fp.p2_i0, Fp.p2_i1, Fp.p2_i2, zero_add, map_zero,
        Finset.sum_const_zero, Finset.sum_add_distrib, ← hv2]

/-- The tensor product of a reduction with the Rouquier complex of the inverse of a generator. -/
theorem exists_fm (h : IsReduction k M N π) (i : Fin (n - 1)) :
    ∃ π' : (Fm (lo n i) (hi n i) M).carrier →ₗ[k] (CFm (QuantumGroup.glCartan n) i N).carrier,
      IsReduction k (Fm (lo n i) (hi n i) M) (CFm (QuantumGroup.glCartan n) i N) π' := by
  set a := lo n i with ha
  set b := hi n i with hb
  set C := QuantumGroup.glCartan n with hC
  have hxl : ∀ z, N.xl i (π z) = π (M.xl a z) - π (M.xl b z) := fun z => (h.xl_sub i z).symm
  -- the map, in the bases `1 ⊗ 1`, `x_i ⊗ 1` and `1 ⊗ 1`, `α ⊗ 1`
  let P : (Fm a b M).carrier →ₗ[k] (CFm C i N).carrier := CFm.lift C i
    ((2⁻¹ : k) • π ∘ₗ Fm.p0 a b)
    (π ∘ₗ (Fm.p1 a b + (2⁻¹ : k) • (M.xl a + M.xl b) ∘ₗ Fm.p2 a b))
    ((2⁻¹ : k) • π ∘ₗ Fm.p2 a b)
  have hP1 : ∀ u, CFm.p1 C i (P u) = π (Fm.p1 a b u) +
      (2⁻¹ : k) • (π (M.xl a (Fm.p2 a b u)) + π (M.xl b (Fm.p2 a b u))) := fun u => by
    change π (Fm.p1 a b u + (2⁻¹ : k) • (M.xl a (Fm.p2 a b u) + M.xl b (Fm.p2 a b u))) = _
    simp only [map_add, map_smul]
  have hP0 : ∀ u, CFm.p0 C i (P u) = (2⁻¹ : k) • π (Fm.p0 a b u) := fun u => rfl
  have hP2 : ∀ u, CFm.p2 C i (P u) = (2⁻¹ : k) • π (Fm.p2 a b u) := fun u => rfl
  have hcomm : ∀ p q u, M.xl p (M.xl q u) = M.xl q (M.xl p u) := M.xl_comm_apply
  have h2 : ∀ {V : Type} [AddCommGroup V] [Module k V] (v : V), (2⁻¹ : k) • (2 : k) • v = v :=
    fun v => by rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p u
    refine CFm.ext C i ?_ ?_ ?_
    · rw [map_sum]
      simp only [map_smul, CFm.p0_xl]
      rw [hP0, hP0, Fm.p0_xl, h.xl]
      simp only [map_smul, smul_comm _ (2⁻¹ : k), ← Finset.smul_sum]
    · rw [map_sum]
      simp only [map_smul, CFm.p1_xl, smul_add, Finset.sum_add_distrib, smul_smul]
      rw [← Finset.sum_smul, ← Finset.sum_smul, sum_diffCoeff_mul_cartan, hP1, hP1, hP2]
      simp only [map_add, map_smul, smul_add, Finset.sum_add_distrib, smul_comm _ (2⁻¹ : k),
        ← Finset.smul_sum, ← h.xl, hxl, map_sub, Fm.p1_xl, Fm.p2_xl, map_neg, hcomm b a,
        hcomm p a, hcomm p b]
      module
    · rw [map_sum]
      simp only [map_smul, CFm.p2_xl, smul_add, Finset.sum_add_distrib, smul_smul]
      rw [← Finset.sum_smul, sum_diffCoeff_mul_cartan, hP2, hP1, hP2]
      simp only [map_add, map_smul, smul_add, smul_comm _ (2⁻¹ : k),
        ← Finset.smul_sum, ← h.xl, hxl, Fm.p2_xl]
      module
  · intro p u
    refine CFm.ext C i ?_ ?_ ?_
    · rw [map_sum]
      simp only [map_smul, CFm.p0_xr]
      rw [hP0, hP0]
      simp only [map_smul, smul_comm _ (2⁻¹ : k), ← Finset.smul_sum, ← h.xr, Fm.p0_xr]
    · rw [map_sum]
      simp only [map_smul, CFm.p1_xr]
      rw [hP1, hP1]
      simp only [map_add, map_smul, smul_add, Finset.sum_add_distrib, smul_comm _ (2⁻¹ : k),
        ← Finset.smul_sum, ← h.xr, Fm.p1_xr, Fm.p2_xr, M.xl_xr_comm_apply]
    · rw [map_sum]
      simp only [map_smul, CFm.p2_xr]
      rw [hP2, hP2]
      simp only [map_smul, smul_comm _ (2⁻¹ : k), ← Finset.smul_sum, ← h.xr, Fm.p2_xr]
  · intro u
    refine CFm.ext C i ?_ ?_ ?_
    · rw [CFm.p0_d, hP0, hP0]
      simp only [map_smul, map_neg, smul_neg, ← h.d, Fm.p0_d]
    · rw [CFm.p1_d, hP0, hP1, hP1, Fm.p1_d, Fm.p2_d]
      simp only [map_add, map_smul, map_neg, ← h.d, hxl, M.d_xl_apply]
      module
    · rw [CFm.p2_d, hP0, hP2, hP2, Fm.p2_d]
      simp only [map_add, map_smul, smul_add, ← h.d]
  · intro p q u hu
    rw [Fm.mem_piece_iff] at hu
    obtain ⟨h0, h1, h3⟩ := hu
    rw [CFm.mem_piece_iff, hP0, hP1, hP2]
    have e : ∀ r, M.xl r (Fm.p2 a b u) ∈ M.piece (p + 1) q := fun r => by
      have := M.xl_mem r _ _ _ h3
      rwa [show p - 1 + 2 = p + 1 by ring] at this
    exact ⟨Submodule.smul_mem _ _ (h.mem _ _ _ h0), add_mem (h.mem _ _ _ h1)
      (Submodule.smul_mem _ _ (add_mem (h.mem _ _ _ (e a)) (h.mem _ _ _ (e b)))),
      Submodule.smul_mem _ _ (h.mem _ _ _ h3)⟩
  · intro v
    obtain ⟨b1, hb1⟩ := h.surjective (CFm.p1 C i v)
    obtain ⟨b0, hb0⟩ := h.surjective (CFm.p0 C i v)
    obtain ⟨b2, hb2⟩ := h.surjective (CFm.p2 C i v)
    refine ⟨Fm.i0 a b ((2 : k) • b0) + Fm.i1 a b (b1 - (M.xl a b2 + M.xl b b2)) +
      Fm.i2 a b ((2 : k) • b2), CFm.ext C i ?_ ?_ ?_⟩
    · rw [hP0]
      simp only [map_add, Fm.p0_i0, Fm.p0_i1, Fm.p0_i2, add_zero, map_smul, smul_zero, hb0, h2]
    · rw [hP1]
      simp only [map_add, Fm.p1_i0, Fm.p1_i1, Fm.p1_i2, Fm.p2_i0, Fm.p2_i1, Fm.p2_i2, add_zero,
        zero_add, map_zero, map_sub, map_smul, hb1, smul_add, smul_zero, h2]
      module
    · rw [hP2]
      simp only [map_add, Fm.p2_i0, Fm.p2_i1, Fm.p2_i2, zero_add, map_smul, smul_zero, hb2, h2]
  · intro u hu
    have e2 : π (Fm.p2 a b u) = 0 := by
      have := hP2 u
      rw [hu, map_zero] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (inv_ne_zero two_ne_zero)
    have e0 : π (Fm.p0 a b u) = 0 := by
      have := hP0 u
      rw [hu, map_zero] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (inv_ne_zero two_ne_zero)
    have e1 : π (Fm.p1 a b u + (2⁻¹ : k) • (M.xl a (Fm.p2 a b u) + M.xl b (Fm.p2 a b u))) = 0 := by
      have := hP1 u
      rw [hu, map_zero] at this
      simp only [map_add, map_smul]
      exact this.symm
    obtain ⟨v1, hv1⟩ := h.ker _ e1
    obtain ⟨v0, hv0⟩ := h.ker _ e0
    obtain ⟨v2, hv2⟩ := h.ker _ e2
    refine ⟨Fm.i0 a b v0 + Fm.i1 a b (v1 - (2⁻¹ : k) • (M.xl a v2 + M.xl b v2)) + Fm.i2 a b v2,
      Fm.ext ?_ ?_ ?_⟩
    · simp only [map_sum, Fm.p0_xl, map_add, Fm.p0_i0, Fm.p0_i1, Fm.p0_i2, add_zero, map_zero,
        Finset.sum_const_zero, Finset.sum_add_distrib, ← hv0]
    · simp only [map_sum, Fm.p1_xl, Finset.sum_add_distrib, ← Finset.sum_smul, sum_eps, zero_smul,
        add_zero, map_add, Fm.p1_i0, Fm.p1_i1, Fm.p1_i2, map_sub, map_smul, map_zero,
        Finset.sum_const_zero, Finset.sum_sub_distrib, ← Finset.smul_sum, ← hv1]
      simp only [hcomm _ a, hcomm _ b, ← map_sum, ← hv2]
      abel
    · simp only [map_sum, Fm.p2_xl, Finset.sum_add_distrib, ← Finset.sum_smul, sum_eps, zero_smul,
        add_zero, map_add, Fm.p2_i0, Fm.p2_i1, Fm.p2_i2, zero_add, map_zero, ← hv2]

end IsReduction

/-- The model of the Rouquier complex of a braid word on `n` strands over the polynomials in the
differences of the variables. -/
def diffModel (n : ℕ) (w : List (Fin (n - 1) × Bool)) : BimoduleComplex k (n - 1) :=
  w.foldr (fun l M => if l.2 then CFp (QuantumGroup.glCartan n) l.1 M
    else CFm (QuantumGroup.glCartan n) l.1 M) (regular k (n - 1))

variable [CharZero k]

/-- The model over the differences is the quotient of the model over all the variables by the sum
of the left multiplications. -/
theorem exists_isReduction_rouquierModel (w : List (Fin (n - 1) × Bool)) :
    ∃ π : (rouquierModel k n w).carrier →ₗ[k] (diffModel k n w).carrier,
      IsReduction k (rouquierModel k n w) (diffModel k n w) π := by
  induction w with
  | nil => exact ⟨_, isReduction_regular k n⟩
  | cons l w ih =>
    obtain ⟨i, e⟩ := l
    obtain ⟨π, h⟩ := ih
    cases e
    · exact h.exists_fm i
    · exact h.exists_fp i

/-- The Rouquier complex of the realization of type `A` is homotopy equivalent to its model over
the differences. -/
theorem htpyEquiv_rouquierCartan_diffModel (w : List (Fin (n - 1) × Bool)) :
    HtpyEquiv (rouquierCartan k ((QuantumGroup.glCartan n).rootRealization k) w)
      (diffModel k n w) := by
  induction w with
  | nil => exact HtpyEquiv.refl _
  | cons l w ih =>
    obtain ⟨i, e⟩ := l
    cases e
    · exact ((HtpyEquiv.refl _).tensor ih).trans (cartanNegative_tensor k _ i _)
    · exact ((HtpyEquiv.refl _).tensor ih).trans (cartanPositive_tensor k _ i _)

end FurtherTheorems.TriplyGraded
