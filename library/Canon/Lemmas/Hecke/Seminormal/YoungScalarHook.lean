/-
The scalar of a Young quasi-idempotent is the product of the quantum hook lengths.
-/
import Canon.Lemmas.Hecke.Seminormal.MarkovFamily
import Canon.Lemmas.Hecke.Seminormal.YoungScalarUnit
import Canon.Lemmas.Hecke.TraceWeights
import Canon.Lemmas.Young.HookLengthRow
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The scalar of a Young quasi-idempotent

Let `e = A T_β B T_β⁻¹` be the quasi-idempotent of a diagram `μ` and let `h(c)` be the hook length
and `i(c)` the row, counted from `0`, of a cell `c`.  Then, in the Hecke algebra at every unit `t`
of every commutative ring, `e * e = t ^ (-∑ i(c)) ∏ [h(c)] • e`.

The trace with Markov parameter `0` is `1` at `e`, so at admissible parameters the scalar is the
inverse of the value of this trace at a primitive idempotent of `μ`.  This value is the
Jacobi–Trudi determinant in the values `1 / [k]!` at the rows, a Vandermonde determinant in the
`[μ_i + N - 1 - i]`.  The general case follows from the generic one, as the trace pairing makes
the Hecke algebra over a ring embed into that over a larger ring.

## Main results

* `HeckeAlgebraB.ContentRep.jtDet_inv_qnum_factorial_mul`: the determinant.
* `HeckeAlgebraB.ContentRep.trGen_zero_matUnit_mul_prod_hookLength`: the value of the trace.
* `HeckeAlgebraB.ContentRep.youngElt_mul_self_hookLength`: the law over every ring.
-/

open Finset Matrix

namespace HeckeAlgebraB

namespace ContentRep

open YoungDiagram JacobiTrudi Induced

section Determinant

variable {R : Type*} [CommRing R]

/-- The sum of `b (N - 1 - b)` and the sum of the numbers below the numbers below `N` agree. -/
theorem sum_range_mul_sub (N : ℕ) :
    ∑ b ∈ range N, b * (N - 1 - b) = ∑ k ∈ range N, ∑ r ∈ range k, r := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ _ N, ← ih, Nat.add_sub_cancel, Nat.sub_self, mul_zero,
      add_zero, ← sum_add_distrib]
    refine sum_congr rfl fun b hb => ?_
    rw [mem_range] at hb
    rw [show N - b = N - 1 - b + 1 by omega, mul_add, mul_one]

/-- A double product over the pairs `i < j` of `Fin N` with both indices reversed. -/
theorem prod_prod_Ioi_rev {M : Type*} [CommMonoid M] {N : ℕ} (g : Fin N → Fin N → M) :
    ∏ i : Fin N, ∏ j ∈ Ioi i, g j.rev i.rev = ∏ a : Fin N, ∏ b ∈ Ioi a, g a b := by
  rw [prod_sigma', prod_sigma']
  refine prod_nbij' (fun p => ⟨p.2.rev, p.1.rev⟩) (fun p => ⟨p.2.rev, p.1.rev⟩) ?_ ?_ ?_ ?_ ?_ <;>
    simp

variable {K : Type*} [Field K]

/-- **The Jacobi–Trudi determinant in the numbers `1 / [k]!`.** -/
theorem jtDet_inv_qnum_factorial_mul (t : Kˣ) (hq : ∀ d : ℕ, d ≠ 0 → qnum t (d : ℤ) ≠ 0)
    (μ : YoungDiagram) {N : ℕ} (hN : μ.colLen 0 ≤ N) (h : ℕ → K)
    (hh : ∀ k, h k * ∏ j ∈ range k, qnum t ((j + 1 : ℕ) : ℤ) = 1) :
    jtDet h (μ.rowSeq N) * ∏ c ∈ μ.cells, qnum t (μ.hookLength c : ℤ) =
      (t : K) ^ ∑ c ∈ μ.cells, c.1 := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ → ℕ, L = fun a => μ.rowLen a + (N - 1 - a) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → K, F = fun k => ∏ j ∈ range k, qnum t ((j + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Polynomial K,
      P = fun k => ∏ r ∈ range k, (Polynomial.X - Polynomial.C (qnum t (r : ℤ))) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin N → K, y = fun a : Fin N => qnum t (L a : ℤ) := ⟨_, rfl⟩
  -- the entries
  have entry : ∀ i j : Fin N, F (L i) * extend h ((μ.rowSeq N i : ℤ) - i + j) =
      (∏ r ∈ range (N - 1 - j), ((t : K) ^ r)⁻¹) * (P (N - 1 - j)).eval (y i) := by
    intro i j
    have hi := i.2
    have hj := j.2
    rw [hP, Polynomial.eval_prod, ← prod_mul_distrib]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hy]
    rw [show (∏ r ∈ range (N - 1 - (j : ℕ)), ((t : K) ^ r)⁻¹ *
        (qnum t (L i : ℤ) - qnum t (r : ℤ))) =
        ∏ r ∈ range (N - 1 - (j : ℕ)), qnum t ((L i : ℤ) - r) from prod_congr rfl fun r _ => by
      rw [qnum_sub_qnum, zp_natCast, inv_mul_cancel_left₀ (pow_ne_zero _ t.ne_zero)]]
    rcases le_or_gt (N - 1 - (j : ℕ)) (L i) with hle | hgt
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have hidx : (μ.rowSeq N i : ℤ) - i + j = (d : ℤ) := by
        simp only [YoungDiagram.rowSeq]
        simp only [hL] at hd
        omega
      rw [hidx, extend_natCast, hd, add_comm, hF]
      simp only [prod_range_add]
      rw [mul_comm _ (h d), ← mul_assoc, hh, one_mul, ← prod_range_reflect]
      refine prod_congr rfl fun r hr => congrArg _ ?_
      rw [mem_range] at hr
      omega
    · have hidx : (μ.rowSeq N i : ℤ) - i + j < 0 := by
        simp only [YoungDiagram.rowSeq]
        simp only [hL] at hgt
        omega
      rw [extend_of_neg h hidx, mul_zero, prod_eq_zero (mem_range.2 hgt)]
      rw [sub_self, qnum_zero]
  -- the determinant
  have hdet : (∏ i : Fin N, F (L i)) * jtDet h (μ.rowSeq N) =
      (∏ j : Fin N, ∏ r ∈ range (N - 1 - j), ((t : K) ^ r)⁻¹) *
        ∏ a : Fin N, ∏ b ∈ Ioi a, (y a - y b) := by
    have h1 : (∏ i : Fin N, F (L i)) * jtDet h (μ.rowSeq N) =
        (∏ j : Fin N, ∏ r ∈ range (N - 1 - j), ((t : K) ^ r)⁻¹) *
          det (Matrix.of fun i j : Fin N => (P (N - 1 - j)).eval (y i)) := by
      rw [jtDet, ← det_mul_column, ← det_mul_row]
      exact congrArg det (Matrix.ext fun i j => entry i j)
    have h2 : det (Matrix.of fun i j : Fin N => (P (N - 1 - j)).eval (y i)) =
        det (vandermonde fun i : Fin N => y i.rev) := by
      rw [det_eval_matrixOfPolynomials_eq_det_vandermonde (fun i : Fin N => y i.rev)
        (fun j => P j) (fun j => ?_) (fun j => ?_)]
      · rw [← det_submatrix_equiv_self Fin.revPerm]
        refine congrArg det (Matrix.ext fun i j => ?_)
        have := j.2
        simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.revPerm_apply, Fin.val_rev]
        rw [show N - 1 - (N - ((j : ℕ) + 1)) = j by omega]
      · rw [hP, Polynomial.natDegree_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C _]
        simp
      · rw [hP]
        exact Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C _
    rw [h1, h2, det_vandermonde, prod_prod_Ioi_rev fun a b => y a - y b]
  -- the hooks of the rows
  obtain ⟨D, hD⟩ : ∃ D : ℕ → K,
      D = fun a => ∏ k ∈ Ico (a + 1) N, qnum t ((L a - L k : ℕ) : ℤ) := ⟨_, rfl⟩
  have hpair : ∀ a : Fin N, ∏ b ∈ Ioi a, (y a - y b) =
      (∏ k ∈ Ico ((a : ℕ) + 1) N, (t : K) ^ L k) * D a := by
    intro a
    have e : Ico ((a : ℕ) + 1) N = (Ioi a).map Fin.valEmbedding := by
      rw [Fin.map_valEmbedding_Ioi]
      ext k
      simp
    rw [hD, ← prod_mul_distrib, e, prod_map]
    refine prod_congr rfl fun b hb => ?_
    rw [mem_Ioi] at hb
    have hab : (a : ℕ) < b := hb
    have := μ.rowLen_anti a b hab.le
    have hb' := b.2
    rw [hy, Fin.valEmbedding_apply, qnum_sub_qnum, zp_natCast, Nat.cast_sub]
    simp only [hL]
    omega
  have hDne : ∀ a < N, D a ≠ 0 := fun a ha => by
    rw [hD]
    refine prod_ne_zero_iff.2 fun k hk => hq _ ?_
    rw [mem_Ico] at hk
    have := μ.rowLen_anti a k (by omega)
    simp only [hL]
    omega
  have hrow : ∀ a < N, F (L a) =
      (∏ j ∈ range (μ.rowLen a), qnum t (μ.hookLength (a, j) : ℤ)) * D a := by
    intro a ha
    rw [hF, hD]
    simp only [hL]
    exact (μ.prod_hookLength_row_mul hN ha fun m => qnum t (m : ℤ)).symm
  -- put together
  simp only [hpair, prod_mul_distrib] at hdet
  rw [Fin.prod_univ_eq_prod_range (fun a => F (L a)) N,
    Fin.prod_univ_eq_prod_range (fun a => ∏ r ∈ range (N - 1 - a), ((t : K) ^ r)⁻¹) N,
    Fin.prod_univ_eq_prod_range (fun a => ∏ k ∈ Ico (a + 1) N, (t : K) ^ L k) N,
    Fin.prod_univ_eq_prod_range D N, prod_congr rfl fun a ha => hrow a (mem_range.1 ha),
    prod_mul_distrib, ← μ.prod_cells_eq_prod_rows hN fun c => qnum t (μ.hookLength c : ℤ),
    ← mul_assoc (∏ a ∈ range N, ∏ r ∈ range (N - 1 - a), ((t : K) ^ r)⁻¹)] at hdet
  have hDN : ∏ a ∈ range N, D a ≠ 0 := prod_ne_zero_iff.2 fun a ha => hDne a (mem_range.1 ha)
  have h3 : jtDet h (μ.rowSeq N) * ∏ c ∈ μ.cells, qnum t (μ.hookLength c : ℤ) =
      (∏ a ∈ range N, ∏ r ∈ range (N - 1 - a), ((t : K) ^ r)⁻¹) *
        ∏ a ∈ range N, ∏ k ∈ Ico (a + 1) N, (t : K) ^ L k := by
    refine mul_right_cancel₀ hDN ?_
    linear_combination hdet
  rw [h3]
  have hswap : ∏ a ∈ range N, ∏ k ∈ Ico (a + 1) N, (t : K) ^ L k =
      ∏ k ∈ range N, ∏ _a ∈ range k, (t : K) ^ L k :=
    prod_comm' fun a k => by simp only [mem_range, mem_Ico]; omega
  rw [hswap, prod_range_reflect (fun k => ∏ r ∈ range k, ((t : K) ^ r)⁻¹)]
  simp_rw [prod_inv_distrib, prod_pow_eq_pow_sum,
    show ∀ k, ∏ r ∈ range k, (t : K) ^ r = (t : K) ^ ∑ r ∈ range k, r from
      fun k => prod_pow_eq_pow_sum _ id _, prod_pow_eq_pow_sum]
  rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ t.ne_zero), ← pow_add,
    μ.sum_cells_eq_sum_rows hN fun c => c.1, ← sum_range_mul_sub, ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun b _ => ?_)
  simp only [hL, sum_const, card_range, smul_eq_mul]
  ring

end Determinant

section Trace

variable {K : Type*} [Field K] [CharZero K] {t : Kˣ}

/-- **The trace with Markov parameter `0` at a primitive idempotent.** -/
theorem trGen_zero_matUnit_mul_prod_hookLength (ht : Admissible t) {m : ℕ} (U : Std (m + 1)) :
    trGen (0 : K) m (matUnit ht U U) * ∏ c ∈ U.shape.cells, qnum t (U.shape.hookLength c : ℤ) =
      (t : K) ^ ∑ c ∈ U.shape.cells, c.1 := by
  have hfam := isTraceFamily_markovFamily (t := t) (1 : K) 0
  have hτ : trGen (0 : K) m (matUnit ht U U) = markovFamily t 1 0 (m + 1) (matUnit ht U U) := by
    rw [markovFamily_apply, one_pow, one_mul]
    rfl
  rw [hτ, hfam.apply_matUnit_eq_jtDet ht _ U le_rfl]
  refine jtDet_inv_qnum_factorial_mul t (fun d hd => (ht.isUnit_qnum (by omega)).ne_zero) _ le_rfl _
    fun k => ?_
  cases k with
  | zero => rw [hfam.rowValue_zero, prod_range_zero, mul_one]
  | succ k =>
    have h := markov_matUnit_row_mul_prod ht (S := K) (markovFamily t 1 0) 1 0
      (by rw [markovFamily_apply, family_one, one_pow, mul_one]) hfam.map_mul_comm
      (fun m x => markovFamily_incl 1 0 (m + 1) x)
      (fun m x => by rw [markovFamily_incl_mul_T, one_mul]) k
    simp only [Algebra.algebraMap_self, RingHom.id_apply, mul_zero, add_zero, prod_const_one] at h
    simp only [Nat.cast_add, Nat.cast_one]
    exact h

end Trace

section BaseChange

variable {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {t : Rˣ} {m : ℕ}

/-- The base change carries multiples to multiples by the image. -/
theorem mapUnit_smul (r : R) (x : HeckeAlgebraB R ((t : R) - 1) t m) :
    mapUnit f t m (r • x) = f r • mapUnit f t m x := by
  rw [Algebra.smul_def, map_mul, mapUnit_algebraMap, ← Algebra.smul_def]

/-- The base change carries lifts of permutations to lifts. -/
theorem mapUnit_permT (π : Equiv.Perm (Fin (m + 1))) :
    mapUnit f t (m + 1) (permT t π) = permT (Units.map (f : R →* R') t) π :=
  map_permT _ (fun i => mapUnit_T f t (m := m + 1) i) π

/-- The base change of a right inverse of a basis element. -/
private theorem permT_mul_mapUnit {π : Equiv.Perm (Fin (m + 1))}
    {Y : HeckeAlgebraB R ((t : R) - 1) t (m + 1)} (h : permT t π * Y = 1) :
    permT (Units.map (f : R →* R') t) π * mapUnit f t (m + 1) Y = 1 := by
  rw [← mapUnit_permT, ← map_mul, h, map_one]

/-- The base change carries the quantum integers to quantum integers. -/
theorem map_qnum_natCast (d : ℕ) :
    f (qnum t (d : ℤ)) = qnum (Units.map (f : R →* R') t) (d : ℤ) := by
  rw [qnum_natCast, qnum_natCast, map_sum]
  simp

/-- The base change carries quasi-idempotents to quasi-idempotents. -/
theorem mapUnit_youngElt (P Q : Std (m + 1)) (β : Equiv.Perm (Fin (m + 1)))
    (Y : HeckeAlgebraB R ((t : R) - 1) t (m + 1)) :
    mapUnit f t (m + 1) (youngElt t P Q β Y) =
      youngElt (Units.map (f : R →* R') t) P Q β (mapUnit f t (m + 1) Y) := by
  rw [youngElt, youngElt, map_mul, map_mul, map_mul, mapUnit_permT]
  congr 3
  · rw [youngRow, youngRow, Garside.Perm.stabSum, Garside.Perm.stabSum, map_sum]
    exact Finset.sum_congr rfl fun π _ => by
      rw [mapUnit_smul, one_pow, map_one, one_pow]; exact congrArg _ (mapUnit_permT f π)
  · rw [youngCol, youngCol, Garside.Perm.stabSum, Garside.Perm.stabSum, map_sum]
    exact Finset.sum_congr rfl fun π _ => by
      rw [mapUnit_smul, map_pow, map_neg]; exact congrArg _ (mapUnit_permT f π)

/-- An injective change of the ring of scalars is injective on the Hecke algebras. -/
theorem mapUnit_injective (hf : Function.Injective f) :
    Function.Injective (mapUnit f t (m + 1)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  refine eq_zero_of_forall_trGen_zero t.isUnit m x fun y => hf ?_
  have h := trGen_mapUnit f 0 (y * x)
  rw [map_zero, map_mul, hx, mul_zero, map_zero] at h
  rw [← h, map_zero]

end BaseChange

section Law

variable {R : Type*} [CommRing R] {m : ℕ}

/-- **The quasi-idempotent law with the product of the hook lengths**, at every unit `t` of every
commutative ring. -/
theorem youngElt_mul_self_hookLength (t : Rˣ) {P Q : Std (m + 1)}
    (hP : ∀ i j : Fin (m + 1), i < j →
      (P.box i).1 < (P.box j).1 ∨ ((P.box i).1 = (P.box j).1 ∧ (P.box i).2 < (P.box j).2))
    (hQ : ∀ i j : Fin (m + 1), i < j →
      (Q.box i).2 < (Q.box j).2 ∨ ((Q.box i).2 = (Q.box j).2 ∧ (Q.box i).1 < (Q.box j).1))
    (hPQ : P.shape = Q.shape) {β : Equiv.Perm (Fin (m + 1))} (hβ : ∀ a, P.box (β a) = Q.box a)
    {Y : HeckeAlgebraB R ((t : R) - 1) t (m + 1)} (hY : permT t β * Y = 1) :
    youngElt t P Q β Y * youngElt t P Q β Y =
      (((t⁻¹ : Rˣ) : R) ^ (∑ c ∈ P.shape.cells, c.1) *
        ∏ c ∈ P.shape.cells, qnum t (P.shape.hookLength c : ℤ)) • youngElt t P Q β Y := by
  classical
  -- the generic parameter
  let U : (LaurentPolynomial ℤ)ˣ := (LaurentPolynomial.isUnit_T 1).unit
  let ι : LaurentPolynomial ℤ →+* FractionRing (LaurentPolynomial ℤ) := algebraMap _ _
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have : CharZero (FractionRing (LaurentPolynomial ℤ)) :=
    charZero_of_injective_ringHom (f := (ι.comp Polynomial.toLaurent).comp Polynomial.C)
      ((hι.comp Polynomial.toLaurent_injective).comp Polynomial.C_injective)
  set K := FractionRing (LaurentPolynomial ℤ)
  have hadm : Admissible (Units.map (ι : LaurentPolynomial ℤ →* K) U) := by
    refine admissible_of_pow_ne_one _ fun j hj e => ?_
    rw [Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec, ← map_pow, ← map_one ι,
      LaurentPolynomial.T_pow, mul_one, ← LaurentPolynomial.T_zero] at e
    have := AddMonoidAlgebra.single_left_injective one_ne_zero (hι e)
    omega
  obtain ⟨v, hv⟩ := isUnit_permT U β
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀, permT U β * Y₀ = 1 := ⟨_, by rw [← hv, Units.mul_inv]⟩
  -- the law at the generic parameter
  have hgen : youngElt U P Q β Y₀ * youngElt U P Q β Y₀ =
      (((U⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) ^ (∑ c ∈ P.shape.cells, c.1) *
        ∏ c ∈ P.shape.cells, qnum U (P.shape.hookLength c : ℤ)) • youngElt U P Q β Y₀ := by
    apply mapUnit_injective ι hι
    rw [map_mul, mapUnit_smul, mapUnit_youngElt]
    have hY₁ := permT_mul_mapUnit ι hY₀
    have h1 := map_youngElt hadm hP hQ hPQ β (mapUnit ι U (m + 1) Y₀) (trGen (0 : K) m)
      (trGen_comm 0 m)
    rw [trGen_zero_youngElt hP hQ hβ hY₁, smul_eq_mul] at h1
    have h2 := trGen_zero_matUnit_mul_prod_hookLength hadm P
    rw [youngElt_mul_self hadm hP hQ hPQ β]
    congr 1
    rw [map_mul, map_pow, map_prod]
    simp only [map_qnum_natCast]
    rw [show ι ((U⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
        (((Units.map (ι : LaurentPolynomial ℤ →* K) U)⁻¹ : Kˣ) : K) from
      by rw [← map_inv]; rfl, Units.val_inv_eq_inv_val, inv_pow,
      eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ (Units.ne_zero _)), ← h2]
    linear_combination -(∏ c ∈ P.shape.cells,
      qnum (Units.map (ι : LaurentPolynomial ℤ →* K) U) (P.shape.hookLength c : ℤ)) * h1
  -- specialization
  let g : LaurentPolynomial ℤ →+* R := LaurentPolynomial.eval₂ (Int.castRingHom R) t
  have hUt : Units.map (g : LaurentPolynomial ℤ →* R) U = t := Units.ext (by
    simp [g, U])
  clear_value g
  subst hUt
  have hYeq : mapUnit g U (m + 1) Y₀ = Y :=
    (isUnit_permT _ β).mul_left_cancel ((permT_mul_mapUnit g hY₀).trans hY.symm)
  have h := congrArg (mapUnit g U (m + 1)) hgen
  rw [map_mul, mapUnit_smul, mapUnit_youngElt, hYeq, map_mul, map_pow, map_prod] at h
  simp only [map_qnum_natCast] at h
  exact h

end Law

end ContentRep

end HeckeAlgebraB
