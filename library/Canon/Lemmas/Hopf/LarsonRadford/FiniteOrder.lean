/-
The trace of an automorphism of finite order of a semisimple algebra with a fixed character.
-/
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Canon.Lemmas.SquaredNorm.InvolutionTrace

/-!
# Automorphisms of finite order of semisimple algebras

Let `k` be an algebraically closed field of characteristic zero and `θ` an automorphism of
finite order of a finite-dimensional semisimple `k`-algebra `A` which fixes a character
`ε : A → k`. The trace of `θ` on `A` is the sum, over the blocks `Matrix d d k` that `θ` maps to
themselves, of `tr u * tr u⁻¹` where `θ` is conjugation by `u`; with `u ^ M = 1` and `ω` a
primitive `M`-th root of unity this is the value at `ω` of a rational polynomial whose value at
a complex primitive `M`-th root of unity is a sum of squares of absolute values, one of which,
that of the block of `ε`, is positive.

* `Hopf.exists_nat_trace_pow_of_pow_eq_one`: the traces of the powers of a matrix of finite
  order as combinations of roots of unity with natural coefficients.
* `Hopf.trace_algEquiv_ne_zero`: the trace of `θ` is not zero.
-/

open Polynomial Matrix Finset
open scoped ComplexConjugate

namespace Hopf

variable {k : Type*} [Field k] [CharZero k]

/-- A rational polynomial vanishing at a primitive `M`-th root of unity of one field of
characteristic zero vanishes at the primitive `M`-th roots of unity of every other. -/
theorem aeval_eq_zero_of_isPrimitiveRoot {L : Type*} [Field L] [CharZero L] {M : ℕ} (hM : 0 < M)
    {ω : k} (hω : IsPrimitiveRoot ω M) {η : L} (hη : IsPrimitiveRoot η M) {Q : ℚ[X]}
    (hQ : aeval ω Q = 0) : aeval η Q = 0 := by
  obtain ⟨R, rfl⟩ : minpoly ℚ η ∣ Q := by
    rw [← cyclotomic_eq_minpoly_rat hη hM, cyclotomic_eq_minpoly_rat hω hM]
    exact minpoly.dvd ℚ ω hQ
  rw [map_mul, minpoly.aeval, zero_mul]

/-- A matrix `U` with `U ^ M = 1` has, for a primitive `M`-th root of unity `ω`, multiplicities
`a l` of the eigenvalues `ω ^ l`: they add up to the size of `U`, and the trace of `U ^ s` is
`∑ l, a l * ω ^ (l * s)` for every `s`. -/
theorem exists_nat_trace_pow_of_pow_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (hM : 0 < M) {ω : k} (hω : IsPrimitiveRoot ω M) {U : Matrix ι ι k} (hU : U ^ M = 1) :
    ∃ a : Fin M → ℕ, ∑ l, a l = Fintype.card ι ∧
      ∀ s : ℕ, (U ^ s).trace = ∑ l : Fin M, (a l : k) * ω ^ ((l : ℕ) * s) := by
  have hω0 : ω ≠ 0 := hω.ne_zero hM.ne'
  have hM0 : (M : k) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  set v : Fin M → Matrix ι ι k := fun l => (ω ^ (l : ℕ))⁻¹ • U with hv
  set P : Fin M → Matrix ι ι k := fun l => (M : k)⁻¹ • ∑ j ∈ range M, v l ^ j with hP
  have hvM : ∀ l, v l ^ M = 1 := fun l => by
    rw [hv, smul_pow, hU, inv_pow, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, inv_one,
      one_smul]
  have hvS : ∀ l, ∀ i : ℕ, v l ^ i * (∑ j ∈ range M, v l ^ j) = ∑ j ∈ range M, v l ^ j := by
    intro l i
    induction i with
    | zero => simp
    | succ i ih =>
      have h := mul_geom_sum (v l) M
      rw [hvM, sub_self, sub_mul, one_mul, sub_eq_zero] at h
      rw [pow_succ, mul_assoc, h, ih]
  have hPidem : ∀ l, IsIdempotentElem (P l) := by
    intro l
    rw [IsIdempotentElem, hP, smul_mul_smul_comm, Finset.sum_mul]
    simp only [hvS]
    rw [Finset.sum_const, card_range, ← Nat.cast_smul_eq_nsmul k, smul_smul, mul_assoc,
      inv_mul_cancel₀ hM0, mul_one]
  choose a ha using fun l => SquaredNorm.exists_nat_trace_of_isIdempotentElem (P l) (hPidem l)
  have hsum : ∀ s : ℕ, s < M → ∑ l : Fin M, ω ^ ((l : ℕ) * s) • P l = U ^ s := by
    intro s hs
    have horth : ∀ j ∈ range M, ∑ l : Fin M, ω ^ ((l : ℕ) * s) * ((ω ^ (l : ℕ))⁻¹) ^ j =
        if j = s then (M : k) else 0 := by
      intro j hj
      have h1 : ∀ l : Fin M, ω ^ ((l : ℕ) * s) * ((ω ^ (l : ℕ))⁻¹) ^ j =
          (ω ^ s * (ω ^ j)⁻¹) ^ (l : ℕ) := by
        intro l
        rw [mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm s, mul_comm j]
      rw [Finset.sum_congr rfl fun l _ => h1 l]
      rw [Fin.sum_univ_eq_sum_range (fun l => (ω ^ s * (ω ^ j)⁻¹) ^ l)]
      by_cases hjs : j = s
      · subst hjs
        simp [pow_ne_zero _ hω0]
      · rw [if_neg hjs]
        have hz : ω ^ s * (ω ^ j)⁻¹ - 1 ≠ 0 := by
          intro h
          rw [sub_eq_zero, ← div_eq_mul_inv, div_eq_one_iff_eq (pow_ne_zero _ hω0)] at h
          exact hjs (hω.pow_inj (Finset.mem_range.1 hj) hs h.symm)
        have hpow : (ω ^ s * (ω ^ j)⁻¹) ^ M = 1 := by
          rw [mul_pow, inv_pow, pow_right_comm, hω.pow_eq_one, one_pow, pow_right_comm ω j,
            hω.pow_eq_one, one_pow, inv_one, mul_one]
        exact (mul_eq_zero.1 ((mul_geom_sum _ M).trans (by rw [hpow, sub_self]))).resolve_left hz
    calc ∑ l : Fin M, ω ^ ((l : ℕ) * s) • P l
        = (M : k)⁻¹ • ∑ j ∈ range M,
            (∑ l : Fin M, ω ^ ((l : ℕ) * s) * ((ω ^ (l : ℕ))⁻¹) ^ j) • U ^ j := by
          simp only [hP, hv, smul_pow, Finset.smul_sum, smul_smul, Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
          congr 1
          ring
      _ = U ^ s := by
          rw [Finset.sum_congr rfl fun j hj => by rw [horth j hj],
            Finset.sum_eq_single s (fun j _ hj => by simp [hj]) (fun h => absurd
              (Finset.mem_range.2 hs) h), if_pos rfl, smul_smul, inv_mul_cancel₀ hM0, one_smul]
  have hsumk : ∀ s : ℕ, (U ^ s).trace = ∑ l : Fin M, (a l : k) * ω ^ ((l : ℕ) * s) := by
    intro s
    rw [pow_eq_pow_mod s hU, ← hsum (s % M) (Nat.mod_lt _ hM), Matrix.trace_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.trace_smul, ha, smul_eq_mul, mul_comm]
    congr 1
    rw [pow_mul, pow_mul, ← pow_eq_pow_mod]
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  refine ⟨a, ?_, hsumk⟩
  have h := hsumk 0
  simp only [pow_zero, Matrix.trace_one, mul_zero, mul_one] at h
  exact_mod_cast h.symm

omit [CharZero k] in
/-- An algebra automorphism of a matrix algebra over a field is conjugation by an invertible
matrix. -/
theorem exists_conj_of_algEquiv_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Matrix ι ι k ≃ₐ[k] Matrix ι ι k) :
    ∃ u v : Matrix ι ι k, u * v = 1 ∧ v * u = 1 ∧ ∀ X, f X = u * X * v := by
  let e : Matrix ι ι k ≃ₐ[k] Module.End k (ι → k) := Matrix.toLinAlgEquiv'
  obtain ⟨T, hT⟩ := ((e.symm.trans f).trans e).eq_linearEquivConjAlgEquiv
  refine ⟨e.symm T.toLinearMap, e.symm T.symm.toLinearMap, ?_, ?_, fun X => ?_⟩
  · rw [← map_mul, show (T.toLinearMap * T.symm.toLinearMap : Module.End k (ι → k)) = 1 from
      LinearMap.ext fun x => T.apply_symm_apply x, map_one]
  · rw [← map_mul, show (T.symm.toLinearMap * T.toLinearMap : Module.End k (ι → k)) = 1 from
      LinearMap.ext fun x => T.symm_apply_apply x, map_one]
  · have h := AlgEquiv.congr_fun hT (e X)
    simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
      LinearEquiv.conjAlgEquiv_apply] at h
    apply e.injective
    rw [h, map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply]
    rfl

omit [CharZero k] in
/-- The trace of `X ↦ u * X * v` on square matrices is `tr u * tr v`. -/
theorem trace_mulLeftRight {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : Matrix ι ι k) :
    LinearMap.trace k (Matrix ι ι k) (LinearMap.mulLeft k u ∘ₗ LinearMap.mulRight k v) =
      u.trace * v.trace := by
  classical
  rw [LinearMap.trace_eq_matrix_trace k (Matrix.stdBasis k ι ι)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Fintype.sum_prod_type,
    Matrix.stdBasis_eq_single, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.stdBasis, Matrix.mul_apply, Matrix.single, ite_and]

omit [CharZero k] in
/-- The trace of an endomorphism of a product of matrix algebras is the sum of the traces of its
diagonal parts. -/
theorem trace_pi_eq_sum {n : ℕ} {d : Fin n → ℕ}
    (f : (Π i, Matrix (Fin (d i)) (Fin (d i)) k) →ₗ[k] (Π i, Matrix (Fin (d i)) (Fin (d i)) k)) :
    LinearMap.trace k _ f = ∑ i, LinearMap.trace k _
      (LinearMap.proj i ∘ₗ f ∘ₗ
        LinearMap.single k (fun i => Matrix (Fin (d i)) (Fin (d i)) k) i) := by
  conv_lhs => rw [show f = ∑ i, (f ∘ₗ LinearMap.single k _ i) ∘ₗ LinearMap.proj i from
    LinearMap.ext fun x => by
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.single_apply, ← map_sum, Finset.univ_sum_single]]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm']

omit [CharZero k] in
/-- A central idempotent of a matrix algebra of positive size over a field is `0` or `1`. -/
theorem eq_zero_or_one_of_commute_idempotent {m : ℕ} {c : Matrix (Fin m) (Fin m) k}
    (hc : ∀ X, Commute c X) (h2 : c * c = c) : c = 0 ∨ c = 1 := by
  obtain ⟨r, rfl⟩ := mem_range_scalar_of_commute_single (fun i j _ => (hc _).symm)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Or.inl (Matrix.ext fun i => i.elim0)
  have hr : r * r = r := by
    have h := congrFun (congrFun h2 ⟨0, hm⟩) ⟨0, hm⟩
    simpa using h
  rcases eq_or_ne r 0 with rfl | hr0
  · exact Or.inl (map_zero _)
  · exact Or.inr (by rw [mul_right_cancel₀ hr0 (hr.trans (one_mul r).symm), map_one])

variable [IsAlgClosed k]

/-- An algebra automorphism of a matrix algebra whose `M`-th power is the identity has a trace of
the form `(∑ a l * ω ^ l) * (∑ a l * ω ^ (l * (M - 1)))` with natural numbers `a l` adding up to
the size. -/
theorem exists_nat_trace_algEquiv_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : ℕ} (hM : 0 < M) {ω : k} (hω : IsPrimitiveRoot ω M)
    (f : Matrix ι ι k ≃ₐ[k] Matrix ι ι k) (hf : ∀ X, f^[M] X = X) :
    ∃ a : Fin M → ℕ, ∑ l, a l = Fintype.card ι ∧
      LinearMap.trace k _ f.toLinearMap =
        (∑ l : Fin M, (a l : k) * ω ^ (l : ℕ)) *
          (∑ l : Fin M, (a l : k) * ω ^ ((l : ℕ) * (M - 1))) := by
  obtain ⟨u, v, huv, hvu, hconj⟩ := exists_conj_of_algEquiv_matrix f
  have hpow : ∀ j X, f^[j] X = u ^ j * X * v ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro X
      rw [Function.iterate_succ_apply', ih, hconj, pow_succ' u, pow_succ v]
      simp only [mul_assoc]
  have hinv : v ^ M * u ^ M = 1 := by
    rw [← Commute.mul_pow (by rw [Commute, SemiconjBy, hvu, huv]), hvu, one_pow]
  have hcomm : ∀ X, Commute (u ^ M) X := by
    intro X
    have h := hpow M X
    rw [hf] at h
    calc u ^ M * X = u ^ M * X * (v ^ M * u ^ M) := by rw [hinv, mul_one]
      _ = X * u ^ M := by rw [← mul_assoc, ← h]
  obtain ⟨c, hc⟩ := mem_range_scalar_of_commute_single (fun i j _ => (hcomm _).symm)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    rw [← hc, mul_zero] at hinv
    exact zero_ne_one hinv
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c hM
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hM.ne'] at hr
    exact hc0 hr.symm
  set U := r⁻¹ • u with hUdef
  have hUM : U ^ M = 1 := by
    rw [hUdef, smul_pow, ← hc, inv_pow, hr, Matrix.scalar_apply]
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [hc0]
    · simp [hij]
  obtain ⟨a, hacard, ha⟩ := exists_nat_trace_pow_of_pow_eq_one hM hω hUM
  refine ⟨a, hacard, ?_⟩
  have hV : U ^ (M - 1) = r • v := by
    have h1 : U ^ (M - 1) * U = 1 := by rw [← pow_succ, Nat.sub_add_cancel hM, hUM]
    calc U ^ (M - 1) = U ^ (M - 1) * (U * (r • v)) := by
          rw [hUdef, smul_mul_smul_comm, inv_mul_cancel₀ hr0, one_smul, huv, mul_one]
      _ = r • v := by rw [← mul_assoc, h1, one_mul]
  have hT : f.toLinearMap = LinearMap.mulLeft k u ∘ₗ LinearMap.mulRight k v :=
    LinearMap.ext fun X => by simp [hconj, mul_assoc]
  have h1 := ha 1
  have h2 := ha (M - 1)
  simp only [pow_one, mul_one] at h1
  rw [hV, Matrix.trace_smul] at h2
  rw [hUdef, Matrix.trace_smul] at h1
  rw [hT, trace_mulLeftRight, ← h1, ← h2, smul_eq_mul, smul_eq_mul]
  field_simp

/-- The trace of an automorphism `θ` of finite order of a product of matrix algebras that fixes a
character is not zero. -/
theorem trace_algEquiv_pi_ne_zero {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    (θ : (Π i, Matrix (Fin (d i)) (Fin (d i)) k) ≃ₐ[k] (Π i, Matrix (Fin (d i)) (Fin (d i)) k))
    {M : ℕ} (hM : 0 < M) (hθ : ∀ x, θ^[M] x = x)
    (ε : (Π i, Matrix (Fin (d i)) (Fin (d i)) k) →ₐ[k] k) (hε : ∀ x, ε (θ x) = ε x) :
    LinearMap.trace k _ θ.toLinearMap ≠ 0 := by
  classical
  let A : Fin n → Type _ := fun i => Matrix (Fin (d i)) (Fin (d i)) k
  have : NeZero (M : k) := ⟨Nat.cast_ne_zero.2 hM.ne'⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k M
  set e : Fin n → (Π i, A i) := fun i => Pi.single i 1 with he
  have he_mul : ∀ i (x : Π i, A i), x * e i = Pi.single i (x i) := fun i x => by
    funext j
    rcases eq_or_ne j i with rfl | hji <;> simp [e, *]
  have he_mul' : ∀ i (x : Π i, A i), e i * x = Pi.single i (x i) := fun i x => by
    funext j
    rcases eq_or_ne j i with rfl | hji <;> simp [e, *]
  have hcen : ∀ i x, Commute (θ (e i)) x := fun i x => by
    obtain ⟨y, rfl⟩ := θ.surjective x
    exact Commute.map ((he_mul' i y).trans (he_mul i y).symm) θ
  have h01 : ∀ i, θ (e i) i = 0 ∨ θ (e i) i = 1 := by
    intro i
    refine eq_zero_or_one_of_commute_idempotent (fun X => ?_) ?_
    · have h := congrFun (hcen i (Pi.single i X)).eq i
      exact (by simpa using h : θ (e i) i * X = X * θ (e i) i)
    · rw [← Pi.mul_apply, ← map_mul, he_mul i (e i)]
      simp [he]
  set T : (i : Fin n) → A i →ₗ[k] A i := fun i =>
    LinearMap.proj i ∘ₗ θ.toLinearMap ∘ₗ LinearMap.single k A i with hT
  have hT_apply : ∀ i X, T i X = θ (Pi.single i X) i := fun i X => rfl
  have hfix : ∀ i, θ (e i) i = 1 → θ (e i) = e i := by
    intro i hi
    have h0 : e i * θ (e i) = e i := by rw [he_mul' i, hi]
    have hstep : ∀ j, θ^[j] (e i) * θ^[j + 1] (e i) = θ^[j] (e i) := by
      intro j
      induction j with
      | zero => exact h0
      | succ j ih => simp only [Function.iterate_succ_apply'] at ih ⊢; rw [← map_mul, ih]
    have h1 : ∀ j, θ (e i) * θ^[j + 1] (e i) = θ (e i) := by
      intro j
      induction j with
      | zero =>
        change θ (e i) * θ (e i) = θ (e i)
        rw [← map_mul, he_mul' i]
        simp [he]
      | succ j ih => rw [← ih, mul_assoc, hstep (j + 1), ih]
    have h2 := h1 (M - 1)
    rw [Nat.sub_add_cancel hM, hθ, (hcen i (e i)).eq, h0] at h2
    exact h2.symm
  have hblock : ∀ i, ∃ a : Fin M → ℕ,
      LinearMap.trace k _ (T i) = (∑ l : Fin M, (a l : k) * ω ^ (l : ℕ)) *
          (∑ l : Fin M, (a l : k) * ω ^ ((l : ℕ) * (M - 1))) ∧
      (θ (e i) i = 1 → ∑ l, a l = d i) := by
    intro i
    have hsingle : ∀ X : A i, θ (Pi.single i X) = θ (Pi.single i X) * θ (e i) := fun X => by
      rw [← map_mul, he_mul i]
      simp
    rcases h01 i with h | h
    · refine ⟨fun _ => 0, ?_, fun h' => absurd (h.symm.trans h') zero_ne_one⟩
      have hT0 : T i = 0 := LinearMap.ext fun X => by
        rw [hT_apply, hsingle, Pi.mul_apply, h, mul_zero]
        rfl
      rw [hT0]
      simp
    · have hsupp : ∀ X : A i, θ (Pi.single i X) = Pi.single i (T i X) := fun X => by
        rw [hsingle, hfix i h, he_mul i, hT_apply]
      let f : A i →ₐ[k] A i := AlgHom.ofLinearMap (T i) h (fun X Y => by
        rw [hT_apply, hT_apply, hT_apply, Pi.single_mul, map_mul, Pi.mul_apply])
      have hiter : ∀ j (X : A i), θ^[j] (Pi.single i X) = Pi.single i ((⇑f)^[j] X) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          intro X
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hsupp]
          rfl
      have hfM : ∀ X, (⇑f)^[M] X = X := fun X =>
        Pi.single_injective (M := A) i ((hiter M X).symm.trans (hθ _))
      have hsucc : ∀ X, f ((⇑f)^[M - 1] X) = X := fun X => by
        rw [← Function.iterate_succ_apply' f, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hM.ne'), hfM]
      have hsucc' : ∀ X, (⇑f)^[M - 1] (f X) = X := fun X => by
        rw [← Function.iterate_succ_apply f, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hM.ne'), hfM]
      let fe : A i ≃ₐ[k] A i := AlgEquiv.ofBijective f
        ⟨Function.LeftInverse.injective hsucc', Function.RightInverse.surjective hsucc⟩
      have : Nonempty (Fin (d i)) := ⟨0⟩
      obtain ⟨a, hsum, ha⟩ := exists_nat_trace_algEquiv_matrix hM hω fe hfM
      exact ⟨a, ha, fun _ => by simpa using hsum⟩
  choose a ha hsum using hblock
  intro h0
  let Q : ℚ[X] := ∑ i, (∑ l : Fin M, (a i l : ℚ[X]) * X ^ (l : ℕ)) *
    (∑ l : Fin M, (a i l : ℚ[X]) * X ^ ((l : ℕ) * (M - 1)))
  have hQω : aeval ω Q = 0 := by
    rw [← h0, trace_pi_eq_sum]
    simp only [Q, map_sum, map_mul, map_pow, aeval_X, map_natCast]
    exact Finset.sum_congr rfl fun i _ => (ha i).symm
  set η : ℂ := Complex.exp (2 * Real.pi * Complex.I / M) with hη
  have hηp : IsPrimitiveRoot η M := Complex.isPrimitiveRoot_exp _ hM.ne'
  have hQη := aeval_eq_zero_of_isPrimitiveRoot hM hω hηp hQω
  have hηinv : η ^ (M - 1) = conj η := by
    rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hηp.pow_eq_one hM.ne')]
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hM, hηp.pow_eq_one])
  set z : Fin n → ℂ := fun i => ∑ l : Fin M, (a i l : ℂ) * η ^ (l : ℕ) with hz
  have hQz : aeval η Q = ∑ i, (Complex.normSq (z i) : ℂ) := by
    simp only [Q, map_sum, map_mul, map_pow, aeval_X, map_natCast, hz]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.mul_conj]
    congr 1
    simp only [map_sum, map_mul, map_pow, map_natCast]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_comm (l : ℕ), pow_mul, hηinv]
  rw [hQz, ← Complex.ofReal_sum, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)] at hQη
  -- the block of the character
  obtain ⟨i₀, hi₀⟩ : ∃ i, ε (e i) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have h := map_one ε
    rw [← Finset.univ_sum_single (1 : Π i, A i), map_sum,
      Finset.sum_eq_zero (fun i _ => by simpa [he] using hcon i)] at h
    exact zero_ne_one h
  have hi₀1 : ε (e i₀) = 1 := by
    refine mul_right_cancel₀ hi₀ ?_
    rw [one_mul, ← map_mul, he_mul i₀]
    simp [he]
  have hθi₀ : θ (e i₀) i₀ = 1 := (h01 i₀).resolve_left fun h => by
    have h' := map_mul ε (θ (e i₀)) (e i₀)
    rw [he_mul i₀, h, Pi.single_zero, map_zero, hε, hi₀1, mul_one] at h'
    exact zero_ne_one h'
  have hd : d i₀ = 1 := by
    let g : A i₀ →ₐ[k] k := AlgHom.ofLinearMap (ε.toLinearMap ∘ₗ LinearMap.single k A i₀) hi₀1
      (fun X Y => by simp [← map_mul, ← Pi.single_mul])
    have : Nonempty (Fin (d i₀)) := ⟨0⟩
    have hg : Function.Injective g.toLinearMap := g.toRingHom.injective
    have h1 := LinearMap.finrank_le_finrank_of_injective hg
    rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one] at h1
    exact le_antisymm (by nlinarith [Nat.le_mul_self (d i₀)]) (NeZero.pos (d i₀))
  obtain ⟨l₀, hl₀⟩ : ∃ l, a i₀ l ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have h := hsum i₀ hθi₀
    rw [Finset.sum_eq_zero fun l _ => hcon l, hd] at h
    exact zero_ne_one h
  have hz0 : z i₀ = η ^ (l₀ : ℕ) := by
    have h := hsum i₀ hθi₀
    rw [hd, ← Finset.add_sum_erase _ _ (Finset.mem_univ l₀)] at h
    have h1 : a i₀ l₀ = 1 := by omega
    rw [hz]
    refine (Finset.sum_eq_single l₀ (fun l _ hl => ?_)
      (fun h => absurd (Finset.mem_univ _) h)).trans (by rw [h1, Nat.cast_one, one_mul])
    have h2 : a i₀ l ≤ ∑ l ∈ Finset.univ.erase l₀, a i₀ l :=
      Finset.single_le_sum (f := a i₀) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩)
    rw [show a i₀ l = 0 by omega, Nat.cast_zero, zero_mul]
  have := hQη i₀ (Finset.mem_univ _)
  rw [hz0, Complex.normSq_eq_zero] at this
  exact pow_ne_zero _ (hηp.ne_zero hM.ne') this

/-- **Trace of an automorphism of finite order.** An automorphism `θ` of finite order of a
finite-dimensional semisimple algebra over an algebraically closed field of characteristic zero
has non-zero trace, if it fixes some character of the algebra. -/
theorem trace_algEquiv_ne_zero {A : Type*} [Ring A] [Algebra k A] [FiniteDimensional k A]
    [IsSemisimpleRing A] (θ : A ≃ₐ[k] A) {M : ℕ} (hM : 0 < M) (hθ : ∀ x, θ^[M] x = x)
    (ε : A →ₐ[k] k) (hε : ∀ x, ε (θ x) = ε x) : LinearMap.trace k A θ.toLinearMap ≠ 0 := by
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k A
  let θ' := (e.symm.trans θ).trans e
  have hiter : ∀ j x, θ'^[j] x = e (θ^[j] (e.symm x)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [θ']
  have h := trace_algEquiv_pi_ne_zero θ' hM (fun x => by rw [hiter, hθ, e.apply_symm_apply])
    (ε.comp e.symm.toAlgHom) (fun x => by simp [θ', hε])
  rw [← LinearMap.trace_conj' θ.toLinearMap e.toLinearEquiv]
  exact h

end Hopf
