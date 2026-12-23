import Canon.Lemmas.KashiwaraVergne.TanExp
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# Tangential automorphisms conjugate the generators

For a tuple `a = (a_1, …, a_n)` of series and `u` its tangential derivation, `u x_k = [x_k, a_k]`,
the automorphism `exp u` sends the generator `x_k` to a conjugate `G⁻¹ x_k G` of itself, as soon
as `a_k` has no constant term (`KV.exists_tanExp_gen_eq_conj`).

The conjugating series is `G = ∑ m, L ^ m 1 / m!` for the operator `L f = u f + a_k f`. This
operator satisfies `L (g f) = (L g) f + g (u f)` and commutes with the left multiplication by
`x_k`, so that `exp L (g f) = exp L (g) · exp u (f)` and `exp L (x_k f) = x_k · exp L (f)`; for
`g = f = 1` the two descriptions of `exp L (x_k)` give `G · exp u (x_k) = x_k · G`.
-/

open GradedCompletion (degreeGE component)
open FreeAlgebra (gradedPart)

namespace KV

open TensorProduct in
/-- The Leibniz rule for the powers of an operator `L` of an algebra that satisfies
`L (x * y) = x * D y + L x * y` for a second operator `D`:
`L ^ k (x * y) = ∑ m ≤ k, (k choose m) • (L ^ m x * D ^ (k - m) y)`. -/
theorem pow_apply_mul_of_twisted_leibniz {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (L D : B →ₗ[R] B) (hL : ∀ x y, L (x * y) = x * D y + L x * y) (k : ℕ) (x y : B) :
    (L ^ k) (x * y) =
      ∑ m ∈ Finset.range (k + 1), k.choose m • ((L ^ m) x * (D ^ (k - m)) y) := by
  let DL : Module.End R (B ⊗[R] B) := L.rTensor B
  let DR : Module.End R (B ⊗[R] B) := D.lTensor B
  have h_comm : Commute DL DR := by ext; simp [DL, DR]
  set μ : B ⊗[R] B →ₗ[R] B := LinearMap.mul' R B with hμ
  have h1 : L ∘ₗ μ = μ ∘ₗ (DL + DR) := by
    ext a b
    simp [DL, DR, hμ, hL, add_comm]
  have h2 : (L ^ k) ∘ₗ μ = μ ∘ₗ (DL + DR) ^ k :=
    Module.End.commute_pow_left_of_commute h1 k
  have h3 := LinearMap.congr_fun h2 (x ⊗ₜ[R] y)
  simp only [LinearMap.comp_apply, hμ, LinearMap.mul'_apply] at h3
  rw [h3, h_comm.add_pow, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h4 : DL ^ m = (L ^ m).rTensor B := LinearMap.rTensor_pow (M := B) L m
  have h5 : DR ^ (k - m) = (D ^ (k - m)).lTensor B := LinearMap.lTensor_pow (M := B) D (k - m)
  rw [h4, h5, Module.End.mul_apply, Module.End.mul_apply, Module.End.natCast_apply, map_nsmul,
    map_nsmul, map_nsmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply]

variable {K : Type*} [Field K] {n : ℕ}

open Ass

/-- The operator `f ↦ u f + a_k f` attached to a tuple `a` and a place `k`, where `u` is the
tangential derivation of the tuple. -/
noncomputable def conjOp (a : Fin n → Ass K (Fin n)) (k : Fin n) :
    Module.End K (Ass K (Fin n)) :=
  tupleDer a + LinearMap.mulLeft K (a k)

/-- `L (g f) = g (u f) + (L g) f` for the operator `L = u + a_k ·`. -/
theorem conjOp_mul (a : Fin n → Ass K (Fin n)) (k : Fin n) (g f : Ass K (Fin n)) :
    conjOp a k (g * f) = g * tupleDer a f + conjOp a k g * f := by
  simp only [conjOp, LinearMap.add_apply, LinearMap.mulLeft_apply, tupleDer_mul, add_mul,
    mul_assoc]
  abel

/-- The operator `L = u + a_k ·` commutes with the left multiplication by `x_k`. -/
theorem conjOp_gen_mul (a : Fin n → Ass K (Fin n)) (k : Fin n) (f : Ass K (Fin n)) :
    conjOp a k (gen k * f) = gen k * conjOp a k f := by
  simp only [conjOp, LinearMap.add_apply, LinearMap.mulLeft_apply, tupleDer_mul, tupleDer_gen,
    sub_mul, mul_add, mul_assoc]
  abel

/-- The powers of `L = u + a_k ·` commute with the left multiplication by `x_k`. -/
theorem conjOp_pow_gen_mul (a : Fin n → Ass K (Fin n)) (k : Fin n) (m : ℕ) (f : Ass K (Fin n)) :
    (conjOp a k ^ m) (gen k * f) = gen k * (conjOp a k ^ m) f := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, conjOp_gen_mul, Module.End.mul_apply]

/-- When `a_k` has no constant term, `L = u + a_k ·` raises starting degrees by one. -/
theorem conjOp_mem_degreeGE_succ (a : Fin n → Ass K (Fin n)) {k : Fin n}
    (hk : coeff [] (a k) = 0) {f : Ass K (Fin n)} {m : ℕ}
    (hf : f ∈ degreeGE (gradedPart K (Fin n)) m) :
    conjOp a k f ∈ degreeGE (gradedPart K (Fin n)) (m + 1) := by
  have h1 : a k ∈ degreeGE (gradedPart K (Fin n)) 1 := by
    rw [mem_degreeGE_iff_coeff]
    intro w hw
    have : w = [] := List.length_eq_zero_iff.mp (by omega)
    rw [this, hk]
  have h2 := mul_mem_degreeGE h1 hf
  rw [add_comm] at h2
  exact Submodule.add_mem _ (tupleDer_mem_degreeGE_succ a hf) h2

/-- When `a_k` has no constant term, the `j`-th power of `L = u + a_k ·` raises starting
degrees by `j`. -/
theorem conjOp_pow_mem_degreeGE (a : Fin n → Ass K (Fin n)) {k : Fin n}
    (hk : coeff [] (a k) = 0) (j : ℕ) {f : Ass K (Fin n)} {m : ℕ}
    (hf : f ∈ degreeGE (gradedPart K (Fin n)) m) :
    (conjOp a k ^ j) f ∈ degreeGE (gradedPart K (Fin n)) (m + j) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact conjOp_mem_degreeGE_succ a hk ih

/-- The series `exp L (f) = ∑ m, L ^ m f / m!` for the operator `L = u + a_k ·`. -/
noncomputable def conjExp (a : Fin n → Ass K (Fin n)) (k : Fin n) (f : Ass K (Fin n)) :
    Ass K (Fin n) :=
  Ass.sum fun m => (m.factorial : K)⁻¹ • (conjOp a k ^ m) f

/-- Up to terms of degree at least `N`, `exp L (f)` is the sum of the `L ^ m f / m!` with
`m < N`. -/
theorem conjExp_sub_sum_mem_degreeGE (a : Fin n → Ass K (Fin n)) {k : Fin n}
    (hk : coeff [] (a k) = 0) (f : Ass K (Fin n)) (N : ℕ) :
    conjExp a k f - ∑ m ∈ Finset.range N, (m.factorial : K)⁻¹ • (conjOp a k ^ m) f ∈
      degreeGE (gradedPart K (Fin n)) N := by
  refine sum_sub_partial_mem_degreeGE (fun m => ?_) N
  refine Submodule.smul_mem _ _ ?_
  have h0 : f ∈ degreeGE (gradedPart K (Fin n)) 0 := by
    rw [mem_degreeGE_iff]; intro d hd; omega
  simpa using conjOp_pow_mem_degreeGE a hk m h0

/-- `exp L (g f) = exp L (g) · exp u (f)` for the operator `L = u + a_k ·`. -/
theorem conjExp_mul [CharZero K] (a : Fin n → Ass K (Fin n)) {k : Fin n}
    (hk : coeff [] (a k) = 0) (g f : Ass K (Fin n)) :
    conjExp a k (g * f) = conjExp a k g * tanExp a f := by
  apply eq_of_forall_sub_mem_degreeGE
  intro N
  have h0 : ∀ h : Ass K (Fin n), h ∈ degreeGE (gradedPart K (Fin n)) 0 := fun h => by
    rw [mem_degreeGE_iff]; intro d hd; omega
  let F : ℕ → ℕ → Ass K (Fin n) := fun i j =>
    ((i.factorial : K)⁻¹ * (j.factorial : K)⁻¹) • ((conjOp a k ^ i) g * (tupleDer a ^ j) f)
  have hF : ∀ i j, N ≤ i + j → F i j ∈ degreeGE (gradedPart K (Fin n)) N := by
    intro i j hij
    refine Submodule.smul_mem _ _ (Ass.degreeGE_antitone hij ?_)
    have h := Ass.mul_mem_degreeGE (conjOp_pow_mem_degreeGE a hk i (h0 g))
      (tupleDer_pow_mem_degreeGE a j (h0 f))
    simpa using h
  have h1 := conjExp_sub_sum_mem_degreeGE a hk (g * f) N
  have h4 := mul_sub_mul_mem_degreeGE (conjExp_sub_sum_mem_degreeGE a hk g N)
    (tanExp_sub_sum_mem_degreeGE a f N)
  have h5 : ∑ m ∈ Finset.range N, (m.factorial : K)⁻¹ • (conjOp a k ^ m) (g * f) =
      ∑ m ∈ Finset.range N, ∑ i ∈ Finset.range (m + 1), F i (m - i) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pow_apply_mul_of_twisted_leibniz (conjOp a k) (tupleDer a) (conjOp_mul a k) m g f,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul,
      inv_factorial_mul_choose_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  have h6 : (∑ m ∈ Finset.range N, (m.factorial : K)⁻¹ • (conjOp a k ^ m) g) *
      ∑ m ∈ Finset.range N, (m.factorial : K)⁻¹ • (tupleDer a ^ m) f =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, F i j := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm]
  have h7 := sum_range_sum_range_sub_sum_diag_mem (degreeGE (gradedPart K (Fin n)) N) F N hF
  rw [h5] at h1
  rw [h6] at h4
  have h8 := Submodule.sub_mem _ (Submodule.sub_mem _ h1 h4) h7
  have e : conjExp a k (g * f) - conjExp a k g * tanExp a f =
      conjExp a k (g * f) - ∑ m ∈ Finset.range N, ∑ i ∈ Finset.range (m + 1), F i (m - i) -
        (conjExp a k g * tanExp a f - ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, F i j) -
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, F i j -
          ∑ m ∈ Finset.range N, ∑ i ∈ Finset.range (m + 1), F i (m - i)) := by
    abel
  rw [e]
  exact h8

/-- `exp L (x_k f) = x_k · exp L (f)` for the operator `L = u + a_k ·`. -/
theorem conjExp_gen_mul (a : Fin n → Ass K (Fin n)) {k : Fin n} (hk : coeff [] (a k) = 0)
    (f : Ass K (Fin n)) : conjExp a k (gen k * f) = gen k * conjExp a k f := by
  apply eq_of_forall_sub_mem_degreeGE
  intro N
  have h1 := conjExp_sub_sum_mem_degreeGE a hk (gen k * f) N
  have h2 := mul_mem_degreeGE_right (gen k) (conjExp_sub_sum_mem_degreeGE a hk f N)
  have e : conjExp a k (gen k * f) - gen k * conjExp a k f =
      conjExp a k (gen k * f) -
          ∑ m ∈ Finset.range N, (m.factorial : K)⁻¹ • (conjOp a k ^ m) (gen k * f) -
        gen k * (conjExp a k f -
          ∑ m ∈ Finset.range N, (m.factorial : K)⁻¹ • (conjOp a k ^ m) f) := by
    rw [mul_sub, Finset.mul_sum]
    simp only [conjOp_pow_gen_mul, mul_smul_comm]
    abel
  rw [e]
  exact Submodule.sub_mem _ h1 h2

/-- The constant term of `exp L (1)` is `1`. -/
theorem coeff_nil_conjExp_one (a : Fin n → Ass K (Fin n)) {k : Fin n}
    (hk : coeff [] (a k) = 0) : coeff [] (conjExp a k 1) = 1 := by
  have h := conjExp_sub_sum_mem_degreeGE a hk 1 1
  rw [mem_degreeGE_iff_coeff] at h
  have h1 := h [] (by simp)
  rw [map_sub, sub_eq_zero] at h1
  rw [h1]
  simp [coeff_one]

/-- **A tangential automorphism sends each generator to a conjugate of itself**: for a tuple
`a` whose member `a_k` has no constant term there is an invertible series `G` with
`exp u (x_k) = G⁻¹ x_k G`, where `u` is the tangential derivation of `a`. -/
theorem exists_tanExp_gen_eq_conj [CharZero K] (a : Fin n → Ass K (Fin n)) {k : Fin n}
    (hk : coeff [] (a k) = 0) :
    ∃ G G' : Ass K (Fin n), G' * G = 1 ∧ G * G' = 1 ∧ tanExp a (gen k) = G' * gen k * G := by
  have hu : IsUnit (conjExp a k 1) := by
    apply GradedCompletion.isUnit_of_component_zero_eq_one
    have h1 : coeff [] (conjExp a k 1 - 1) = 0 := by
      rw [map_sub, coeff_nil_conjExp_one a hk, coeff_one, if_pos rfl, sub_self]
    have h2 := Ass.component_zero_eq_zero_iff.mpr h1
    rw [map_sub, GradedCompletion.component_zero_one, sub_eq_zero] at h2
    exact h2
  obtain ⟨U, hU⟩ := hu
  refine ⟨conjExp a k 1, (U⁻¹ : (Ass K (Fin n))ˣ), ?_, ?_, ?_⟩
  · rw [← hU]; exact U.inv_mul
  · rw [← hU]; exact U.mul_inv
  · have h1 := conjExp_mul a hk 1 (gen k)
    have h2 := conjExp_gen_mul a hk 1
    rw [one_mul] at h1
    rw [mul_one] at h2
    have h3 : conjExp a k 1 * tanExp a (gen k) = gen k * conjExp a k 1 := by rw [← h1, h2]
    calc tanExp a (gen k) = ((U⁻¹ : (Ass K (Fin n))ˣ) : Ass K (Fin n)) *
          (conjExp a k 1 * tanExp a (gen k)) := by
          rw [← mul_assoc, ← hU, U.inv_mul, one_mul]
      _ = ((U⁻¹ : (Ass K (Fin n))ˣ) : Ass K (Fin n)) * gen k * conjExp a k 1 := by
          rw [h3, mul_assoc]

end KV
