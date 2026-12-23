import Canon.Lemmas.FurtherNotions.RMatrixBraiding.Series
import Canon.Lemmas.QuantumGroup.PBW.Lowering
import Canon.Lemmas.QuantumGroup.QuasiRFamily.FiniteType
import Canon.Lemmas.QuantumGroup.RMatrix.RankOne
import Canon.Lemmas.QuantumGroup.SmallFrobenius.InverseParameter
import Canon.Lemmas.TensorCat.HomTensor

/-!
# The root part of the universal R-matrix

Let `U = U_q(𝔤)` be the quantum group of the root lattice of a Cartan datum of finite type, `q` not
a root of unity, with the coproduct `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`.
The universal R-matrix is `R₀ Θ`, where `R₀` acts on weight vectors and `Θ = ∑ Θ_ν` is the formal
sum over the root lattice with `Θ_ν` in `U⁺_ν ⊗ U⁻_ν`, `Θ_0 = 1 ⊗ 1` and `Θ Δ(u) = Δ̄(u) Θ`, where
`Δ̄` is `Δ` with every `K_i` replaced by its inverse.

## Main definitions

* `FurtherNotions.RMatrixOperator.rootPart q C ν`: the component `Θ_ν`.

## Main results

* `FurtherNotions.RMatrixOperator.rootPart_zero`, `rootPart_mem_span`, `rootPart_E`, `rootPart_F`: the
  properties above.
* `FurtherNotions.RMatrixOperator.rootPart_single`: the component of degree `n α_i` is the term
  `q_i ^ (n (n - 1) / 2) (q_i - q_i⁻¹) ^ n / [n]_{q_i}! E_i ^ n ⊗ F_i ^ n` of the R-matrix of
  quantum `sl₂`.
-/

open scoped TensorProduct

noncomputable section

namespace FurtherNotions.RMatrixOperator

open Crystal (thetaCoeff)
open QuantumGroup

/-- The coefficient `v ^ (n (n - 1) / 2) (v - v⁻¹) ^ n / [n]_v!` of `E ^ n ⊗ F ^ n` in degree `n` is
the one in degree `n + 1` times `(v - v⁻¹)⁻¹ (1 + v⁻² + ⋯ + v ^ (-2 n))`. -/
theorem thetaCoeff_eq_mul_sum {k : Type*} [Field k] {v : kˣ} (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
    (n : ℕ) :
    thetaCoeff v n = thetaCoeff v (n + 1) * (((v : k) - ((v⁻¹ : kˣ) : k))⁻¹ *
      ∑ l ∈ Finset.range (n + 1), (((v⁻¹ : kˣ) : k) ^ 2) ^ l) := by
  have hsum : ∑ l ∈ Finset.range (n + 1), (((v⁻¹ : kˣ) : k) ^ 2) ^ l =
      ((v⁻¹ : kˣ) : k) ^ n * qInt v ((n : ℤ) + 1) := by
    have h := qInt_natCast v (n + 1)
    rw [Nat.cast_succ] at h
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← pow_mul, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      Units.val_inj, ← zpow_natCast, ← zpow_natCast, inv_zpow', inv_zpow', ← zpow_add]
    congr 1
    push_cast
    ring
  have hvn : ((v⁻¹ : kˣ) : k) ^ n * (v : k) ^ n = 1 := by
    rw [← mul_pow, Units.inv_mul, one_pow]
  rw [hsum, mul_left_comm _ (((v⁻¹ : kˣ) : k) ^ n), mul_left_comm,
    RMatrixBraiding.thetaCoeff_succ_mul hv, ← mul_assoc, hvn, one_mul]

section family

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I)

/-- The algebra map `U_(q⁻¹) ⊗ U_(q⁻¹) → U_q ⊗ U_q` that fixes the `E_i` and `F_i`, inverts the
`K_μ` and exchanges the two factors. -/
def flipInv : Uq k q⁻¹ (RootDatum.rootLattice C) ⊗[k] Uq k q⁻¹ (RootDatum.rootLattice C) →ₐ[k]
    Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C) :=
  (Algebra.TensorProduct.comm k (Uq k q (RootDatum.rootLattice C))
      (Uq k q (RootDatum.rootLattice C))).toAlgHom.comp
    (Algebra.TensorProduct.map (Uq.invParameterHom k q (RootDatum.rootLattice C))
      (Uq.invParameterHom k q (RootDatum.rootLattice C)))

/-- The component `Θ_ν` in `U⁺_ν ⊗ U⁻_ν` of the root part of the universal R-matrix: it is the
component of the quasi-R-matrix in `U⁻_ν ⊗ U⁺_ν` at the parameter `q⁻¹` with the factors
exchanged. -/
def rootPart (ν : I →₀ ℤ) :
    Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C) :=
  flipInv q C (Uq.quasiFamily q⁻¹ C ν)

variable {q C}

omit [DecidableEq I] in
/-- The value on a pure tensor. -/
theorem flipInv_tmul (x y : Uq k q⁻¹ (RootDatum.rootLattice C)) :
    flipInv q C (x ⊗ₜ[k] y) = Uq.invParameterHom k q _ y ⊗ₜ[k] Uq.invParameterHom k q _ x := rfl

omit [DecidableEq I] in
/-- The map `U_(q⁻¹) → U_q` carries the monomials in the `E_i` to the monomials in the `E_i`. -/
theorem invParameterHom_mem_monomialSpan_E {ν : I →₀ ℤ} {x : Uq k q⁻¹ (RootDatum.rootLattice C)}
    (hx : x ∈ Uq.monomialSpan k q⁻¹ C (Uq.E k q⁻¹ _) ν) :
    Uq.invParameterHom k q _ x ∈ Uq.monomialSpan k q C (Uq.E k q _) ν := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    refine Submodule.subset_span ⟨l, hl, ?_⟩
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => Uq.invParameterHom_E k q _ i)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

omit [DecidableEq I] in
/-- The map `U_(q⁻¹) → U_q` carries the monomials in the `F_i` to the monomials in the `F_i`. -/
theorem invParameterHom_mem_monomialSpan_F {ν : I →₀ ℤ} {x : Uq k q⁻¹ (RootDatum.rootLattice C)}
    (hx : x ∈ Uq.monomialSpan k q⁻¹ C (Uq.F k q⁻¹ _) ν) :
    Uq.invParameterHom k q _ x ∈ Uq.monomialSpan k q C (Uq.F k q _) ν := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    refine Submodule.subset_span ⟨l, hl, ?_⟩
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => Uq.invParameterHom_F k q _ i)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

variable [Fintype I]

/-- `q⁻¹` is not a root of unity if `q` is not one. -/
theorem inv_pow_ne_one (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) : ∀ n : ℕ, n ≠ 0 → q⁻¹ ^ n ≠ 1 :=
  fun n hn h => hq n hn (by rwa [inv_pow, inv_eq_one] at h)

section

variable (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
include hC hq

/-- `Θ_0 = 1 ⊗ 1`. -/
theorem rootPart_zero : rootPart q C 0 = 1 := by
  rw [rootPart, (Uq.isQuasiRMatrix_quasiFamily hC (inv_pow_ne_one hq)).zero, map_one]

/-- `Θ_ν` lies in `U⁺_ν ⊗ U⁻_ν`. -/
theorem rootPart_mem_span (ν : I →₀ ℤ) :
    rootPart q C ν ∈ Submodule.span k {t | ∃ x ∈ Uq.monomialSpan k q C (Uq.E k q _) ν,
      ∃ y ∈ Uq.monomialSpan k q C (Uq.F k q _) ν, t = x ⊗ₜ[k] y} := by
  have h := (Uq.isQuasiRMatrix_quasiFamily hC (inv_pow_ne_one hq)).mem_span ν
  rw [rootPart]
  generalize Uq.quasiFamily q⁻¹ C ν = t at h ⊢
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hx
    exact Submodule.subset_span ⟨_, invParameterHom_mem_monomialSpan_E hy, _,
      invParameterHom_mem_monomialSpan_F hx, flipInv_tmul x y⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- The components outside the positive cone vanish. -/
theorem rootPart_eq_zero {ν : I →₀ ℤ} (hν : ¬ 0 ≤ ν) : rootPart q C ν = 0 := by
  rw [rootPart, (Uq.isQuasiRMatrix_quasiFamily hC (inv_pow_ne_one hq)).eq_zero hν, map_zero]

/-- `Δ̄(E_i) Θ = Θ Δ(E_i)`, in degree `ν`. -/
theorem rootPart_E (ν : I →₀ ℤ) (i : I) :
    (1 ⊗ₜ[k] Uq.E k q _ i) * rootPart q C ν +
        (Uq.E k q _ i ⊗ₜ[k] Uq.K k q _ (-(RootDatum.rootLattice C).root i)) *
          rootPart q C (ν - (RootDatum.rootLattice C).root i) =
      rootPart q C ν * (1 ⊗ₜ[k] Uq.E k q _ i) +
        rootPart q C (ν - (RootDatum.rootLattice C).root i) *
          (Uq.E k q _ i ⊗ₜ[k] Uq.K k q _ ((RootDatum.rootLattice C).root i)) := by
  have h := congrArg (flipInv q C)
    ((Uq.isQuasiRMatrix_quasiFamily hC (inv_pow_ne_one hq)).comul_E_mul ν i)
  simp only [map_add, map_mul, flipInv_tmul, Uq.invParameterHom_E, Uq.invParameterHom_K, map_one,
    neg_neg] at h
  exact h

/-- `Δ̄(F_i) Θ = Θ Δ(F_i)`, in degree `ν`. -/
theorem rootPart_F (ν : I →₀ ℤ) (i : I) :
    (Uq.F k q _ i ⊗ₜ[k] 1) * rootPart q C ν +
        (Uq.K k q _ ((RootDatum.rootLattice C).root i) ⊗ₜ[k] Uq.F k q _ i) *
          rootPart q C (ν - (RootDatum.rootLattice C).root i) =
      rootPart q C ν * (Uq.F k q _ i ⊗ₜ[k] 1) +
        rootPart q C (ν - (RootDatum.rootLattice C).root i) *
          (Uq.K k q _ (-(RootDatum.rootLattice C).root i) ⊗ₜ[k] Uq.F k q _ i) := by
  have h := congrArg (flipInv q C)
    ((Uq.isQuasiRMatrix_quasiFamily hC (inv_pow_ne_one hq)).comul_F_mul ν i)
  simp only [map_add, map_mul, flipInv_tmul, Uq.invParameterHom_F, Uq.invParameterHom_K, map_one,
    neg_neg] at h
  exact h

/-- The components commute with `K_μ ⊗ K_μ`. -/
theorem rootPart_K (μ ν : I →₀ ℤ) :
    (Uq.K k q _ μ ⊗ₜ[k] Uq.K k q _ μ) * rootPart q C ν =
      rootPart q C ν * (Uq.K k q _ μ ⊗ₜ[k] Uq.K k q _ μ) := by
  have h := congrArg (flipInv q C)
    ((Uq.isQuasiRMatrix_quasiFamily hC (inv_pow_ne_one hq)).K_tmul_K_mul (-μ) ν)
  simp only [map_mul, flipInv_tmul, Uq.invParameterHom_K, neg_neg] at h
  exact h

omit [Fintype I] hC hq in
/-- A word of degree `n α_i` is the word `i ⋯ i` of length `n`. -/
theorem eq_replicate_of_sum_map_root {l : List I} {i : I} {n : ℕ}
    (h : (l.map (RootDatum.rootLattice C).root).sum = Finsupp.single i (n : ℤ)) :
    l = List.replicate n i := by
  have hc : ∀ j, (l.count j : ℤ) = Finsupp.single i (n : ℤ) j := fun j => by
    rw [← h, ← Uq.multisetRoot_coe, Uq.multisetRoot_apply, Multiset.coe_count]
  refine List.perm_replicate.1 (List.perm_iff_count.2 fun j => ?_)
  have h1 := hc j
  rw [List.count_replicate]
  by_cases hj : i = j
  · subst hj
    rw [Finsupp.single_eq_same] at h1
    simpa using (by exact_mod_cast h1 : l.count i = n)
  · rw [Finsupp.single_eq_of_ne' hj] at h1
    simpa [hj] using (by exact_mod_cast h1 : l.count j = 0)

omit [Fintype I] hC hq in
/-- The monomials of degree `n α_i` span the line of the `n`-th power. -/
theorem monomialSpan_single (x : I → Uq k q (RootDatum.rootLattice C)) (i : I) (n : ℕ) :
    Uq.monomialSpan k q C x (Finsupp.single i (n : ℤ)) = Submodule.span k {x i ^ n} := by
  unfold Uq.monomialSpan
  congr 1
  ext u
  refine ⟨?_, ?_⟩
  · rintro ⟨l, hl, rfl⟩
    rw [eq_replicate_of_sum_map_root hl, List.map_replicate, List.prod_replicate]
    rfl
  · rintro rfl
    refine ⟨List.replicate n i, ?_, by rw [List.map_replicate, List.prod_replicate]⟩
    rw [List.map_replicate, List.sum_replicate, LatticeDatum.rootLattice_root,
      Finsupp.smul_single, nsmul_eq_mul, mul_one]

/-- The component of degree `n α_i` of the root part is the term
`q_i ^ (n (n - 1) / 2) (q_i - q_i⁻¹) ^ n / [n]_{q_i}! E_i ^ n ⊗ F_i ^ n` of the R-matrix of quantum
`sl₂`. -/
theorem rootPart_single (i : I) (n : ℕ) :
    rootPart q C (Finsupp.single i (n : ℤ)) =
      thetaCoeff (q ^ C.d i) n • ((Uq.E k q _ i ^ n) ⊗ₜ[k] (Uq.F k q _ i ^ n)) := by
  have hv : ∀ n : ℕ, n ≠ 0 → (q ^ C.d i) ^ n ≠ 1 := fun n hn h =>
    hq _ (Nat.mul_ne_zero (C.d_pos i).ne' hn) (by rw [pow_mul, h])
  induction n with
  | zero =>
    rw [Nat.cast_zero, Finsupp.single_zero, rootPart_zero hC hq, pow_zero, pow_zero]
    simp [thetaCoeff, qFactorial, Algebra.TensorProduct.one_def]
  | succ n ih =>
    -- the component is a multiple of `E_i ^ (n + 1) ⊗ F_i ^ (n + 1)`
    obtain ⟨c, hc⟩ : ∃ c : k, rootPart q C (Finsupp.single i ((n + 1 : ℕ) : ℤ)) =
        c • ((Uq.E k q _ i ^ (n + 1)) ⊗ₜ[k] (Uq.F k q _ i ^ (n + 1))) := by
      have h : rootPart q C (Finsupp.single i ((n + 1 : ℕ) : ℤ)) ∈ Submodule.span k
          {(Uq.E k q (RootDatum.rootLattice C) i ^ (n + 1)) ⊗ₜ[k] (Uq.F k q _ i ^ (n + 1))} := by
        refine Submodule.span_le.2 ?_ (rootPart_mem_span hC hq _)
        rintro t ⟨x, hx, y, hy, rfl⟩
        rw [monomialSpan_single, Submodule.mem_span_singleton] at hx hy
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        exact Submodule.mem_span_singleton.2 ⟨a * b, by rw [TensorProduct.smul_tmul_smul]⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
      exact ⟨c, hc.symm⟩
    have hsub : (Finsupp.single i ((n + 1 : ℕ) : ℤ) : I →₀ ℤ) - (RootDatum.rootLattice C).root i =
        Finsupp.single i (n : ℤ) := by
      rw [LatticeDatum.rootLattice_root, ← Finsupp.single_sub]
      congr 1
      push_cast
      ring
    have e := rootPart_F hC hq (Finsupp.single i ((n + 1 : ℕ) : ℤ)) i
    rw [hsub, hc, ih] at e
    simp only [mul_smul_comm, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, ← pow_succ, ← pow_succ'] at e
    -- the commutator of `F_i` and `E_i ^ (n + 1)`
    have hpair : (RootDatum.rootLattice C).pairing i ((RootDatum.rootLattice C).root i) =
        C.d i * 2 := by
      rw [(RootDatum.rootLattice C).pairing_root, C.cartan_diag]
    have hpow : ((((q ^ C.d i)⁻¹ : kˣ) : k)) ^ 2 = ((q ^ (-((C.d i : ℤ) * 2)) : kˣ) : k) := by
      rw [← Units.val_pow_eq_pow_val, zpow_neg, zpow_mul, zpow_natCast, inv_pow]
      rfl
    have key := smul_mul_pow_succ_sub (x := Uq.F k q (RootDatum.rootLattice C) i)
      (f := Uq.E k q (RootDatum.rootLattice C) i)
      (K := Uq.K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i))
      (K' := Uq.K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i))
      (p := (((q ^ C.d i : kˣ) : k)) ^ 2) (p' := ((((q ^ C.d i)⁻¹ : kˣ) : k)) ^ 2)
      (c := (((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k))⁻¹)
      (by rw [← mul_pow, Units.mul_inv, one_pow])
      (by
        have h := Uq.E_mul_F_sub (k := k) (q := q) (R := RootDatum.rootLattice C) i
        rw [← neg_sub (Uq.K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)),
          smul_neg, ← h]
        abel)
      (by rw [Uq.K_mul_E, map_neg, hpair, hpow])
      (by
        rw [Uq.K_mul_E, hpair, zpow_mul, zpow_natCast, ← Units.val_pow_eq_pow_val]
        rfl)
      (a := thetaCoeff (q ^ C.d i)) (thetaCoeff_eq_mul_sum hv) n
    -- the commutator is not zero, so the multiples agree
    set X := Uq.F k q (RootDatum.rootLattice C) i * Uq.E k q (RootDatum.rootLattice C) i ^ (n + 1) -
      Uq.E k q (RootDatum.rootLattice C) i ^ (n + 1) * Uq.F k q (RootDatum.rootLattice C) i with hX
    have hrad : ∀ x ∈ Words.radical q C, Words.eval (Uq.E k q (RootDatum.rootLattice C)) x = 0 :=
      fun _ hx => Uq.eval_E_eq_zero_of_mem_radical hC hq hx
    have hX0 : X ≠ 0 := by
      intro h0
      refine Uq.rootLattice_E_pow_ne_zero hq hrad i (n + 1)
        (Uq.eq_zero_of_mem_wordSpan_E hC hq n.succ_ne_zero
          (Submodule.subset_span ⟨List.replicate (n + 1) i, ?_⟩) fun j => ?_)
      · rw [List.length_replicate, List.map_replicate, List.prod_replicate]
        exact ⟨rfl, rfl⟩
      · by_cases hj : j = i
        · subst hj
          exact sub_eq_zero.1 h0
        · exact Commute.pow_right (a := Uq.F k q (RootDatum.rootLattice C) j)
            (Uq.E_mul_F_comm (k := k) (q := q) (Ne.symm hj)).symm (n + 1)
    have e1 : ((c - thetaCoeff (q ^ C.d i) (n + 1)) • X) ⊗ₜ[k]
        (Uq.F k q (RootDatum.rootLattice C) i ^ (n + 1)) = 0 := by
      rw [sub_smul, key, smul_sub, smul_sub]
      simp only [TensorProduct.sub_tmul, ← TensorProduct.smul_tmul']
      rw [sub_eq_zero, sub_eq_sub_iff_add_eq_add, e, add_comm]
    rw [hc]
    refine congrArg (· • _) (sub_eq_zero.1 ?_)
    by_contra hne
    exact TensorCat.tmul_ne_zero_of_ne_zero (k := k) (smul_ne_zero hne hX0)
      (Uq.rootLattice_F_pow_ne_zero hq hrad i (n + 1)) e1

end

end family

end FurtherNotions.RMatrixOperator

end
