/-
The two hexagon identities of the R-matrix of quantum `sl₂` of an index.
-/
import Canon.Lemmas.FurtherTheory.QuantumWeyl.SlTwoTensor
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# The hexagon identities for `R_i`

* `FurtherTheory.QuantumWeyl.raise_pow_tmul`, `lower_pow_tmul`: the powers of `E ⊗ T + 1 ⊗ E` and
  of `F ⊗ 1 + T⁻¹ ⊗ F` on products of weight vectors.
* `FurtherTheory.QuantumWeyl.slTwoRMatrix_hexagon_left`, `slTwoRMatrix_hexagon_right`: on
  `M ⊗ N ⊗ P` the operators of `R_i` for `(M ⊗ N, P)` and `(M, N ⊗ P)` are `R₁₃ R₂₃` and
  `R₁₃ R₁₂`.
-/

open scoped TensorProduct

namespace FurtherTheory.QuantumWeyl

open QuantumGroup QuantumGroup.Uq
open Crystal (IsSl2 IsTensorRMatrix thetaCoeff)

section Powers

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {r : Kˣ} {E₁ F₁ T₁ : Module.End K V} {E₂ F₂ T₂ : Module.End K W}
  {EM FM TM R : Module.End K (V ⊗[K] W)}
  (hR : IsTensorRMatrix r E₁ F₁ T₁ E₂ F₂ T₂ EM FM TM R)

include hR

/-- The powers of `E ⊗ T + 1 ⊗ E` on a product of weight vectors. -/
theorem raise_pow_tmul (h₂ : IsSl2 (r ^ 4) E₂ F₂ T₂) (x : V) {y : W} {n : ℤ}
    (hy : T₂ y = (((r ^ 4) ^ n : Kˣ) : K) • y) (k : ℕ) :
    (EM ^ k) (x ⊗ₜ[K] y) = ∑ a ∈ Finset.range (k + 1),
      ((((r ^ 4) ^ ((a : ℤ) * (n + k - a)) : Kˣ) : K) * qBinomial (r ^ 4) k a) •
        ((E₁ ^ a) x ⊗ₜ[K] (E₂ ^ (k - a)) y) := by
  set v : Kˣ := r ^ 4 with hv
  induction k with
  | zero => simp
  | succ k ih =>
    let c : ℕ → K := fun a =>
      ((v ^ ((a : ℤ) * (n + k - a)) : Kˣ) : K) * qBinomial v k a
    let g : ℕ → V ⊗[K] W := fun a => (E₁ ^ a) x ⊗ₜ[K] (E₂ ^ (k + 1 - a)) y
    have hstep : ∀ a ∈ Finset.range (k + 1), EM (c a • ((E₁ ^ a) x ⊗ₜ[K] (E₂ ^ (k - a)) y)) =
        (c a * ((v ^ (n + 2 * ((k - a : ℕ) : ℤ)) : Kˣ) : K)) • g (a + 1) + c a • g a := by
      intro a ha
      rw [Finset.mem_range] at ha
      rw [map_smul, hR.raise_tmul _ _ _ (h₂.weight_raise_pow hy (k - a)), smul_add, smul_smul]
      simp only [g]
      rw [show k + 1 - (a + 1) = k - a by omega, show k + 1 - a = k - a + 1 by omega,
        pow_succ' E₁, pow_succ' E₂, Module.End.mul_apply, Module.End.mul_apply]
    rw [pow_succ' EM, Module.End.mul_apply, ih, map_sum, Finset.sum_congr rfl hstep,
      Finset.sum_add_distrib, Finset.sum_range_succ' _ (k + 1)]
    have hlast : ∑ a ∈ Finset.range (k + 1), c a • g a =
        ∑ a ∈ Finset.range (k + 1), c (a + 1) • g (a + 1) + c 0 • g 0 := by
      rw [← Finset.sum_range_succ' (fun a => c a • g a), Finset.sum_range_succ _ (k + 1)]
      simp [c, qBinomial_eq_zero_of_lt v (Nat.lt_succ_self k)]
    rw [hlast, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      rw [← add_smul]
      congr 1
      obtain ⟨b, rfl⟩ : ∃ b, k = a + b := ⟨k - a, by omega⟩
      rw [qBinomial_succ_succ, show a + b - a = b by omega]
      simp only [c, Nat.cast_add, Nat.cast_one]
      refine ((add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_)).trans (mul_add _ _ _).symm
      · rw [← mul_assoc, ← Units.val_mul, ← zpow_add]
        congr 3
        ring
      · rw [mul_right_comm, ← Units.val_mul, ← zpow_add, ← mul_assoc, ← Units.val_mul, ← zpow_add]
        congr 3
        ring
    · simp [c, g, qBinomial_zero_right]

/-- The powers of `F ⊗ 1 + T⁻¹ ⊗ F` on a product of weight vectors. -/
theorem lower_pow_tmul (h₁ : IsSl2 (r ^ 4) E₁ F₁ T₁) {x : V} (y : W) {m : ℤ}
    (hx : T₁ x = (((r ^ 4) ^ m : Kˣ) : K) • x) (k : ℕ) :
    (FM ^ k) (x ⊗ₜ[K] y) = ∑ a ∈ Finset.range (k + 1),
      ((((r ^ 4) ^ (((a : ℤ) - m) * ((k : ℤ) - a)) : Kˣ) : K) * qBinomial (r ^ 4) k a) •
        ((F₁ ^ a) x ⊗ₜ[K] (F₂ ^ (k - a)) y) := by
  set v : Kˣ := r ^ 4 with hv
  induction k with
  | zero => simp
  | succ k ih =>
    let c : ℕ → K := fun a =>
      ((v ^ (((a : ℤ) - m) * ((k : ℤ) - a)) : Kˣ) : K) * qBinomial v k a
    let g : ℕ → V ⊗[K] W := fun a => (F₁ ^ a) x ⊗ₜ[K] (F₂ ^ (k + 1 - a)) y
    have hstep : ∀ a ∈ Finset.range (k + 1), FM (c a • ((F₁ ^ a) x ⊗ₜ[K] (F₂ ^ (k - a)) y)) =
        c a • g (a + 1) + (c a * ((v ^ (-(m - 2 * (a : ℤ))) : Kˣ) : K)) • g a := by
      intro a ha
      rw [Finset.mem_range] at ha
      rw [map_smul, hR.lower_tmul _ _ _ (Crystal.weight_pow_lower h₁.weight_lower hx a), smul_add,
        smul_smul]
      simp only [g]
      rw [show k + 1 - (a + 1) = k - a by omega, show k + 1 - a = k - a + 1 by omega,
        pow_succ' F₁, pow_succ' F₂, Module.End.mul_apply, Module.End.mul_apply]
    let c' : ℕ → K := fun a => c a * ((v ^ (-(m - 2 * (a : ℤ))) : Kˣ) : K)
    rw [pow_succ' FM, Module.End.mul_apply, ih, map_sum, Finset.sum_congr rfl hstep,
      Finset.sum_add_distrib, Finset.sum_range_succ' _ (k + 1)]
    have hlast : ∑ a ∈ Finset.range (k + 1), c' a • g a =
        ∑ a ∈ Finset.range (k + 1), c' (a + 1) • g (a + 1) + c' 0 • g 0 := by
      rw [← Finset.sum_range_succ' (fun a => c' a • g a), Finset.sum_range_succ _ (k + 1)]
      simp [c', c, qBinomial_eq_zero_of_lt v (Nat.lt_succ_self k)]
    rw [hlast, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      rw [← add_smul]
      congr 1
      obtain ⟨b, rfl⟩ : ∃ b, k = a + b := ⟨k - a, by omega⟩
      rw [qBinomial_succ_succ']
      simp only [c', c, Nat.cast_add, Nat.cast_one]
      refine ((add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_)).trans (mul_add _ _ _).symm
      · rw [mul_right_comm, ← Units.val_mul, ← zpow_add, ← mul_assoc, ← Units.val_mul, ← zpow_add]
        congr 3
        ring
      · rw [← mul_assoc, ← Units.val_mul, ← zpow_add]
        congr 3
        ring
    · simp only [c', c, g, qBinomial_zero_right, Nat.cast_zero, mul_one, pow_zero, Nat.sub_zero,
        Module.End.one_apply]
      rw [← Units.val_mul, ← zpow_add]
      congr 3
      simp only [Nat.cast_add, Nat.cast_one]
      ring

end Powers

/-- `c_(a+b) [a+b choose a] v^(-a b) = c_a c_b`. -/
theorem thetaCoeff_add {K : Type*} [Field K] {v : Kˣ} (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1)
    (a b : ℕ) :
    thetaCoeff v (a + b) * qBinomial v (a + b) a =
      thetaCoeff v a * thetaCoeff v b * ((v ^ ((a : ℤ) * b) : Kˣ) : K) := by
  have hc : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [← add_assoc, Nat.choose_succ_succ', Nat.choose_one_right, ih, Nat.choose_succ_succ' b 1,
        Nat.choose_one_right]
      ring
  have h := qBinomial_mul_qFactorial v (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h
  have ha := Crystal.qFactorial_ne_zero_of_not_root hv a
  have hb := Crystal.qFactorial_ne_zero_of_not_root hv b
  have hab := Crystal.qFactorial_ne_zero_of_not_root hv (a + b)
  simp only [thetaCoeff, hc, pow_add, Units.val_mul, ← Nat.cast_mul, zpow_natCast]
  field_simp
  rw [← h]
  ring

/-- A doubled sum over `k` and a splitting `a + b = k` is the sum over a rectangle outside which
the terms vanish. -/
theorem sum_range_diag_eq_rectangle {U : Type*} [AddCommMonoid U] (f : ℕ → ℕ → U) (A B : ℕ)
    (hA : ∀ a b, A ≤ a → f a b = 0) (hB : ∀ a b, B ≤ b → f a b = 0) :
    ∑ k ∈ Finset.range (A + B), ∑ a ∈ Finset.range (k + 1), f a (k - a) =
      ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B, f a b := by
  rw [Finset.sum_range_diag_flip (A + B) f,
    ← Finset.sum_subset (Finset.range_mono (Nat.le_add_right A B)) fun a _ ha =>
      Finset.sum_eq_zero fun b _ => hA a b (by simpa using ha)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  exact (Finset.sum_subset (Finset.range_mono (by omega)) fun b _ hb =>
    hB a b (by simpa using hb)).symm

variable {I : Type*} {C : CartanDatum I} {K : Type*} [Field K] {s : Kˣ}
variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) M]
  [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) M] [FiniteDimensional K M]
variable {N : Type*} [AddCommGroup N] [Module K N]
  [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) N]
  [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) N] [FiniteDimensional K N]
variable {P : Type*} [AddCommGroup P] [Module K P]
  [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) P]
  [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) P] [FiniteDimensional K P]

/-- The operator of `R_i` for `(M ⊗ N, P)` is `R₁₃ R₂₃`, as `(Δ ⊗ id) R = R₁₃ R₂₃`. -/
theorem slTwoRMatrix_hexagon_left (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1)
    (hM : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) M wt = ⊤)
    (hN : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) N wt = ⊤)
    (hP : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) P wt = ⊤) {i : I}
    {R : Module.End K (RepModule (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C))
      (Algebra.lsmul K K M) (Algebra.lsmul K K N)) ⊗[K] P)}
    (hR : IsSlTwoRMatrix (C := C) s _ P i R)
    {R₁₃ : Module.End K (M ⊗[K] P)} (hR₁₃ : IsSlTwoRMatrix (C := C) s M P i R₁₃)
    {R₂₃ : Module.End K (N ⊗[K] P)} (hR₂₃ : IsSlTwoRMatrix (C := C) s N P i R₂₃) :
    R ∘ₗ TensorProduct.map (RepModule.of (Hopf.tensorRep
        (A := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul K K M)
        (Algebra.lsmul K K N))).toLinearMap LinearMap.id =
      TensorProduct.map (RepModule.of (Hopf.tensorRep
          (A := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul K K M)
          (Algebra.lsmul K K N))).toLinearMap LinearMap.id ∘ₗ
        (TensorProduct.rightComm K M P N).toLinearMap ∘ₗ R₁₃.rTensor N ∘ₗ
        (TensorProduct.rightComm K M N P).toLinearMap ∘ₗ
          (TensorProduct.assoc K M N P).symm.toLinearMap ∘ₗ
        R₂₃.lTensor M ∘ₗ (TensorProduct.assoc K M N P).toLinearMap := by
  set e := E K (s ^ 4) (RootDatum.rootLattice C) i
  set f := F K (s ^ 4) (RootDatum.rootLattice C) i
  set t := Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)
  have hMN := iSup_weightSpace_repModule_tensor (C := C) hM hN
  have : FiniteDimensional K (RepModule (Hopf.tensorRep (A := Uq K (s ^ 4)
      (RootDatum.rootLattice C)) (Algebra.lsmul K K M) (Algebra.lsmul K K N))) :=
    inferInstanceAs (FiniteDimensional K (M ⊗[K] N))
  have h₁ := isSl2_pow_four (C := C) hs hM i
  have h₂ := isSl2_pow_four (C := C) hs hN i
  have h₃ := isSl2_pow_four (C := C) hs hP i
  obtain ⟨RMN, hRMN, -⟩ := existsUnique_slTwoRMatrix (C := C) hs hM hN i
  have hT := isTensorRMatrix_tensorRep hs hM hN hRMN
  refine TensorProduct.ext (h₁.tmul_ext h₂ fun x y m n hx hy => h₃.linearMap_ext fun p z hz => ?_)
  simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul]
  obtain ⟨A, hA⟩ := h₁.nilpotent_raise x
  obtain ⟨B, hB⟩ := h₂.nilpotent_raise y
  let r := s ^ C.d i
  let ρ := Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul K K M)
    (Algebra.lsmul K K N)
  have hzero : ∀ a b, A ≤ a ∨ B ≤ b →
      ((toEnd (s ^ 4) (RootDatum.rootLattice C) M e ^ a) x) ⊗ₜ[K]
        ((toEnd (s ^ 4) (RootDatum.rootLattice C) N e ^ b) y) = 0 := by
    rintro a b (h | h)
    · rw [Crystal.pow_apply_eq_zero_of_le hA h, TensorProduct.zero_tmul]
    · rw [Crystal.pow_apply_eq_zero_of_le hB h, TensorProduct.tmul_zero]
  have hcore : ∀ k, (toEnd (s ^ 4) (RootDatum.rootLattice C) (RepModule ρ) e ^ k)
      (RepModule.of ρ (x ⊗ₜ[K] y)) = RepModule.of ρ (((ρ e) ^ k) (x ⊗ₜ[K] y)) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ' (toEnd (s ^ 4) (RootDatum.rootLattice C) (RepModule ρ) e),
        pow_succ' (ρ e), Module.End.mul_apply, Module.End.mul_apply, ih]
      rfl
  have hEMN : (toEnd (s ^ 4) (RootDatum.rootLattice C) (RepModule ρ) e ^ (A + B))
      (RepModule.of ρ (x ⊗ₜ[K] y)) = 0 := by
    rw [hcore, raise_pow_tmul hT h₂ x hy]
    rw [Finset.sum_eq_zero fun a ha => by
      rw [Finset.mem_range] at ha
      rw [hzero a (A + B - a) (by omega), smul_zero], map_zero]
  have hxy : toEnd (s ^ 4) (RootDatum.rootLattice C) (RepModule ρ) t (RepModule.of ρ (x ⊗ₜ[K] y)) =
      (((r ^ 4) ^ (m + n) : Kˣ) : K) • RepModule.of ρ (x ⊗ₜ[K] y) := by
    have h := hT.torus_tmul x y
    rw [hx, hy, TensorProduct.smul_tmul_smul, ← Units.val_mul, ← zpow_add] at h
    exact (congrArg (RepModule.of ρ) h).trans (map_smul _ _ _)
  rw [slTwoRMatrix_apply_tmul hs hMN hP hR _ z (m + n) p (A + B) hxy hz hEMN,
    slTwoRMatrix_apply_tmul hs hN hP hR₂₃ y z n p B hy hz hB]
  simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul,
    TensorProduct.assoc_symm_tmul, TensorProduct.rightComm_tmul, LinearMap.rTensor_tmul]
  have hR13' : ∀ b : ℕ, R₁₃ (x ⊗ₜ[K] ((toEnd (s ^ 4) (RootDatum.rootLattice C) P f ^ b) z)) =
      ∑ a ∈ Finset.range A, (thetaCoeff (r ^ 4) a *
        ((r ^ (2 * (m + 2 * a) * (p - 2 * b - 2 * a)) : Kˣ) : K)) •
        (((toEnd (s ^ 4) (RootDatum.rootLattice C) M e ^ a) x) ⊗ₜ[K]
          ((toEnd (s ^ 4) (RootDatum.rootLattice C) P f ^ a)
            ((toEnd (s ^ 4) (RootDatum.rootLattice C) P f ^ b) z))) := fun b =>
    slTwoRMatrix_apply_tmul hs hM hP hR₁₃ x _ m (p - 2 * b) A hx
      (Crystal.weight_pow_lower h₃.weight_lower hz b) hA
  have hraise := fun k => raise_pow_tmul hT h₂ x hy k
  simp only [e, f, r, ρ] at hR13' hcore hraise ⊢
  simp only [hR13', TensorProduct.sum_tmul, map_sum, ← TensorProduct.smul_tmul', map_smul,
    TensorProduct.rightComm_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_coe, Finset.smul_sum, smul_smul, hcore, hraise]
  rw [Finset.sum_comm (s := Finset.range B)]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a ha => ?_)
    (sum_range_diag_eq_rectangle (fun a b =>
      (thetaCoeff (r ^ 4) b * ((r ^ (2 * (n + 2 * b) * (p - 2 * b)) : Kˣ) : K) *
        (thetaCoeff (r ^ 4) a * ((r ^ (2 * (m + 2 * a) * (p - 2 * b - 2 * a)) : Kˣ) : K))) •
      (RepModule.of ρ (((toEnd (s ^ 4) (RootDatum.rootLattice C) M e ^ a) x) ⊗ₜ[K]
          ((toEnd (s ^ 4) (RootDatum.rootLattice C) N e ^ b) y)) ⊗ₜ[K]
        ((toEnd (s ^ 4) (RootDatum.rootLattice C) P f ^ a)
          ((toEnd (s ^ 4) (RootDatum.rootLattice C) P f ^ b) z)))) A B
      (fun a b h => by rw [hzero a b (.inl h), map_zero, TensorProduct.zero_tmul, smul_zero])
      (fun a b h => by rw [hzero a b (.inr h), map_zero, TensorProduct.zero_tmul, smul_zero]))
  obtain ⟨b, rfl⟩ : ∃ b, k = a + b := ⟨k - a, by rw [Finset.mem_range] at ha; omega⟩
  rw [Nat.add_sub_cancel_left, ← Module.End.mul_apply, ← pow_add]
  congr 1
  have h := thetaCoeff_add (h₂.not_root) a b
  have e1 : ((r ^ 4) ^ ((a : ℤ) * b) : Kˣ) * ((r ^ 4) ^ ((a : ℤ) * (n + b)) : Kˣ) *
      r ^ (2 * (m + n + 2 * ((a + b : ℕ) : ℤ)) * (p - 2 * ((a + b : ℕ) : ℤ))) =
      r ^ (2 * (n + 2 * (b : ℤ)) * (p - 2 * b)) *
        r ^ (2 * (m + 2 * (a : ℤ)) * (p - 2 * b - 2 * a)) := by
    rw [← zpow_natCast r 4]
    simp only [← zpow_mul, ← zpow_add]
    congr 1
    push_cast
    ring
  have e2 := congrArg Units.val e1
  simp only [Units.val_mul] at e2
  rw [show ((a + b : ℕ) : ℤ) = (a : ℤ) + b by push_cast; rfl,
    show (n : ℤ) + ((a : ℤ) + b) - a = n + b by ring] at *
  linear_combination (((r ^ 4) ^ ((a : ℤ) * (n + b)) : Kˣ) : K) *
      ((r ^ (2 * (m + n + 2 * ((a : ℤ) + b)) * (p - 2 * ((a : ℤ) + b))) : Kˣ) : K) * h +
    thetaCoeff (r ^ 4) a * thetaCoeff (r ^ 4) b * e2

/-- The operator of `R_i` for `(M, N ⊗ P)` is `R₁₃ R₁₂`, as `(id ⊗ Δ) R = R₁₃ R₁₂`. -/
theorem slTwoRMatrix_hexagon_right (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1)
    (hM : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) M wt = ⊤)
    (hN : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) N wt = ⊤)
    (hP : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) P wt = ⊤) {i : I}
    {R : Module.End K (M ⊗[K] RepModule (Hopf.tensorRep
      (A := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul K K N) (Algebra.lsmul K K P)))}
    (hR : IsSlTwoRMatrix (C := C) s M _ i R)
    {R₁₂ : Module.End K (M ⊗[K] N)} (hR₁₂ : IsSlTwoRMatrix (C := C) s M N i R₁₂)
    {R₁₃ : Module.End K (M ⊗[K] P)} (hR₁₃ : IsSlTwoRMatrix (C := C) s M P i R₁₃) :
    R ∘ₗ TensorProduct.map LinearMap.id (RepModule.of (Hopf.tensorRep
        (A := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul K K N)
        (Algebra.lsmul K K P))).toLinearMap ∘ₗ (TensorProduct.assoc K M N P).toLinearMap =
      TensorProduct.map LinearMap.id (RepModule.of (Hopf.tensorRep
          (A := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul K K N)
          (Algebra.lsmul K K P))).toLinearMap ∘ₗ (TensorProduct.assoc K M N P).toLinearMap ∘ₗ
        (TensorProduct.rightComm K M P N).toLinearMap ∘ₗ R₁₃.rTensor N ∘ₗ
        (TensorProduct.rightComm K M N P).toLinearMap ∘ₗ R₁₂.rTensor P := by
  set e := E K (s ^ 4) (RootDatum.rootLattice C) i
  set f := F K (s ^ 4) (RootDatum.rootLattice C) i
  set t := Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)
  have hNP := iSup_weightSpace_repModule_tensor (C := C) hN hP
  have : FiniteDimensional K (RepModule (Hopf.tensorRep (A := Uq K (s ^ 4)
      (RootDatum.rootLattice C)) (Algebra.lsmul K K N) (Algebra.lsmul K K P))) :=
    inferInstanceAs (FiniteDimensional K (N ⊗[K] P))
  have h₁ := isSl2_pow_four (C := C) hs hM i
  have h₂ := isSl2_pow_four (C := C) hs hN i
  have h₃ := isSl2_pow_four (C := C) hs hP i
  obtain ⟨RNP, hRNP, -⟩ := existsUnique_slTwoRMatrix (C := C) hs hN hP i
  have hT := isTensorRMatrix_tensorRep hs hN hP hRNP
  refine TensorProduct.ext (h₁.tmul_ext h₂ fun x y m n hx hy => h₃.linearMap_ext fun p z hz => ?_)
  simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.assoc_tmul,
    LinearMap.rTensor_tmul]
  obtain ⟨A, hA⟩ := h₁.nilpotent_raise x
  let r := s ^ C.d i
  let ρ := Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul K K N)
    (Algebra.lsmul K K P)
  have hzero : ∀ a, A ≤ a → (toEnd (s ^ 4) (RootDatum.rootLattice C) M e ^ a) x = 0 := fun a h =>
    Crystal.pow_apply_eq_zero_of_le hA h
  have hcore : ∀ k, (toEnd (s ^ 4) (RootDatum.rootLattice C) (RepModule ρ) f ^ k)
      (RepModule.of ρ (y ⊗ₜ[K] z)) = RepModule.of ρ (((ρ f) ^ k) (y ⊗ₜ[K] z)) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ' (toEnd (s ^ 4) (RootDatum.rootLattice C) (RepModule ρ) f),
        pow_succ' (ρ f), Module.End.mul_apply, Module.End.mul_apply, ih]
      rfl
  have hyz : toEnd (s ^ 4) (RootDatum.rootLattice C) (RepModule ρ) t (RepModule.of ρ (y ⊗ₜ[K] z)) =
      (((r ^ 4) ^ (n + p) : Kˣ) : K) • RepModule.of ρ (y ⊗ₜ[K] z) := by
    have h := hT.torus_tmul y z
    rw [hy, hz, TensorProduct.smul_tmul_smul, ← Units.val_mul, ← zpow_add] at h
    exact (congrArg (RepModule.of ρ) h).trans (map_smul _ _ _)
  rw [slTwoRMatrix_apply_tmul hs hM hNP hR x _ m (n + p) (A + A) hx hyz (hzero _ (by omega)),
    slTwoRMatrix_apply_tmul hs hM hN hR₁₂ x y m n A hx hy hA]
  have hR13' : ∀ a : ℕ, R₁₃ (((toEnd (s ^ 4) (RootDatum.rootLattice C) M e ^ a) x) ⊗ₜ[K] z) =
      ∑ b ∈ Finset.range A, (thetaCoeff (r ^ 4) b *
        ((r ^ (2 * (m + 2 * a + 2 * b) * (p - 2 * b)) : Kˣ) : K)) •
        ((toEnd (s ^ 4) (RootDatum.rootLattice C) M e ^ b)
            ((toEnd (s ^ 4) (RootDatum.rootLattice C) M e ^ a) x) ⊗ₜ[K]
          ((toEnd (s ^ 4) (RootDatum.rootLattice C) P f ^ b) z)) := fun a =>
    slTwoRMatrix_apply_tmul hs hM hP hR₁₃ _ z (m + 2 * a) p A (h₁.weight_raise_pow hx a) hz (by
      rw [← Module.End.mul_apply, ← pow_add]; exact hzero _ (Nat.le_add_right A a))
  have hlower := fun k => lower_pow_tmul hT h₂ z hy k
  simp only [e, f, r, ρ] at hR13' hcore hlower hzero ⊢
  simp only [TensorProduct.sum_tmul, map_sum, ← TensorProduct.smul_tmul', map_smul,
    TensorProduct.rightComm_tmul, LinearMap.rTensor_tmul, hR13', TensorProduct.map_tmul,
    TensorProduct.assoc_tmul, LinearMap.id_apply, LinearEquiv.coe_coe, TensorProduct.tmul_sum,
    TensorProduct.tmul_smul, Finset.smul_sum, smul_smul, hcore, hlower]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a ha => ?_)
    (sum_range_diag_eq_rectangle (fun a b =>
      (thetaCoeff (r ^ 4) a * ((r ^ (2 * (m + 2 * a) * (n - 2 * a)) : Kˣ) : K) *
        (thetaCoeff (r ^ 4) b * ((r ^ (2 * (m + 2 * a + 2 * b) * (p - 2 * b)) : Kˣ) : K))) •
      ((toEnd (s ^ 4) (RootDatum.rootLattice C) M e ^ b)
          ((toEnd (s ^ 4) (RootDatum.rootLattice C) M e ^ a) x) ⊗ₜ[K]
        RepModule.of ρ (((toEnd (s ^ 4) (RootDatum.rootLattice C) N f ^ a) y) ⊗ₜ[K]
          ((toEnd (s ^ 4) (RootDatum.rootLattice C) P f ^ b) z)))) A A
      (fun a b h => by rw [hzero a h, map_zero, TensorProduct.zero_tmul, smul_zero])
      (fun a b h => by
        rw [← Module.End.mul_apply, ← pow_add, hzero (b + a) (Nat.le_add_right_of_le h),
          TensorProduct.zero_tmul, smul_zero]))
  obtain ⟨b, rfl⟩ : ∃ b, k = a + b := ⟨k - a, by rw [Finset.mem_range] at ha; omega⟩
  rw [Nat.add_sub_cancel_left, ← Module.End.mul_apply, ← pow_add, Nat.add_comm b a]
  congr 1
  have h := thetaCoeff_add (h₂.not_root) a b
  have e1 : ((r ^ 4) ^ ((a : ℤ) * b) : Kˣ) * ((r ^ 4) ^ (((a : ℤ) - n) * b) : Kˣ) *
      r ^ (2 * (m + 2 * ((a : ℤ) + b)) * (n + p - 2 * ((a : ℤ) + b))) =
      r ^ (2 * (m + 2 * (a : ℤ)) * (n - 2 * a)) *
        r ^ (2 * (m + 2 * (a : ℤ) + 2 * b) * (p - 2 * b)) := by
    rw [← zpow_natCast r 4]
    simp only [← zpow_mul, ← zpow_add]
    congr 1
    push_cast
    ring
  have e2 := congrArg Units.val e1
  simp only [Units.val_mul] at e2
  rw [show ((a + b : ℕ) : ℤ) = (a : ℤ) + b by push_cast; rfl,
    show (a : ℤ) + b - a = b by ring] at *
  linear_combination (((r ^ 4) ^ (((a : ℤ) - n) * b) : Kˣ) : K) *
      ((r ^ (2 * (m + 2 * ((a : ℤ) + b)) * (n + p - 2 * ((a : ℤ) + b))) : Kˣ) : K) * h +
    thetaCoeff (r ^ 4) a * thetaCoeff (r ^ 4) b * e2

end FurtherTheory.QuantumWeyl
