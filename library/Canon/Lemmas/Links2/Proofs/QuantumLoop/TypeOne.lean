/-
The condition on the weights of an action by currents and modules of type 1.
-/
import Canon.Lemmas.QuantumAffine.HighestEigenvector
import Canon.Lemmas.QuantumAffine.ModuleMonomial
import Canon.Lemmas.QuantumGroup.Reducibility.RankOne

/-!
# Integral weights in the proofs and modules of type 1

The proofs ask of an action by currents that the eigenvalues of each `k_i` are integral powers of
`q_i`. A module of type 1 is officially a sum of spaces on which each `k_i` is such a scalar. For
modules of finite dimension and `q` of infinite order the two conditions agree, because the `k_i`
are then diagonalisable.

## Main statements

* `Published2.Links.QuantumLoop.maxGenEigenspace_le_eigenspace`: the element `K` of the quantum
  group of `sl(2)` is diagonalisable on a module of finite dimension.
* `Published2.Links.QuantumLoop.integralWeights_iff`: integral weights and type 1.
-/

open Module QuantumGroup

namespace Published2.Links.QuantumLoop

section SlTwo

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- An operator that commutes with `K` up to the scalar `t` multiplies generalised eigenvalues of
`K` by `t`. -/
theorem apply_mem_maxGenEigenspace {K E : End k V} {t : k} (h : K * E = t • (E * K)) {a : k} {u : V}
    (hu : u ∈ K.maxGenEigenspace a) : E u ∈ K.maxGenEigenspace (t * a) := by
  obtain ⟨n, hn⟩ := (End.mem_maxGenEigenspace _ _ _).1 hu
  refine (End.mem_maxGenEigenspace _ _ _).2 ⟨n, ?_⟩
  have h1 : (K - (t * a) • (1 : End k V)) * E = t • (E * (K - a • (1 : End k V))) := by
    rw [sub_mul, h, mul_sub, smul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul]
  have h2 : ∀ n : ℕ, (K - (t * a) • (1 : End k V)) ^ n * E =
      t ^ n • (E * (K - a • (1 : End k V)) ^ n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, h1, smul_mul_assoc, smul_smul,
        mul_assoc, ← pow_succ', ← pow_succ]
  have := LinearMap.congr_fun (h2 n) u
  rwa [LinearMap.smul_apply, End.mul_apply, End.mul_apply, hn, map_zero, smul_zero] at this

variable {p : kˣ} {E F K K' : End k V}

/-- The Casimir operator of a representation of the quantum group of `sl(2)`. -/
def casimir (p : kˣ) (E F K K' : End k V) : End k V :=
  F * E + (((p : k) - (p : k)⁻¹) ^ 2)⁻¹ • ((p : k) • K + (p : k)⁻¹ • K')

/-- The Casimir operator commutes with `K`. -/
theorem commute_casimir_K (h : IsQuantumSl2Triple p E F K K') :
    Commute (casimir p E F K K') K := by
  have h1 : Commute (F * E) K := by
    have := h.K_mul_F
    rw [Commute, SemiconjBy, ← mul_assoc K, h.K_mul_F, smul_mul_assoc, mul_assoc F K, h.K_mul_E,
      mul_smul_comm, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, mul_assoc]
  have h2 : Commute K' K := h.K'_mul_K.trans h.K_mul_K'.symm
  exact h1.add_left ((((Commute.refl K).smul_left _).add_left (h2.smul_left _)).smul_left _)

/-- The Casimir operator commutes with `E`. -/
theorem commute_casimir_E (h : IsQuantumSl2Triple p E F K K') :
    Commute (casimir p E F K K') E := by
  have h1 : E * F = F * E + ((p : k) - (p : k)⁻¹)⁻¹ • (K - K') := by
    rw [← Units.val_inv_eq_inv_val, ← h.E_mul_F, add_sub_cancel]
  have h2 := h.K_mul_E
  have h3 := h.K'_mul_E
  rw [Units.val_pow_eq_pow_val] at h2
  rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] at h3
  have hp0 := p.ne_zero
  rw [Commute, SemiconjBy, casimir, mul_add, ← mul_assoc, h1]
  simp only [add_mul, smul_mul_assoc, sub_mul, h2, h3, mul_smul_comm, mul_add]
  generalize E * K = X
  generalize E * K' = Y
  generalize F * E * E = Z
  have e1 : (((p : k) - (p : k)⁻¹) ^ 2)⁻¹ * (p * p ^ 2) =
      ((p : k) - (p : k)⁻¹)⁻¹ * p ^ 2 + (((p : k) - (p : k)⁻¹) ^ 2)⁻¹ * p := by
    field_simp
    ring
  have e2 : (((p : k) - (p : k)⁻¹) ^ 2)⁻¹ * ((p : k)⁻¹ * (p ^ 2 : k)⁻¹) =
      -(((p : k) - (p : k)⁻¹)⁻¹ * (p ^ 2 : k)⁻¹) + (((p : k) - (p : k)⁻¹) ^ 2)⁻¹ * (p : k)⁻¹ := by
    field_simp
    ring
  linear_combination (norm := module) e1 • X + e2 • Y

/-- The value of the Casimir operator on a vector of weight `c` that `E` kills. -/
def casimirValue (p : kˣ) (c : k) : k :=
  (((p : k) - (p : k)⁻¹) ^ 2)⁻¹ * (p * c + (p : k)⁻¹ * c⁻¹)

/-- The Casimir operator on a vector that `E` kills. -/
theorem casimir_apply (h : IsQuantumSl2Triple p E F K K') {u : V} {c : k} (hE : E u = 0)
    (hK : K u = c • u) : casimir p E F K K' u = casimirValue p c • u := by
  rw [casimir, LinearMap.add_apply, End.mul_apply, hE, map_zero, zero_add, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hK, h.K'_apply_of_K_apply hK,
    smul_smul, smul_smul, ← add_smul, smul_smul, casimirValue]

/-- A nonzero eigenvector lies in the generalised eigenspace of its eigenvalue only. -/
theorem eq_of_mem_maxGenEigenspace {f : End k V} {a b : k} {u : V} (h0 : u ≠ 0) (ha : f u = a • u)
    (hb : u ∈ f.maxGenEigenspace b) : a = b := by
  by_contra hab
  refine h0 (Submodule.disjoint_def.1 (End.disjoint_genEigenspace f hab 1 ⊤) u ?_ hb)
  exact End.mem_eigenspace_iff.2 ha

variable [FiniteDimensional k V]

/-- Above a highest weight vector there is nothing in the same block. -/
theorem eq_zero_of_mem_block (h : IsQuantumSl2Triple p E F K K') (hp : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1)
    (h2 : (2 : k) ≠ 0) {m : ℕ} {c : k} (hc : c ^ 2 = (p : k) ^ (2 * m)) (j : ℕ) :
    ∀ (n : ℕ) (u : V), n ≠ 0 → u ∈ K.maxGenEigenspace ((p : k) ^ (2 * n) * c) →
      u ∈ (casimir p E F K K').maxGenEigenspace (casimirValue p c) → (E ^ j) u = 0 → u = 0 := by
  induction j with
  | zero => exact fun n u _ _ _ hu => hu
  | succ j ih =>
    intro n u hn hK hC hu
    have hE : E u = 0 := by
      refine ih (n + 1) _ n.succ_ne_zero ?_
        (End.mapsTo_maxGenEigenspace_of_comm (commute_casimir_E h) _ hC) ?_
      · have := apply_mem_maxGenEigenspace h.K_mul_E hK
        rwa [Units.val_pow_eq_pow_val, ← mul_assoc, ← pow_add, add_comm 2, ← Nat.mul_succ] at this
      · rwa [← End.mul_apply, ← pow_succ]
    by_contra h0
    obtain ⟨N, hN⟩ := (End.mem_maxGenEigenspace _ _ _).1 hK
    have hv := eq_of_mem_maxGenEigenspace h0
      (casimir_apply h hE (h.eigenvector_of_pow_of_ker hp h2 hE hN)) hC
    have hp1 : ∀ n : ℕ, n ≠ 0 → (p : k) ^ n ≠ 1 := fun n hn h1 =>
      hp n hn (Units.ext (by rw [Units.val_pow_eq_pow_val, h1, Units.val_one]))
    have hp0 := p.ne_zero
    have hc0 : c ≠ 0 := fun h0 => pow_ne_zero (2 * m) hp0 (by rw [← hc, h0, zero_pow two_ne_zero])
    have hδ : (p : k) - (p : k)⁻¹ ≠ 0 := fun h1 => hp1 2 two_ne_zero (by
      field_simp at h1
      linear_combination h1)
    have h3 := mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 hδ)) hv
    set a := (p : k) ^ (2 * n) with ha
    have ha0 : a ≠ 0 := pow_ne_zero _ hp0
    have h4 : (a - 1) * ((p : k) ^ (2 + 2 * n + 2 * m) - 1) = 0 := by
      rw [pow_add, pow_add, ← ha, ← hc]
      field_simp at h3
      linear_combination h3
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact hp1 (2 * n) (by omega) (sub_eq_zero.1 h5)
    · exact hp1 (2 + 2 * n + 2 * m) (by omega) (sub_eq_zero.1 h5)

/-- **The torus acts diagonally.** On a module of finite dimension over the quantum group of
`sl(2)`, whose parameter is not a root of unity, the element `K` is diagonalisable. -/
theorem maxGenEigenspace_le_eigenspace [IsAlgClosed k] (h : IsQuantumSl2Triple p E F K K')
    (hp : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1) (h2 : (2 : k) ≠ 0) (c : k) :
    K.maxGenEigenspace c ≤ K.eigenspace c := by
  obtain ⟨N, hN⟩ := h.isNilpotent_E hp
  suffices key : ∀ (j : ℕ) c, LinearMap.ker (E ^ j) ⊓ K.maxGenEigenspace c ≤ K.eigenspace c from
    fun u hu => key N c ⟨by rw [hN, LinearMap.ker_zero]; trivial, hu⟩
  intro j
  induction j with
  | zero => exact fun c u hu => (show u = 0 from hu.1) ▸ zero_mem _
  | succ j ih =>
    intro c
    set C := casimir p E F K K'
    have hst : ∀ u ∈ LinearMap.ker (E ^ (j + 1)) ⊓ K.maxGenEigenspace c,
        C u ∈ LinearMap.ker (E ^ (j + 1)) ⊓ K.maxGenEigenspace c := fun u hu => by
      refine ⟨?_, End.mapsTo_maxGenEigenspace_of_comm (commute_casimir_K h).symm _ hu.2⟩
      have := LinearMap.congr_fun ((commute_casimir_E h).pow_right (j + 1)).eq u
      exact this.symm.trans ((congrArg C hu.1).trans (map_zero C))
    rw [← inf_top_eq (LinearMap.ker (E ^ (j + 1)) ⊓ K.maxGenEigenspace c),
      ← End.iSup_maxGenEigenspace_eq_top C, Submodule.inf_iSup_genEigenspace hst]
    refine iSup_le fun μ u hu => ?_
    obtain ⟨⟨hE, hK⟩, hC⟩ := hu
    have hE' : (E ^ j) (E u) = 0 := hE
    have hKE : E u ∈ K.maxGenEigenspace ((p : k) ^ 2 * c) := by
      have := apply_mem_maxGenEigenspace h.K_mul_E hK
      rwa [Units.val_pow_eq_pow_val] at this
    have hp2 : (p : k) ^ 2 ≠ 0 := pow_ne_zero _ p.ne_zero
    have h3 : E (K u) = c • E u := by
      have h4 := LinearMap.congr_fun h.K_mul_E u
      rw [End.mul_apply, End.mem_eigenspace_iff.1 (ih _ ⟨hE', hKE⟩), Units.val_pow_eq_pow_val,
        mul_smul] at h4
      exact (smul_right_injective V hp2 h4).symm
    have hEw : E (K u - c • u) = 0 := by rw [map_sub, map_smul, h3, sub_self]
    have hKw : K u - c • u ∈ K.maxGenEigenspace c :=
      sub_mem (End.mapsTo_maxGenEigenspace_of_comm (Commute.refl K) c hK) (Submodule.smul_mem _ _ hK)
    have hCw : K u - c • u ∈ C.maxGenEigenspace μ :=
      sub_mem (End.mapsTo_maxGenEigenspace_of_comm (commute_casimir_K h) μ hC)
        (Submodule.smul_mem _ _ hC)
    obtain ⟨n, hn⟩ := (End.mem_maxGenEigenspace _ _ _).1 hKw
    have hw := h.eigenvector_of_pow_of_ker hp h2 hEw hn
    refine End.mem_eigenspace_iff.2 ?_
    by_contra hne
    have hw0 : K u - c • u ≠ 0 := sub_ne_zero.2 hne
    obtain ⟨m, hm⟩ := h.eigenvalue_of_primitive hp hw0 hEw hw
    have hc : c ^ 2 = (p : k) ^ (2 * m) := by
      rcases hm with rfl | rfl <;> rw [Units.val_pow_eq_pow_val] <;> ring
    obtain rfl := eq_of_mem_maxGenEigenspace hw0 (casimir_apply h hEw hw) hCw
    have hEu : E u = 0 := eq_zero_of_mem_block h hp h2 hc j 1 _ one_ne_zero (by simpa using hKE)
      (End.mapsTo_maxGenEigenspace_of_comm (commute_casimir_E h) _ hC) hE'
    obtain ⟨n, hn⟩ := (End.mem_maxGenEigenspace _ _ _).1 hK
    exact hne (h.eigenvector_of_pow_of_ker hp h2 hEu hn)

end SlTwo

open _root_.QuantumAffine QuantumGroup.QuantumAffine

/-- At each node with the full commutator an action by currents contains a representation of the
quantum group of `sl(2)`. -/
theorem isQuantumSl2Triple_node {K I V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {C : I → I → ℤ} {d : I → ℕ} {q : Kˣ} (A : LoopAction C d q V) {i : I} (hi : C i i = 2)
    (hA : A.FullAt i) (hq : (q : K) ^ d i - ((q : K) ^ d i)⁻¹ ≠ 0) :
    IsQuantumSl2Triple (q ^ d i) (A.xPlus i 0) (A.xMinus i 0) (A.cartan (.inl (i, 0)))
      (A.cartan (.inr (i, 0))) where
  K_mul_K' := A.cartan_zero_mul i
  K'_mul_K := (A.cartan_comm _ _).eq.trans (A.cartan_zero_mul i)
  K_mul_E := by
    have := (A.raising_exchange i).zero i 0
    rwa [hi, zpow_mul, zpow_natCast, zpow_ofNat] at this
  K_mul_F := by
    have := (A.lowering_exchange i).zero i 0
    rwa [hi, zpow_neg, zpow_mul, zpow_natCast, zpow_ofNat] at this
  E_mul_F := by
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, eq_inv_smul_iff₀ hq]
    exact hA 0 0

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V] [FiniteDimensional ℂ V]

/-- **Integral weights and type 1.** For a module of finite dimension on which `c^{1/2}` is the
identity, and `q` of infinite order, the condition of the proofs on the eigenvalues of the `k_i`
says that the module is of type 1. -/
theorem integralWeights_iff (hq : ¬ IsOfFinOrder q) (hc : ∀ v : V, cHalf C q 1 • v = v) :
    (loopAction C q V hc (qPow_sub_inv_ne_zero hq)).IntegralWeights ↔ IsTypeOne C q V := by
  set A := loopAction C q V hc (qPow_sub_inv_ne_zero hq) with hA
  constructor
  · intro h
    refine ⟨hc, eq_top_iff.2 ?_⟩
    rw [← A.iSup_lSpace]
    refine iSup_le fun p => ?_
    by_cases hp : A.lSpace p = ⊥
    · exact hp ▸ bot_le
    choose z hz using h p hp
    refine le_iSup_of_le z fun v hv i => ?_
    have hK := maxGenEigenspace_le_eigenspace
      (isQuantumSl2Triple_node A (C.cartan_diag i) (isFull_loopAction hc _ i)
        (by simpa [qPow] using qPow_sub_inv_ne_zero (C := C) hq i))
      (fun n hn h => qPow_pow_ne_one (C := C) hq i n hn (by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_one, qPow, h])) two_ne_zero _
      ((Submodule.mem_iInf _).1 hv (.inl (i, 0)))
    rw [End.mem_eigenspace_iff, hz i] at hK
    have hk : A.cartan (.inl (i, 0)) v = k C q 1 i • v := by
      change phi C q 1 i (((1 : ℤˣ) : ℤ) * (0 : ℕ)) • v = _
      rw [Nat.cast_zero, mul_zero, phi_zero]
    rw [← hk, hK, zpow_mul, zpow_natCast, qPow]
  · intro h p hp i
    obtain ⟨z, hz⟩ := exists_zpow_of_lSpace_ne_bot h (qPow_sub_inv_ne_zero hq) hp i
    refine ⟨z, ?_⟩
    rw [hz, zpow_mul, zpow_natCast, qPow, Units.val_zpow_eq_zpow_val]

end Published2.Links.QuantumLoop
