import Canon.BraidRep.Homological.GenericVerma
import Canon.Lemmas.QuantumGroup.RootLatticeGenerators

/-!
# Highest weight vectors of quantum `𝔰𝔩₂`

In a module over `U_q(𝔰𝔩₂)` let `v` be a vector with `E v = 0` and `K v = s v`. The operators `K`
and `E` map `F^j v` to multiples of `F^j v` and `F^(j-1) v`. There is such a module on the sequences
with finite support, in which `F` is the shift.
-/

namespace Published2.SlTwoVerma

open QuantumGroup

variable {k : Type*} [Field k] (q s : kˣ)

section HighestWeight

variable {V : Type*} [AddCommGroup V] [Module k V]
  [Module (Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) V]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) V] {v : V}

/-- The operator `K` multiplies `F^j v` by `s q^(-2j)` if it multiplies `v` by `s`. -/
theorem K_smul_F_pow
    (hK : Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1) • v =
      (s : k) • v) (j : ℕ) :
    Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1) •
      Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • v =
    ((s * q ^ (-2 * (j : ℤ)) : kˣ) : k) •
      Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • v := by
  induction j with
  | zero => simp [hK]
  | succ j ih =>
    have h : q ^ (-2 : ℤ) * (s * q ^ (-2 * (j : ℤ))) = s * q ^ (-2 * ((j + 1 : ℕ) : ℤ)) := by
      rw [mul_left_comm, ← zpow_add]
      congr 2
      push_cast
      ring
    have hF : Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1) *
        Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 = ((q ^ (-2 : ℤ) : kˣ) : k) •
        (Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 *
          Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1)) := by
      have h := Uq.slTwo_K_mul_F q (Finsupp.single 0 1)
      rwa [Finsupp.single_eq_same] at h
    rw [pow_succ', mul_smul, ← mul_smul, hF, smul_assoc, mul_smul, ih, smul_algebra_smul_comm,
      smul_smul, ← Units.val_mul, h]

/-- The operator `K⁻¹` multiplies `F^j v` by the inverse of `s q^(-2j)`. -/
theorem K_neg_smul_F_pow
    (hK : Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1) • v =
      (s : k) • v) (j : ℕ) :
    Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (-Finsupp.single 0 1) •
      Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • v =
    (((s * q ^ (-2 * (j : ℤ)))⁻¹ : kˣ) : k) •
      Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • v := by
  have h := congrArg (Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (-Finsupp.single 0 1) • ·)
    (K_smul_F_pow q s hK j)
  beta_reduce at h
  generalize Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • v = w at h ⊢
  rw [← mul_smul, Uq.K_neg_mul_K, one_smul, smul_algebra_smul_comm] at h
  conv_rhs => rw [h]
  rw [smul_smul (M := k), Units.inv_mul, one_smul]

/-- The operator `E` maps `F^(j+1) v` to the multiple `lowerCoeff q s j` of `F^j v`. -/
theorem E_smul_F_pow_succ
    (hE : Uq.E k q (RootDatum.rootLattice CartanDatum.slTwo) 0 • v = 0)
    (hK : Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1) • v =
      (s : k) • v) (j : ℕ) :
    Uq.E k q (RootDatum.rootLattice CartanDatum.slTwo) 0 •
      Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ (j + 1) • v =
    GenericVerma.lowerCoeff q s j •
      Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • v := by
  have h : Uq.E k q (RootDatum.rootLattice CartanDatum.slTwo) 0 *
      Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 =
      Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 *
        Uq.E k q (RootDatum.rootLattice CartanDatum.slTwo) 0 +
      ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ •
        (Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1) -
          Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) (-Finsupp.single 0 1)) :=
    sub_eq_iff_eq_add'.1 (Uq.slTwo_E_mul_F_sub q)
  have h1 (j : ℕ) : Uq.E k q (RootDatum.rootLattice CartanDatum.slTwo) 0 •
      Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ (j + 1) • v =
      Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 •
        Uq.E k q (RootDatum.rootLattice CartanDatum.slTwo) 0 •
        Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • v +
      (((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ * (((s * q ^ (-2 * (j : ℤ)) : kˣ) : k) -
        (((s * q ^ (-2 * (j : ℤ)))⁻¹ : kˣ) : k))) •
        Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 ^ j • v := by
    rw [pow_succ', mul_smul, ← mul_smul, h, add_smul, mul_smul, smul_assoc, sub_smul,
      K_smul_F_pow q s hK, K_neg_smul_F_pow q s hK, ← sub_smul, smul_smul (M := k)]
  induction j with
  | zero =>
    rw [h1, pow_zero, one_smul, hE, smul_zero, zero_add]
    congr 1
    simp [GenericVerma.lowerCoeff, div_eq_inv_mul]
  | succ j ih =>
    rw [h1, ih, smul_algebra_smul_comm, ← mul_smul, ← pow_succ', ← add_smul, Nat.cast_succ,
      ← GenericVerma.lowerCoeff_succ_sub, add_sub_cancel]

end HighestWeight

/-- The operator `E` on the sequences with finite support: `E e_(j+1) = lowerCoeff q s j e_j` and
`E e_0 = 0`. -/
noncomputable def shiftE : Module.End k (ℕ →₀ k) :=
  Finsupp.linearCombination k
    fun j => j.casesOn 0 fun j => GenericVerma.lowerCoeff q s j • Finsupp.single j 1

/-- The shift `F e_j = e_(j+1)` on the sequences with finite support. -/
noncomputable def shiftF (k : Type*) [Field k] : Module.End k (ℕ →₀ k) :=
  Finsupp.linearCombination k fun j => Finsupp.single (j + 1) (1 : k)

theorem shiftE_zero : shiftE q s (Finsupp.single 0 1) = 0 :=
  (Finsupp.linearCombination_single k _ _).trans (smul_zero _)

theorem shiftE_succ (j : ℕ) : shiftE q s (Finsupp.single (j + 1) 1) =
    GenericVerma.lowerCoeff q s j • Finsupp.single j 1 := by
  rw [shiftE, Finsupp.linearCombination_single, one_smul]

theorem shiftF_single (j : ℕ) :
    shiftF k (Finsupp.single j 1) = Finsupp.single (j + 1) 1 := by
  rw [shiftF, Finsupp.linearCombination_single, one_smul]

theorem weight_div (j : ℕ) :
    (s * q ^ (-2 * (j : ℤ)))⁻¹ * (s * q ^ (-2 * ((j + 1 : ℕ) : ℤ))) = q ^ (-2 : ℤ) := by
  rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel, one_mul, ← zpow_neg, ← zpow_add]
  congr 1
  push_cast
  ring

/-- The action of `U_q(𝔰𝔩₂)` on the sequences with finite support for which `F` is the shift. -/
noncomputable def shiftRep :
    Uq k q (RootDatum.rootLattice CartanDatum.slTwo) →ₐ[k] Module.End k (ℕ →₀ k) :=
  Uq.liftRootLattice (fun _ => shiftE q s) (fun _ => shiftF k) (fun _ => GenericVerma.opK q s)
    (fun _ _ => rfl)
    (fun i j => by
      rw [GenericVerma.slTwo_cartan i j, GenericVerma.slTwo_d, pow_one]
      refine GenericVerma.end_ext fun j => ?_
      simp only [GenericVerma.opK, Units.inv_mk, Module.End.mul_apply, LinearMap.smul_apply,
        GenericVerma.opDiag_single, map_smul]
      rcases j with _ | j
      · simp only [shiftE_zero, map_zero, smul_zero]
      · have h : (s * q ^ (-2 * ((j + 1 : ℕ) : ℤ)))⁻¹ * (s * q ^ (-2 * (j : ℤ))) = q ^ (2 : ℤ) := by
          rw [← inv_inj, mul_inv, inv_inv, mul_comm, weight_div, zpow_neg]
        rw [shiftE_succ, map_smul, GenericVerma.opDiag_single, smul_smul, smul_smul, smul_smul,
          mul_right_comm, ← Units.val_mul, h])
    (fun i j => by
      rw [GenericVerma.slTwo_cartan i j, GenericVerma.slTwo_d, pow_one]
      refine GenericVerma.end_ext fun j => ?_
      simp only [GenericVerma.opK, Units.inv_mk, Module.End.mul_apply, LinearMap.smul_apply,
        GenericVerma.opDiag_single, map_smul, shiftF_single, smul_smul]
      rw [← Units.val_mul, weight_div])
    (fun i => by
      rw [GenericVerma.slTwo_d, pow_one]
      refine GenericVerma.end_ext fun j => ?_
      simp only [GenericVerma.opK, Units.inv_mk, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.mul_apply, GenericVerma.opDiag_single, shiftF_single, shiftE_succ, ← sub_smul,
        smul_smul]
      rcases j with _ | j
      · rw [shiftE_zero, map_zero, sub_zero]
        congr 1
        simp [GenericVerma.lowerCoeff, qInt, div_eq_inv_mul]
      · rw [shiftE_succ, map_smul, shiftF_single, ← sub_smul]
        congr 1
        exact_mod_cast GenericVerma.lowerCoeff_succ_sub q s j)
    (fun i j h => absurd (Subsingleton.elim i j) h)
    (fun i j h => absurd (Subsingleton.elim i j) h)
    (fun i j h => absurd (Subsingleton.elim i j) h)

end Published2.SlTwoVerma
