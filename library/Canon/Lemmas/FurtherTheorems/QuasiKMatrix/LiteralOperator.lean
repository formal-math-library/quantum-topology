/-
Lusztig's operators with the condition on the sum as Balagović and Kolb print it.
-/
import Canon.Lemmas.FurtherNotions.Namesakes.QuantumCompletion

/-!
# The printed condition on the sum for `T_i`

Lusztig's operator `T_i` is given on a vector of weight `λ` by a sum of terms
`(-1)^b q_i^(b - a c) E_i^(a) F_i^(b) E_i^(c)` over the natural numbers with `-a + b - c = λ(h_i)`.
Balagović and Kolb print the condition `a - b + c = λ(h_i)`.  With it the operators are not
invertible: for every `i` all terms vanish on some vector other than zero.
-/

universe u

namespace FurtherTheorems.QuasiKMatrix

open QuantumGroup
open RootDatum (rootLattice)

variable {I : Type*} {C : CartanDatum I} {k : Type u} [Field k] {q : kˣ}

/-- On a vector that `E_i` kills and whose weight at `i` is an integer, the operator
`E_i ^ m F_i ^ b` vanishes for `b < m`. -/
theorem E_pow_smul_F_pow_smul_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {V : Type*}
    [AddCommGroup V] [Module k V] [Module (Uq k q (rootLattice C)) V]
    [IsScalarTower k (Uq k q (rootLattice C)) V] {v : V} {x : I → ℤ}
    (hK : ∀ μ, Uq.K k q (rootLattice C) μ • v = ((q ^ C.weight x μ : kˣ) : k) • v) {i : I}
    (hE : Uq.E k q (rootLattice C) i • v = 0) {b m : ℕ} (h : b < m) :
    Uq.E k q (rootLattice C) i ^ m • Uq.F k q (rootLattice C) i ^ b • v = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
  clear h
  induction b generalizing m with
  | zero => rw [pow_zero, one_smul, pow_succ, mul_smul, hE, smul_zero]
  | succ b ih =>
    rw [pow_succ (Uq.E k q (rootLattice C) i), mul_smul, Uq.E_smul_F_pow_succ_smul hK hE
      (val_pow_sub_inv_ne_zero hq (C.d_pos i)) (LatticeDatum.weight_rootLattice_root C x i),
      smul_comm, Nat.add_right_comm, ih, smul_zero]

/-- On a vector that `E_i` kills and whose weight at `i` is a positive integer `n`, all terms
`E_i^(a) F_i^(b) E_i^(c)` with `a - b + c = n` vanish. -/
theorem dividedPowerB_smul_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {V : Type*}
    [AddCommGroup V] [Module k V] [Module (Uq k q (rootLattice C)) V]
    [IsScalarTower k (Uq k q (rootLattice C)) V] {v : V} {x : I → ℤ}
    (hK : ∀ μ, Uq.K k q (rootLattice C) μ • v = ((q ^ C.weight x μ : kˣ) : k) • v) {i : I}
    (hE : Uq.E k q (rootLattice C) i • v = 0) (hx : 0 < x i) {a b c : ℕ}
    (h : (a : ℤ) - b + c = x i) :
    (dividedPowerB (q ^ C.d i) (Uq.E k q (rootLattice C) i) a *
      dividedPowerB (q ^ C.d i) (Uq.F k q (rootLattice C) i) b *
      dividedPowerB (q ^ C.d i) (Uq.E k q (rootLattice C) i) c) • v = 0 := by
  simp only [dividedPowerB, smul_mul_assoc, mul_smul_comm, smul_assoc, mul_smul]
  rcases c with - | c
  · rw [pow_zero, one_smul, E_pow_smul_F_pow_smul_eq_zero hq hK hE (by omega)]
    simp only [smul_zero]
  · rw [pow_succ (Uq.E k q (rootLattice C) i) c, mul_smul, hE]
    simp only [smul_zero]

variable [Fintype I] [hfin : Fact C.IsFiniteType] [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- **Read literally, this condition fails for `T_i`**: with it the sum is zero at some non-zero weight
vector of some object of `O_int`, term by term, so that no `T_i` would be invertible. -/
theorem exists_ne_zero_forall_literal (i : I) :
    ∃ (M : OIntRep C q) (x : I → ℤ), ∃ v ∈ M.weightPiece x, v ≠ 0 ∧
      ∀ a b c : ℕ, (a : ℤ) - b + c = x i →
        M.ρ (dividedPowerB (q ^ C.d i) (Uq.E k q (rootLattice C) i) a *
          dividedPowerB (q ^ C.d i) (Uq.F k q (rootLattice C) i) b *
          dividedPowerB (q ^ C.d i) (Uq.E k q (rootLattice C) i) c) v = 0 := by
  have h1 : C.IsDominant fun _ => 1 := fun _ => zero_le_one
  obtain ⟨M, φ, hφ⟩ := FurtherNotions.QuantumCompletion.exists_isRepHom_equiv (C := C) (q := q) ⟨_, h1⟩
  let w := simpleVac q (rootLattice C) (C.weight fun _ => (1 : ℤ))
  have hφ' : ∀ u, M.ρ u (φ w) = φ (u • w) := fun u => (LinearMap.congr_fun (hφ u) w).symm
  have hK := K_smul_simpleVac q (rootLattice C) (C.weight fun _ => (1 : ℤ))
  exact ⟨M, fun _ => 1, φ w,
    fun μ => (hφ' _).trans ((congrArg φ (hK μ)).trans (map_smul φ _ w)),
    (map_ne_zero_iff φ φ.injective).2 (simpleVac_ne_zero _ _ _),
    fun a b c h => (hφ' _).trans ((congrArg φ (dividedPowerB_smul_eq_zero hq.out hK
      (E_smul_simpleVac q _ _ i) zero_lt_one h)).trans (map_zero φ))⟩

end FurtherTheorems.QuasiKMatrix
