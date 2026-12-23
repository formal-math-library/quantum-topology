/-
Divided powers of the generators of a quantum group on the powers of a coordinate.
-/
import Canon.Lemmas.FurtherNotions.QuantumQuiver.WeightPieces
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeEntries
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Hom
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardActionVector
import Canon.QuantumGroup.QuantumQuiver.Action

/-!
# Divided powers on the powers of a coordinate

In a module algebra over Lusztig's quantum group, let `E_i` take `y` to `x`, and let `y x = v x y`
with `v = q ^ d_i`, as for neighbouring coordinates of a quantum space.  Then the divided powers of
`E_i` on the powers of `y`, and those of `F_i` on the powers of `x`, have Gaussian binomial
coefficients.

* `FurtherNotions.QuantumQuiver.act_E_pow`, `FurtherNotions.QuantumQuiver.act_F_pow`: the values.
* `FurtherNotions.QuantumQuiver.standard_E_pow`, `FurtherNotions.QuantumQuiver.standard_F_pow`: those of the
  standard action on the coordinates of an arrow, in `D_q(Mat(Q, d))`.
-/

open TensorProduct QuantumGroup Finset

noncomputable section

namespace FurtherNotions.QuantumQuiver

section Pow

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {A : Type*} [Ring A] [Algebra ℂ A]
  {M : Bialgebra.ModuleAlgebra ℂ (RestrictedUq G.latticeDatum ℂ q) A} {v : ℂˣ} {i : I} {x y : A}

/-- A commutation rule up to a scalar, for powers of the second factor. -/
theorem mul_pow_of_mul_eq_smul {c : ℂ} (h : y * x = c • (x * y)) (n : ℕ) :
    y * x ^ n = c ^ n • (x ^ n * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      ← mul_assoc, pow_succ]

/-- The `K_μ` on powers. -/
theorem act_K_pow {μ : Λ →+ ℤ} {c : ℂ}
    (h : M.act (RestrictedUq.K G.latticeDatum ℂ q μ) x = c • x) (n : ℕ) :
    M.act (RestrictedUq.K G.latticeDatum ℂ q μ) (x ^ n) = c ^ n • x ^ n := by
  induction n with
  | zero => rw [pow_zero, M.act_one, RestrictedUq.counit_K, pow_zero]
  | succ n ih => rw [pow_succ, act_K_mul, ih, h, smul_mul_smul_comm, pow_succ]

/-- **Divided powers of `E_i`** on the powers of `y`, which they take to `x`. -/
theorem act_E_pow (hv : v = q ^ G.cartan.d i) (hyx : y * x = (v : ℂ) • (x * y))
    (hKx : M.act (RestrictedUq.K G.latticeDatum ℂ q (G.latticeDatum.root i)) x = (v : ℂ) • x)
    (hKy : M.act (RestrictedUq.K G.latticeDatum ℂ q (G.latticeDatum.root i)) y = (↑v⁻¹ : ℂ) • y)
    (h1 : M.act (RestrictedUq.E G.latticeDatum ℂ q i 1) y = x)
    (h2 : ∀ n, M.act (RestrictedUq.E G.latticeDatum ℂ q i (n + 2)) y = 0) (r s : ℕ) :
    M.act (RestrictedUq.E G.latticeDatum ℂ q i r) (y ^ s) =
      QuantumGroup.qBinomial v s r • (x ^ r * y ^ (s - r)) := by
  subst hv
  induction s generalizing r with
  | zero =>
    rw [pow_zero, M.act_one, RestrictedUq.counit_E]
    rcases r with _ | r <;> simp
  | succ s ih =>
    rcases r with _ | r
    · simp [RestrictedUq.E_zero]
    rw [pow_succ', act_mul_of_comul M ((RestrictedUq.comul_E G.latticeDatum ℂ q i (r + 1)).trans
      (Finset.sum_congr rfl fun s _ => TensorProduct.smul_tmul' _ _ _)), Finset.sum_range_succ',
      Finset.sum_range_succ', Finset.sum_eq_zero fun t _ => by rw [map_smul, LinearMap.smul_apply,
        h2, smul_zero, zero_mul], zero_add]
    simp only [zero_add, h1, map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply, ih,
      RestrictedUq.E_zero, map_one, Module.End.one_apply, pow_zero, one_mul, Nat.sub_zero,
      zero_mul, one_smul, Nat.add_sub_cancel, pow_one, act_K_mul, act_K_pow hKx, act_K_pow hKy]
    generalize q ^ G.cartan.d i = v at *
    have e1 : ((↑v⁻¹ : ℂ) ^ r • x) * QuantumGroup.qBinomial v s r •
        (((v : ℂ) ^ r • x ^ r) * ((↑v⁻¹ : ℂ) ^ (s - r) • y ^ (s - r))) =
        (((v ^ (-((s : ℤ) - r)) : ℂˣ) : ℂ) * QuantumGroup.qBinomial v s r) •
          (x ^ (r + 1) * y ^ (s - r)) := by
      rcases lt_or_ge s r with h | h
      · simp [QuantumGroup.qBinomial_eq_zero_of_lt v h]
      · rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_smul_comm, smul_smul, ← mul_assoc x,
          ← pow_succ', ← Nat.cast_sub h, zpow_neg, zpow_natCast, ← inv_pow,
          Units.val_pow_eq_pow_val]
        congr 1
        have hv : (↑v⁻¹ : ℂ) ^ r * (v : ℂ) ^ r = 1 := by rw [← mul_pow, Units.inv_mul, one_pow]
        linear_combination (QuantumGroup.qBinomial v s r * (↑v⁻¹ : ℂ) ^ (s - r)) * hv
    have e2 : y * QuantumGroup.qBinomial v s (r + 1) • (x ^ (r + 1) * y ^ (s - (r + 1))) =
        (((v ^ ((r : ℤ) + 1) : ℂˣ) : ℂ) * QuantumGroup.qBinomial v s (r + 1)) •
          (x ^ (r + 1) * y ^ (s - r)) := by
      rcases lt_or_ge s (r + 1) with h | h
      · simp [QuantumGroup.qBinomial_eq_zero_of_lt v h]
      · rw [mul_smul_comm, ← mul_assoc, mul_pow_of_mul_eq_smul hyx, smul_mul_assoc, smul_smul,
          mul_assoc, ← pow_succ', show s - (r + 1) + 1 = s - r by omega, mul_comm]
        norm_cast
    rw [e1, e2, ← add_smul, add_comm, ← QuantumGroup.qBinomial_succ_succ', Nat.add_sub_add_right]

/-- **Divided powers of `F_i`** on the powers of `x`, which they take to `y`. -/
theorem act_F_pow (hv : v = q ^ G.cartan.d i) (hyx : y * x = (v : ℂ) • (x * y))
    (hKx : M.act (RestrictedUq.K G.latticeDatum ℂ q (-G.latticeDatum.root i)) x = (↑v⁻¹ : ℂ) • x)
    (h1 : M.act (RestrictedUq.F G.latticeDatum ℂ q i 1) x = y)
    (h2 : ∀ n, M.act (RestrictedUq.F G.latticeDatum ℂ q i (n + 2)) x = 0) (r s : ℕ) :
    M.act (RestrictedUq.F G.latticeDatum ℂ q i r) (x ^ s) =
      QuantumGroup.qBinomial v s r • (x ^ (s - r) * y ^ r) := by
  subst hv
  induction s generalizing r with
  | zero =>
    rw [pow_zero, M.act_one, RestrictedUq.counit_F]
    rcases r with _ | r <;> simp
  | succ s ih =>
    rcases r with _ | r
    · simp [RestrictedUq.F_zero]
    rw [pow_succ', act_mul_of_comul M ((RestrictedUq.comul_F G.latticeDatum ℂ q i (r + 1)).trans
      (Finset.sum_congr rfl fun s _ => TensorProduct.smul_tmul' _ _ _)), Finset.sum_range_succ',
      Finset.sum_range_succ', Finset.sum_eq_zero fun t _ => by rw [map_smul, LinearMap.smul_apply,
        map_mul, Module.End.mul_apply, act_pow_of_smul hKx, map_smul, h2, smul_zero, smul_zero,
        zero_mul], zero_add]
    simp only [zero_add, h1, map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply, ih,
      RestrictedUq.F_zero, Nat.sub_zero, act_pow_of_smul hKx, zero_mul, one_smul,
      Nat.add_sub_cancel, pow_zero, one_mul]
    generalize q ^ G.cartan.d i = v at *
    have e1 : ((v : ℂ) ^ r • (↑v⁻¹ : ℂ) ^ r • y) * QuantumGroup.qBinomial v s r •
        (x ^ (s - r) * y ^ r) =
        (((v ^ ((s : ℤ) - r) : ℂˣ) : ℂ) * QuantumGroup.qBinomial v s r) •
          (x ^ (s - r) * y ^ (r + 1)) := by
      rcases lt_or_ge s r with h | h
      · simp [QuantumGroup.qBinomial_eq_zero_of_lt v h]
      · rw [smul_smul, ← mul_pow, Units.mul_inv, one_pow, one_smul, mul_smul_comm, ← mul_assoc,
          mul_pow_of_mul_eq_smul hyx, smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ', mul_comm,
          ← Nat.cast_sub h, zpow_natCast, Units.val_pow_eq_pow_val]
    have e2 : ((↑v⁻¹ : ℂ) ^ (r + 1) • x) * QuantumGroup.qBinomial v s (r + 1) •
        (x ^ (s - (r + 1)) * y ^ (r + 1)) =
        (((v ^ (-((r : ℤ) + 1)) : ℂˣ) : ℂ) * QuantumGroup.qBinomial v s (r + 1)) •
          (x ^ (s - r) * y ^ (r + 1)) := by
      rcases lt_or_ge s (r + 1) with h | h
      · simp [QuantumGroup.qBinomial_eq_zero_of_lt v h]
      · rw [smul_mul_smul_comm, ← mul_assoc, ← pow_succ', show s - (r + 1) + 1 = s - r by omega,
          zpow_neg, ← inv_zpow]
        norm_cast
    rw [e1, e2, ← add_smul, add_comm (_ * _), ← QuantumGroup.qBinomial_succ_succ,
      Nat.add_sub_add_right]

end Pow

section Standard

open SourceTargetQuiver QuantumGroup.ReductiveDatum QuantumGroup.QuiverFrobenius

universe u v

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}
  {q : ℂˣ} {ρ : QuantumGlModuleAlgebra q d (QuantumQuiverAlgebra q Q d)}

/-- Two entries in one column of the matrix of an arrow between different vertices. -/
theorem gen_mul_gen_of_lt (x : Q.I₁ ⊕ Q.I₁) (hx : Q.doubledSource x ≠ Q.doubledTarget x)
    {i j : Fin (d (Q.doubledSource x))} (hij : i < j) (a : Fin (d (Q.doubledTarget x))) :
    QuantumQuiverAlgebra.gen q Q d x j a * QuantumQuiverAlgebra.gen q Q d x i a =
      (q : ℂ) • (QuantumQuiverAlgebra.gen q Q d x i a * QuantumQuiverAlgebra.gen q Q d x j a) := by
  have hfam := isQuiverFamily_gen (q := q) (Q := Q) (d := d)
  rcases x with e | e
  · exact exch_same_col (hfam.edge e hx).xx hij a
  · exact exch_same_col (hfam.edge e (Ne.symm hx)).dd hij a

/-- The `K` of a root on an entry of the matrix of an arrow between different vertices. -/
theorem act_K_root_gen (hρ : IsStandardAction (QuantumQuiverAlgebra.gen q Q d) ρ)
    (x : Q.I₁ ⊕ Q.I₁) (hx : Q.doubledSource x ≠ Q.doubledTarget x)
    (p : Fin (d (Q.doubledSource x) - 1)) (i : Fin (d (Q.doubledSource x)))
    (a : Fin (d (Q.doubledTarget x))) (n : ℤ) :
    (ρ.atVertex (Q.doubledSource x)).act
        (RestrictedUq.K _ ℂ q (n • (gl (d (Q.doubledSource x))).latticeDatum.root p))
        (QuantumQuiverAlgebra.gen q Q d x i a) =
      ((q ^ (n * ((if i = lowIdx p then 1 else 0) - if i = highIdx p then 1 else 0)) : ℂˣ) : ℂ) •
        QuantumQuiverAlgebra.gen q Q d x i a := by
  rw [hρ.act_K, vertexWeight, vertexWeight, dif_pos rfl, dif_neg (Ne.symm hx), sub_zero,
    latticeDatum_gl_root, AddMonoidHom.smul_apply, smul_eq_mul, Fin.cast_eq_self, coroot_single]

/-- **The standard action on coordinates.** For an arrow between different vertices, the entries of
a column of its matrix `X` are coordinates of a quantum space, and
`E_p^(r) x_(p+1)^s = [s choose r] x_p^r x_(p+1)^(s - r)`. -/
theorem standard_E_pow (hρ : IsStandardAction (QuantumQuiverAlgebra.gen q Q d) ρ)
    (x : Q.I₁ ⊕ Q.I₁) (hx : Q.doubledSource x ≠ Q.doubledTarget x)
    (p : Fin (d (Q.doubledSource x) - 1)) (a : Fin (d (Q.doubledTarget x))) (r s : ℕ) :
    (ρ.atVertex (Q.doubledSource x)).act (RestrictedUq.E _ ℂ q p r)
        (QuantumQuiverAlgebra.gen q Q d x (highIdx p) a ^ s) =
      QuantumGroup.qBinomial q s r • (QuantumQuiverAlgebra.gen q Q d x (lowIdx p) a ^ r *
        QuantumQuiverAlgebra.gen q Q d x (highIdx p) a ^ (s - r)) := by
  have hlt : lowIdx p < highIdx p := Fin.lt_def.2 (Nat.lt_succ_self _)
  refine act_E_pow (v := q) (by simp [cartan_d_gl]) (gen_mul_gen_of_lt x hx hlt a) ?_ ?_ ?_ ?_ r s
  · simpa [hlt.ne] using act_K_root_gen hρ x hx p (lowIdx p) a 1
  · simpa [hlt.ne'] using act_K_root_gen hρ x hx p (highIdx p) a 1
  · rw [hρ.act_E, dif_pos ⟨rfl, rfl⟩, dif_neg fun h => hx h.1.symm, add_zero, vertexWeight,
      dif_neg (Ne.symm hx), neg_zero, zpow_zero, Units.val_one, one_smul]
    rfl
  · rintro (_ | n)
    · rw [hρ.act_E_two, dif_neg fun h => hx h.2.1.symm]
    · exact (hρ.act_high _ _ _ _ _ _ (by omega)).1

/-- `F_p^(r) x_p^s = [s choose r] x_p^(s - r) x_(p+1)^r`. -/
theorem standard_F_pow (hρ : IsStandardAction (QuantumQuiverAlgebra.gen q Q d) ρ)
    (x : Q.I₁ ⊕ Q.I₁) (hx : Q.doubledSource x ≠ Q.doubledTarget x)
    (p : Fin (d (Q.doubledSource x) - 1)) (a : Fin (d (Q.doubledTarget x))) (r s : ℕ) :
    (ρ.atVertex (Q.doubledSource x)).act (RestrictedUq.F _ ℂ q p r)
        (QuantumQuiverAlgebra.gen q Q d x (lowIdx p) a ^ s) =
      QuantumGroup.qBinomial q s r • (QuantumQuiverAlgebra.gen q Q d x (lowIdx p) a ^ (s - r) *
        QuantumQuiverAlgebra.gen q Q d x (highIdx p) a ^ r) := by
  have hlt : lowIdx p < highIdx p := Fin.lt_def.2 (Nat.lt_succ_self _)
  refine act_F_pow (v := q) (by simp [cartan_d_gl]) (gen_mul_gen_of_lt x hx hlt a) ?_ ?_ ?_ r s
  · simpa [hlt.ne] using act_K_root_gen hρ x hx p (lowIdx p) a (-1)
  · rw [hρ.act_F, dif_pos ⟨rfl, rfl⟩, dif_neg fun h => hx h.1.symm, add_zero]
    rfl
  · rintro (_ | n)
    · rw [hρ.act_F_two, dif_neg fun h => hx h.2.1.symm]
    · exact (hρ.act_high _ _ _ _ _ _ (by omega)).2

end Standard

end FurtherNotions.QuantumQuiver

end
