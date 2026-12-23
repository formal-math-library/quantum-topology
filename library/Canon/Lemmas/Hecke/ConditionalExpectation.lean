import Canon.Lemmas.Hecke.Induced

/-!
# The conditional expectation of the Hecke algebra tower

For a parameter `z`, the map `eps z m` from the Hecke algebra with `m + 1` generators to the one
with `m` generators is linear over the smaller algebra on both sides, restricts to the identity
on it and sends the top generator to `z`.  It is read off from the coordinates of
`Canon.Lemmas.Hecke.Induced`.
-/

namespace HeckeAlgebraB

namespace Induced

variable {R : Type*} [CommRing R] {a b : R}

/-- Slot operators commute with right multiplication of all slots by a fixed element. -/
theorem Lraw_mul_right (m j : ℕ) (v : ℕ → HeckeAlgebraB R a b (m + 1))
    (h : HeckeAlgebraB R a b (m + 1)) :
    Lraw m j (fun q => v q * h) = fun q => Lraw m j v q * h := by
  funext q
  rcases lt_trichotomy q j with hq | rfl | hq
  · rw [Lraw_lt hq, Lraw_lt hq, mul_assoc]
  · rw [Lraw_self, Lraw_self, add_mul, smul_mul_assoc]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hq) with rfl | hq'
    · rw [Nat.succ_eq_add_one, Lraw_succ, Lraw_succ, smul_mul_assoc]
    · rw [Lraw_gt hq', Lraw_gt hq', mul_assoc]

/-- Right multiplication of all slots of a family by a fixed element. -/
def rmul (m : ℕ) (h : HeckeAlgebraB R a b (m + 1)) :
    M0 (R := R) (a := a) (b := b) m →ₗ[R] M0 (R := R) (a := a) (b := b) m where
  toFun v := ⟨fun q => (v : ℕ → HeckeAlgebraB R a b (m + 1)) q * h, fun q hq => by
    show (v : ℕ → HeckeAlgebraB R a b (m + 1)) q * h = 0
    rw [v.2 q hq, zero_mul]⟩
  map_add' v w := by
    apply Subtype.ext
    funext q
    simp [add_mul]
  map_smul' r v := by
    apply Subtype.ext
    funext q
    simp

/-- The slots of `rmul m h v`. -/
theorem rmul_coe (m : ℕ) (h : HeckeAlgebraB R a b (m + 1)) (v : M0 (R := R) (a := a) (b := b) m) :
    ((rmul m h v : M0 m) : ℕ → HeckeAlgebraB R a b (m + 1)) =
      fun q => (v : ℕ → HeckeAlgebraB R a b (m + 1)) q * h := rfl

/-- The representation `rho` commutes with right multiplication of the slots. -/
theorem rho_rmul (m : ℕ) (u : HeckeAlgebraB R a b (m + 1 + 1)) (h : HeckeAlgebraB R a b (m + 1))
    (v : M0 (R := R) (a := a) (b := b) m) : rho m u (rmul m h v) = rmul m h (rho m u v) := by
  induction u using induction_gen generalizing v with
  | h1 => simp
  | hadd x y hx hy => simp [hx, hy]
  | hsmul r x hx => simp [hx]
  | hmul i hi x hx =>
    rw [map_mul, Module.End.mul_apply, hx, Module.End.mul_apply]
    apply Subtype.ext
    rw [rho_gen (by omega), rmul_coe, Lraw_mul_right, rmul_coe, rho_gen (by omega)]

/-- Coordinates of a product with an element of the smaller algebra on the right. -/
theorem psi_mul_up (m : ℕ) (u : HeckeAlgebraB R a b (m + 1 + 1)) (h : HeckeAlgebraB R a b (m + 1)) :
    psi m (u * up m h) = rmul m h (psi m u) := by
  have h0 : rho m (up m h) (e0 m) = rmul m h (e0 m) := by
    apply Subtype.ext
    rw [rho_up_e0, rmul_coe]
    funext q
    rcases eq_or_ne q (m + 1) with rfl | hq
    · simp [e0]
    · simp [e0, hq]
  rw [psi_apply, map_mul, Module.End.mul_apply, h0, rho_rmul, psi_apply]

/-- The weighted sum `∑ p ≤ m, cw m p * v p` of the first `m + 1` slots of a family. -/
def Dsum (m : ℕ) : (ℕ → HeckeAlgebraB R a b (m + 1)) →ₗ[R] HeckeAlgebraB R a b (m + 1) where
  toFun v := ∑ p ∈ Finset.range (m + 1), cw m p * v p
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r v := by simp [Finset.smul_sum]

/-- `Dsum`, unfolded. -/
theorem Dsum_apply (m : ℕ) (v : ℕ → HeckeAlgebraB R a b (m + 1)) :
    Dsum m v = ∑ p ∈ Finset.range (m + 1), cw m p * v p := rfl

/-- `Dsum` intertwines a slot operator below the top with left multiplication. -/
theorem Dsum_Lraw {m i : ℕ} (hi : i < m) (v : ℕ → HeckeAlgebraB R a b (m + 1)) :
    Dsum m (Lraw m i v) = gen m i * Dsum m v := by
  rw [Dsum_apply, Dsum_apply]
  refine Eq.trans ?_ (Finset.mul_sum _ _ _).symm
  refine sum_eq_of_pair (j := i) (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega))
    (fun q hq h1 h2 => ?_) ?_
  · have hq' : q < m + 1 := Finset.mem_range.1 hq
    rcases Nat.lt_or_ge q i with h | h
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      rw [Lraw_lt h, Nat.add_sub_cancel, ← mul_assoc, ← mul_assoc,
        gen_succ_mul_cw (by omega) (by omega)]
    · rw [Lraw_gt (by omega), ← mul_assoc, ← mul_assoc, gen_mul_cw_of_lt (by omega)]
  · rw [Lraw_self, Lraw_succ, ← mul_assoc, ← mul_assoc, gen_mul_cw_self hi, gen_mul_cw_succ hi,
      mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
    abel

/-- `Dsum` commutes with right multiplication of the slots. -/
theorem Dsum_mul_right (m : ℕ) (v : ℕ → HeckeAlgebraB R a b (m + 1))
    (h : HeckeAlgebraB R a b (m + 1)) : Dsum m (fun q => v q * h) = Dsum m v * h := by
  rw [Dsum_apply, Dsum_apply]
  refine Eq.trans ?_ (Finset.sum_mul _ _ _).symm
  exact Finset.sum_congr rfl fun q _ => (mul_assoc _ _ _).symm

/-- The conditional expectation from the Hecke algebra with `m + 1` generators to the one with
`m` generators, with parameter `z`: the last coordinate plus `z` times the weighted sum of the
other coordinates. -/
def eps (z : R) (m : ℕ) : HeckeAlgebraB R a b (m + 1 + 1) →ₗ[R] HeckeAlgebraB R a b (m + 1) where
  toFun u := (psi m u : ℕ → HeckeAlgebraB R a b (m + 1)) (m + 1) +
    z • Dsum m (psi m u : ℕ → HeckeAlgebraB R a b (m + 1))
  map_add' u v := by
    simp only [map_add, Submodule.coe_add, Pi.add_apply, smul_add]
    abel
  map_smul' r u := by
    simp only [map_smul, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_add]
    rw [smul_comm z r]

/-- `eps`, unfolded. -/
theorem eps_apply (z : R) (m : ℕ) (u : HeckeAlgebraB R a b (m + 1 + 1)) :
    eps z m u = (psi m u : ℕ → HeckeAlgebraB R a b (m + 1)) (m + 1) +
      z • Dsum m (psi m u : ℕ → HeckeAlgebraB R a b (m + 1)) := rfl

/-- The conditional expectation is linear over the smaller algebra on the right. -/
theorem eps_mul_up (z : R) (m : ℕ) (u : HeckeAlgebraB R a b (m + 1 + 1))
    (h : HeckeAlgebraB R a b (m + 1)) : eps z m (u * up m h) = eps z m u * h := by
  rw [eps_apply, eps_apply, psi_mul_up, rmul_coe, Dsum_mul_right, add_mul, smul_mul_assoc]

/-- An element of the smaller algebra acts on the last slot and on `Dsum` by left
multiplication. -/
theorem rho_up_last_Dsum (m : ℕ) (x : HeckeAlgebraB R a b (m + 1))
    (w : M0 (R := R) (a := a) (b := b) m) :
    ((rho m (up m x) w : M0 m) : ℕ → HeckeAlgebraB R a b (m + 1)) (m + 1) =
        x * (w : ℕ → HeckeAlgebraB R a b (m + 1)) (m + 1) ∧
      Dsum m ((rho m (up m x) w : M0 m) : ℕ → HeckeAlgebraB R a b (m + 1)) =
        x * Dsum m (w : ℕ → HeckeAlgebraB R a b (m + 1)) := by
  induction x using induction_gen generalizing w with
  | h1 => simp
  | hadd x y hx hy => simp [(hx w).1, (hx w).2, (hy w).1, (hy w).2, add_mul]
  | hsmul r x hx => simp [(hx w).1, (hx w).2]
  | hmul i hi x hx =>
    rw [map_mul, map_mul, Module.End.mul_apply, up_gen hi, rho_gen (by omega), Lraw_gt (by omega),
      Dsum_Lraw hi, (hx w).1, (hx w).2, mul_assoc, mul_assoc]
    exact ⟨rfl, rfl⟩

/-- The conditional expectation is linear over the smaller algebra on the left. -/
theorem eps_up_mul (z : R) (m : ℕ) (x : HeckeAlgebraB R a b (m + 1))
    (u : HeckeAlgebraB R a b (m + 1 + 1)) : eps z m (up m x * u) = x * eps z m u := by
  have h := rho_up_last_Dsum m x (psi m u)
  rw [eps_apply, eps_apply, psi_apply, map_mul, Module.End.mul_apply, ← psi_apply, h.1, h.2,
    mul_add, mul_smul_comm]

/-- The conditional expectation of `1` is `1`. -/
theorem eps_one (z : R) (m : ℕ) :
    eps z m (1 : HeckeAlgebraB R a b (m + 1 + 1)) = 1 := by
  rw [eps_apply, psi_apply, map_one, Module.End.one_apply, Dsum_apply]
  have : ∑ p ∈ Finset.range (m + 1),
      cw m p * ((e0 m : M0 (R := R) (a := a) (b := b) m) : ℕ → HeckeAlgebraB R a b (m + 1)) p = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have := Finset.mem_range.1 hp
    have hp' : p ≠ m + 1 := by omega
    simp [e0, hp']
  rw [this]
  simp [e0]

/-- The conditional expectation restricts to the identity on the smaller algebra. -/
theorem eps_up (z : R) (m : ℕ) (x : HeckeAlgebraB R a b (m + 1)) : eps z m (up m x) = x := by
  have := eps_up_mul z m x 1
  rwa [mul_one, eps_one, mul_one] at this

/-- The conditional expectation of the top generator is `z`. -/
theorem eps_gen (z : R) (m : ℕ) :
    eps z m (gen (m + 1) m : HeckeAlgebraB R a b (m + 1 + 1)) = z • 1 := by
  have h1 : ((psi m (gen (m + 1) m) : M0 (R := R) (a := a) (b := b) m) :
      ℕ → HeckeAlgebraB R a b (m + 1)) = (Pi.single m 1 : ℕ → HeckeAlgebraB R a b (m + 1)) := by
    rw [psi_apply, rho_gen (le_refl _)]
    exact Lraw_single_succ m m 1
  rw [eps_apply, h1, Dsum_apply, Finset.sum_eq_single m]
  · simp [cw_of_le]
  · intro p _ hp
    simp [hp]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- The conditional expectation of a product through the top generator. -/
theorem eps_mid (z : R) (m : ℕ) (x y : HeckeAlgebraB R a b (m + 1)) :
    eps z m (up m x * gen (m + 1) m * up m y) = z • (x * y) := by
  rw [eps_mul_up, eps_up_mul, eps_gen, mul_smul_comm, mul_one, smul_mul_assoc]

end Induced

end HeckeAlgebraB
