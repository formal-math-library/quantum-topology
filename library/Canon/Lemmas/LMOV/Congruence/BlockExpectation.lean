/-
The conditional expectation of the crossing of two bundles over the top bundle.
-/
import Canon.Lemmas.LMOV.Congruence.Basic

/-!
# The conditional expectation over a whole bundle of strands

The composite of the conditional expectations over the top `k` of `m + k + 1` strands sends the
crossing of the first `m + 1` strands with the top `k` to `c₊ ^ k` times the `k`-th power of the
product `C` of the crossings of the first strands, and its inverse to `c₋ ^ k` times the inverse
power: here `c₊ = s⁻¹ p` and `c₋ = s⁻¹ p - z` are the values of a crossing and of its inverse.
For two bundles of `n` strands `C ^ n` is the full twist; with `p = 0` the crossing of the bundles
goes to `0` and its inverse to `(-z) ^ n` times the inverse full twist.

## Main results

* `LMOV.Congruence.blockEps_slot_mul`, `LMOV.Congruence.blockEps_mul_slot`,
  `LMOV.Congruence.stdTrace_blockEps`: the properties of an expectation.
* `LMOV.Congruence.topEps_bundleCross`, `LMOV.Congruence.topEps_bundleCross_inv`.
* `LMOV.Congruence.blockEps_zero_bundleCross`, `LMOV.Congruence.blockEps_zero_bundleCross_inv`.
-/

noncomputable section

namespace LMOV.Congruence

open HeckeAlgebraB HeckeAlgebraB.Induced Braid Braid.BraidGroup

section Tower

variable {R : Type*} [CommRing R] {a b : R}

/-- The composite of the conditional expectations over the top `k` of `m + k + 1` strands. -/
def topEps (p : R) (m : ℕ) :
    (k : ℕ) → HeckeAlgebraB R a b (m + k + 1) →ₗ[R] HeckeAlgebraB R a b (m + 1)
  | 0 => LinearMap.id
  | k + 1 => (topEps p m k).comp (eps p (m + k))

/-- The composite over one strand more. -/
theorem topEps_succ (p : R) (m k : ℕ) (u : HeckeAlgebraB R a b (m + k + 1 + 1)) :
    topEps p m (k + 1) u = topEps p m k (eps p (m + k) u) := rfl

/-- The tower map to one strand more factors through `up`. -/
theorem incl_eq_up (m k : ℕ) (x : HeckeAlgebraB R a b (m + 1)) :
    incl a b (show m + 1 ≤ m + k + 1 + 1 by omega) x =
      up (m + k) (incl a b (show m + 1 ≤ m + k + 1 by omega) x) := by
  rw [up, incl_incl]

/-- The composite is linear over the lower strands on the left. -/
theorem topEps_incl_mul (p : R) (m : ℕ) :
    ∀ (k : ℕ) (x : HeckeAlgebraB R a b (m + 1)) (u : HeckeAlgebraB R a b (m + k + 1)),
      topEps p m k (incl a b (show m + 1 ≤ m + k + 1 by omega) x * u) = x * topEps p m k u
  | 0, x, u => by
    show incl a b _ x * u = x * u
    rw [incl_refl_apply]
  | k + 1, x, u => by
    rw [topEps_succ, topEps_succ]
    refine (congrArg (fun y => topEps p m k (eps p (m + k) (y * u))) (incl_eq_up m k x)).trans ?_
    rw [eps_up_mul, topEps_incl_mul p m k]

/-- The composite is linear over the lower strands on the right. -/
theorem topEps_mul_incl (p : R) (m : ℕ) :
    ∀ (k : ℕ) (u : HeckeAlgebraB R a b (m + k + 1)) (x : HeckeAlgebraB R a b (m + 1)),
      topEps p m k (u * incl a b (show m + 1 ≤ m + k + 1 by omega) x) = topEps p m k u * x
  | 0, u, x => by
    show u * incl a b _ x = u * x
    rw [incl_refl_apply]
  | k + 1, u, x => by
    rw [topEps_succ, topEps_succ]
    refine (congrArg (fun y => topEps p m k (eps p (m + k) (u * y))) (incl_eq_up m k x)).trans ?_
    rw [eps_mul_up, topEps_mul_incl p m k]

/-- The composite preserves the trace. -/
theorem family_topEps (p : R) (m : ℕ) :
    ∀ (k : ℕ) (u : HeckeAlgebraB R a b (m + k + 1)),
      family p (m + 1) (topEps p m k u) = family p (m + k + 1) u
  | 0, _ => rfl
  | k + 1, u => by
    rw [topEps_succ, family_topEps p m k]
    exact (trGen_succ p (m + k) u).symm

/-- A slot on the first strands is the tower map. -/
theorem slot_zero_eq_tower {N l : ℕ} (h : l ≤ N) (x : HeckeAlgebraB R a b l) :
    slot a b N 0 x = incl a b h x := by
  rw [slot_of_le a b (show 0 + l ≤ N by omega)]
  refine DFunLike.congr_fun (algHom_ext a b
    (f := (incl a b (show 0 + l ≤ N by omega)).comp (shift a b 0)) (g := incl a b h)
    fun i => ?_) x
  rw [AlgHom.comp_apply, shift_T, incl_T, incl_T]
  exact congrArg (T a b) (Fin.ext (by simp))

end Tower

variable {R : Type*} [CommRing R] (s : Rˣ)

/-- The value `c₊ = s⁻¹ p` of a positive crossing. -/
def crossValue (p : R) : R := ((s⁻¹ : Rˣ) : R) * p

/-- The value `c₋ = s⁻¹ p - z` of a negative crossing. -/
def crossInvValue (p : R) : R := crossValue s p - skeinZ s

/-- The crossing of a generator. -/
theorem crossHom_σNat {N k : ℕ} (h : k < N - 1) :
    (crossHom s N (σNat N k) : Hk s N) = ((s⁻¹ : Rˣ) : R) • T _ _ (⟨k, h⟩ : Fin (N - 1)) := by
  rw [σNat_of_lt h, crossHom, BraidGroup.lift_σ]
  rfl

/-- The inverse crossing is the crossing minus `z`. -/
theorem crossHom_σNat_inv {N k : ℕ} (h : k < N - 1) :
    ((crossHom s N (σNat N k))⁻¹ : (Hk s N)ˣ).val =
      (crossHom s N (σNat N k) : Hk s N) - skeinZ s • 1 := by
  rw [crossHom_σNat s h, σNat_of_lt h, crossHom, BraidGroup.lift_σ]
  show ((s * (s ^ 2)⁻¹ : Rˣ) : R) • (T _ _ _ - (((s ^ 2 : Rˣ) : R) - 1) • (1 : Hk s N)) = _
  have h1 : s * (s ^ 2)⁻¹ = s⁻¹ := by rw [pow_two, mul_inv_rev, mul_inv_cancel_left]
  have h2 : ((s⁻¹ : Rˣ) : R) * (((s ^ 2 : Rˣ) : R) - 1) = skeinZ s := by
    rw [skeinZ, mul_sub, mul_one, pow_two, ← Units.val_mul, inv_mul_cancel_left]
  rw [h1, smul_sub, smul_smul, h2]

/-- The braids in the Hecke algebras commute with adding a strand. -/
theorem incl_crossHom (N : ℕ) (β : BraidGroup N) :
    incl _ _ (Nat.le_succ N) (crossHom s N β : Hk s N) =
      (crossHom s (N + 1) (inclSucc N β) : Hk s (N + 1)) := by
  have h : (Units.map
      ((incl _ _ (Nat.le_succ N) : Hk s N →ₐ[R] Hk s (N + 1)) : Hk s N →* Hk s (N + 1))).comp
        (crossHom s N) = (crossHom s (N + 1)).comp (inclSucc N) :=
    BraidGroup.hom_ext fun i => Units.ext (by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Units.coe_map, ← σNat_val i,
        inclSucc_σNat i.isLt, crossHom_σNat s i.isLt,
        crossHom_σNat s (show i.val < N + 1 - 1 by omega)]
      show incl _ _ _ (((s⁻¹ : Rˣ) : R) • T _ _ i) = _
      rw [map_smul, incl_T]
      rfl)
  exact congrArg (fun f : BraidGroup N →* (Hk s (N + 1))ˣ => (f β : Hk s (N + 1))) h

/-- The ascending products of the first strands in a larger algebra. -/
theorem incl_crossHom_ascProd {n N k : ℕ} (hn : n ≤ N) (hk : k ≤ n - 1) :
    incl _ _ hn (crossHom s n (Garside.ascProd (σNat n) k) : Hk s n) =
      (crossHom s N (Garside.ascProd (σNat N) k) : Hk s N) := by
  induction k with
  | zero => simp [Garside.ascProd_zero]
  | succ k ih =>
    rw [Garside.ascProd_succ, Garside.ascProd_succ, map_mul, map_mul, Units.val_mul,
      Units.val_mul, map_mul, ih (by omega), crossHom_σNat s (show k < n - 1 by omega),
      crossHom_σNat s (show k < N - 1 by omega), map_smul, incl_T]
    rfl

/-- The tower map between equal numbers of strands on a crossing of bundles. -/
theorem incl_bundleCross {n N : ℕ} (h : n = N) (j l : ℕ) :
    incl _ _ h.le (bundleCross s n j l : Hk s n) = (bundleCross s N j l : Hk s N) := by
  subst h
  rw [incl_refl_apply]

/-- The tower map between equal numbers of strands on an inverse crossing of bundles. -/
theorem incl_bundleCross_inv {n N : ℕ} (h : n = N) (j l : ℕ) :
    incl _ _ h.le ((bundleCross s n j l)⁻¹ : (Hk s n)ˣ).val =
      ((bundleCross s N j l)⁻¹ : (Hk s N)ˣ).val := by
  subst h
  rw [incl_refl_apply]

/-- The product of the crossings of the first `m + 1` strands with each other, in ascending
order. -/
abbrev ascCross (m : ℕ) : (Hk s (m + 1))ˣ :=
  crossHom s (m + 1) (Garside.ascProd (σNat (m + 1)) m)

/-- The crossing of `m + 1` strands with `j + 1` strands splits off the top strand. -/
theorem bundleCross_succ (m j : ℕ) :
    (bundleCross s (m + j + 1 + 1) (m + 1) (j + 1) : Hk s (m + j + 1 + 1)) =
      up (m + j) (crossHom s (m + j + 1)
          (Garside.ascProd (ArtinFamily.shift j (σNat (m + j + 1))) m) : Hk s (m + j + 1)) *
        (crossHom s (m + j + 1 + 1) (σNat (m + j + 1 + 1) (j + m)) : Hk s (m + j + 1 + 1)) *
          up (m + j) (bundleCross s (m + j + 1) (m + 1) j : Hk s (m + j + 1)) := by
  rw [up, bundleCross, bundleCross, incl_crossHom, incl_crossHom, ← Units.val_mul,
    ← Units.val_mul, ← map_mul, ← map_mul, inclSucc_ascProd_shift (by omega),
    inclSucc_blockProd (by omega)]
  congr 2
  exact ((σNat_rel (m + j + 1 + 1)).blockProd_succ_right (m := m + 1) (n := j) (by omega)).trans
    (by rw [Garside.ascProd_succ, ArtinFamily.shift_apply])

/-- The inverse crossing splits off the top strand. -/
theorem bundleCross_succ_inv (m j : ℕ) :
    ((bundleCross s (m + j + 1 + 1) (m + 1) (j + 1))⁻¹ : (Hk s (m + j + 1 + 1))ˣ).val =
      up (m + j) ((bundleCross s (m + j + 1) (m + 1) j)⁻¹ : (Hk s (m + j + 1))ˣ).val *
        ((crossHom s (m + j + 1 + 1) (σNat (m + j + 1 + 1) (j + m)))⁻¹ :
          (Hk s (m + j + 1 + 1))ˣ).val *
          up (m + j) ((crossHom s (m + j + 1)
            (Garside.ascProd (ArtinFamily.shift j (σNat (m + j + 1))) m))⁻¹ :
              (Hk s (m + j + 1))ˣ).val := by
  simp only [bundleCross, ← map_inv]
  rw [up, incl_crossHom, incl_crossHom, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul,
    map_inv (inclSucc _), map_inv (inclSucc _), inclSucc_ascProd_shift (by omega),
    inclSucc_blockProd (by omega)]
  rw [(σNat_rel (m + j + 1 + 1)).blockProd_succ_right (m := m + 1) (n := j) (by omega),
    Garside.ascProd_succ, ArtinFamily.shift_apply]
  simp only [mul_inv_rev, mul_assoc]

/-- The crossing passes the ascending product of the first strands along. -/
theorem ascCross_mul_bundleCross (m j : ℕ) :
    crossHom s (m + j + 1) (Garside.ascProd (ArtinFamily.shift j (σNat (m + j + 1))) m) *
        bundleCross s (m + j + 1) (m + 1) j =
      bundleCross s (m + j + 1) (m + 1) j *
        crossHom s (m + j + 1) (Garside.ascProd (σNat (m + j + 1)) m) := by
  rw [bundleCross, ← map_mul, ← map_mul,
    (σNat_rel (m + j + 1)).ascProd_mul_blockProd (Nat.lt_succ_self m) (by omega)]

/-- The conditional expectation of a product through the top crossing. -/
theorem eps_crossHom_mid (p : R) (m j : ℕ) (x y : Hk s (m + j + 1)) :
    eps p (m + j) (up (m + j) x *
        (crossHom s (m + j + 1 + 1) (σNat (m + j + 1 + 1) (j + m)) : Hk s (m + j + 1 + 1)) *
          up (m + j) y) = crossValue s p • (x * y) := by
  have e : j + m = m + j := Nat.add_comm j m
  rw [e, crossHom_σNat s (show m + j < m + j + 1 + 1 - 1 by omega), mul_smul_comm,
    smul_mul_assoc, map_smul, crossValue, mul_smul, ← eps_mid,
    gen_of_lt (show m + j < m + j + 1 by omega)]

/-- The conditional expectation of a product through the inverse of the top crossing. -/
theorem eps_crossHom_inv_mid (p : R) (m j : ℕ) (x y : Hk s (m + j + 1)) :
    eps p (m + j) (up (m + j) x *
        ((crossHom s (m + j + 1 + 1) (σNat (m + j + 1 + 1) (j + m)))⁻¹ :
          (Hk s (m + j + 1 + 1))ˣ).val *
          up (m + j) y) = crossInvValue s p • (x * y) := by
  rw [crossHom_σNat_inv s (show j + m < m + j + 1 + 1 - 1 by omega), mul_sub, sub_mul,
    map_sub, eps_crossHom_mid, mul_smul_comm, mul_one, smul_mul_assoc, map_smul, eps_up_mul,
    eps_up, crossInvValue, sub_smul]

/-- **The expectation of the crossing of bundles.** -/
theorem topEps_bundleCross (p : R) (m : ℕ) :
    ∀ j, topEps p m j (bundleCross s (m + j + 1) (m + 1) j : Hk s (m + j + 1)) =
      crossValue s p ^ j • ((ascCross s m ^ j : (Hk s (m + 1))ˣ) : Hk s (m + 1))
  | 0 => by
    rw [pow_zero, pow_zero, one_smul, Units.val_one, bundleCross,
      ArtinFamily.blockProd_zero_right, map_one, Units.val_one]
    rfl
  | j + 1 => by
    rw [topEps_succ]
    refine (congrArg (fun y => topEps p m j (eps p (m + j) y)) (bundleCross_succ s m j)).trans ?_
    rw [eps_crossHom_mid, map_smul, ← Units.val_mul, ascCross_mul_bundleCross, Units.val_mul,
      ← incl_crossHom_ascProd s (show m + 1 ≤ m + j + 1 by omega) (show m ≤ m + 1 - 1 by omega),
      topEps_mul_incl, topEps_bundleCross p m j, smul_mul_assoc, smul_smul, ← pow_succ',
      ← Units.val_mul, ← pow_succ]

/-- **The expectation of the inverse crossing of bundles.** -/
theorem topEps_bundleCross_inv (p : R) (m : ℕ) :
    ∀ j, topEps p m j ((bundleCross s (m + j + 1) (m + 1) j)⁻¹ : (Hk s (m + j + 1))ˣ).val =
      crossInvValue s p ^ j • (((ascCross s m ^ j)⁻¹ : (Hk s (m + 1))ˣ) : Hk s (m + 1))
  | 0 => by
    rw [pow_zero, pow_zero, one_smul, inv_one, Units.val_one, bundleCross,
      ArtinFamily.blockProd_zero_right, map_one, inv_one, Units.val_one]
    rfl
  | j + 1 => by
    rw [topEps_succ]
    refine
      (congrArg (fun y => topEps p m j (eps p (m + j) y)) (bundleCross_succ_inv s m j)).trans ?_
    have e : (bundleCross s (m + j + 1) (m + 1) j)⁻¹ *
        (crossHom s (m + j + 1) (Garside.ascProd (ArtinFamily.shift j (σNat (m + j + 1))) m))⁻¹ =
        crossHom s (m + j + 1) (Garside.ascProd (σNat (m + j + 1)) m)⁻¹ *
          (bundleCross s (m + j + 1) (m + 1) j)⁻¹ := by
      rw [← mul_inv_rev, ascCross_mul_bundleCross, mul_inv_rev, map_inv]
    have e' : ((crossHom s (m + j + 1) (Garside.ascProd (σNat (m + j + 1)) m)⁻¹ :
          (Hk s (m + j + 1))ˣ) : Hk s (m + j + 1)) =
        incl _ _ (show m + 1 ≤ m + j + 1 by omega)
          (((ascCross s m)⁻¹ : (Hk s (m + 1))ˣ) : Hk s (m + 1)) := by
      rw [map_inv]
      refine (Units.eq_inv_of_mul_eq_one_left (?_ : _ * _ = (1 : Hk s (m + j + 1)))).symm
      rw [← incl_crossHom_ascProd s (show m + 1 ≤ m + j + 1 by omega)
        (show m ≤ m + 1 - 1 by omega), ← map_mul, Units.mul_inv, map_one]
    rw [eps_crossHom_inv_mid, map_smul, ← Units.val_mul, e, Units.val_mul, e', topEps_incl_mul,
      topEps_bundleCross_inv p m j, mul_smul_comm, smul_smul, ← pow_succ', ← Units.val_mul,
      ← mul_inv_rev, ← pow_succ]

/-! ### Two bundles of `n = m + 1` strands -/

/-- The expectation from two bundles of `m + 1` strands to the first bundle. -/
def blockEps (p : R) (m : ℕ) : Hk s ((m + 1) + (m + 1)) →ₗ[R] Hk s (m + 1) :=
  (topEps p m (m + 1)).comp
    (incl _ _ (show (m + 1) + (m + 1) ≤ m + (m + 1) + 1 by omega)).toLinearMap

/-- The expectation, unfolded. -/
theorem blockEps_apply (p : R) (m : ℕ) (u : Hk s ((m + 1) + (m + 1))) :
    blockEps s p m u = topEps p m (m + 1)
      (incl _ _ (show (m + 1) + (m + 1) ≤ m + (m + 1) + 1 by omega) u) := rfl

/-- The expectation is linear over the first bundle on the left. -/
theorem blockEps_slot_mul (p : R) {m : ℕ} (x : Hk s (m + 1))
    (u : Hk s ((m + 1) + (m + 1))) :
    blockEps s p m (slot _ _ ((m + 1) + (m + 1)) 0 x * u) = x * blockEps s p m u := by
  rw [blockEps_apply, blockEps_apply, slot_zero_eq_tower (show m + 1 ≤ _ by omega), map_mul,
    incl_incl, topEps_incl_mul]

/-- The expectation is linear over the first bundle on the right. -/
theorem blockEps_mul_slot (p : R) {m : ℕ} (u : Hk s ((m + 1) + (m + 1)))
    (x : Hk s (m + 1)) :
    blockEps s p m (u * slot _ _ ((m + 1) + (m + 1)) 0 x) = blockEps s p m u * x := by
  rw [blockEps_apply, blockEps_apply, slot_zero_eq_tower (show m + 1 ≤ _ by omega), map_mul,
    incl_incl, topEps_mul_incl]

/-- The expectation preserves the trace of the same parameter. -/
theorem family_blockEps (p : R) {m : ℕ} (u : Hk s ((m + 1) + (m + 1))) :
    family p (m + 1) (blockEps s p m u) = family p ((m + 1) + (m + 1)) u := by
  rw [blockEps_apply, family_topEps]
  exact compatible_of_succ _ _ _ (family_incl p) _ u

/-- With parameter `0` the expectation preserves the trace that reads the coefficient of `1`. -/
theorem stdTrace_blockEps {m : ℕ} (u : Hk s ((m + 1) + (m + 1))) :
    stdTrace s (m + 1) (blockEps s 0 m u) = stdTrace s ((m + 1) + (m + 1)) u :=
  family_blockEps s 0 u

/-- The expectation of the crossing of the two bundles. -/
theorem blockEps_bundleCross (p : R) (m : ℕ) :
    blockEps s p m (bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1)) =
      crossValue s p ^ (m + 1) •
        ((bundleTwist s (m + 1) : (Hk s (m + 1))ˣ) : Hk s (m + 1)) := by
  rw [blockEps_apply, incl_bundleCross s (show (m + 1) + (m + 1) = m + (m + 1) + 1 by omega),
    topEps_bundleCross]
  rfl

/-- The expectation of the inverse of the crossing of the two bundles. -/
theorem blockEps_bundleCross_inv (p : R) (m : ℕ) :
    blockEps s p m ((bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1))⁻¹ :
        (Hk s ((m + 1) + (m + 1)))ˣ).val =
      crossInvValue s p ^ (m + 1) •
        (((bundleTwist s (m + 1))⁻¹ : (Hk s (m + 1))ˣ) : Hk s (m + 1)) := by
  rw [blockEps_apply, incl_bundleCross_inv s (show (m + 1) + (m + 1) = m + (m + 1) + 1 by omega),
    topEps_bundleCross_inv]
  rfl

/-- At parameter `0` the crossing of the two bundles has expectation `0`. -/
theorem blockEps_zero_bundleCross (m : ℕ) :
    blockEps s 0 m (bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1)) = 0 := by
  rw [blockEps_bundleCross, crossValue, mul_zero, zero_pow (Nat.succ_ne_zero m), zero_smul]

/-- At parameter `0` the inverse crossing of the two bundles has expectation `(-z) ^ n` times the
inverse full twist. -/
theorem blockEps_zero_bundleCross_inv (m : ℕ) :
    blockEps s 0 m ((bundleCross s ((m + 1) + (m + 1)) (m + 1) (m + 1))⁻¹ :
        (Hk s ((m + 1) + (m + 1)))ˣ).val =
      (-skeinZ s) ^ (m + 1) •
        (((bundleTwist s (m + 1))⁻¹ : (Hk s (m + 1))ˣ) : Hk s (m + 1)) := by
  rw [blockEps_bundleCross_inv, crossInvValue, crossValue, mul_zero, zero_sub]

end LMOV.Congruence
