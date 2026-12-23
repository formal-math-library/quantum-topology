/-
The cabled torus braid times a pattern on one bundle, under a trace family.
-/
import Canon.Lemmas.Hecke.Seminormal.TorusPlethysm

/-!
# Satellites of torus braids

Let `N = (k + 1) (b + 1)` and let `R` be the `(b + 1)`-st power of the product of all generators
on `N` strands: the cable of the product of the generators on `k + 1` strands with the full twist
on one bundle, so that `R ^ (k + 1)` is the full twist.  `R` carries every bundle to the next, so
for `n` prime to `k + 1` a trace family gives a trace on the algebra of one bundle by
`y ↦ τ (R ^ n y)`, whose value at a primitive idempotent of shape `λ` is the combination of the
Schur functions of `τ` with coefficients `u ^ (n ((N choose 2) + c_ν)) r_ν`.

* `HeckeAlgebraB.ContentRep.IsTraceFamily.apply_torusCable_mul_slot`: this value.
-/

namespace HeckeAlgebraB

namespace ContentRep

open Braid YoungDiagram JacobiTrudi

variable {R : Type*} [CommRing R] {t : Rˣ}

/-- The full twist is central. -/
theorem commute_braidHom_halfTwist_sq (ht : Admissible t) (b : ℕ)
    (y : HeckeAlgebraB R ((t : R) - 1) t (b + 1)) :
    Commute (braidHom ((t : R) - 1) (t : R) (b + 1)
      (Garside.halfTwist (BraidGroup.σNat (b + 1)) b ^ 2)) y := by
  classical
  apply seminormalRep_injective ht
  rw [map_mul, map_mul, seminormalRep_braidHom_halfTwist_sq ht (Nat.lt_succ_self b)]
  ext U V
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : U.shape = V.shape
  · have hU : ∀ W : Std (b + 1),
        ∑ j : Fin (b + 1), ((j.val : ℤ) + W.content (Fin.castLE (Nat.lt_succ_self b) j)) =
          ((b + 1).choose 2 : ℤ) + contentSum W.shape := fun W => sum_val_add_content W
    rw [hU, hU, h, mul_comm]
  · rw [seminormalRep_apply_of_shape_ne ht y U V h, zero_mul, mul_zero]

/-- The `(b + 1)`-st power of the product of all generators carries every bundle to the next. -/
theorem braidHom_ascProd_pow_mul_slot_val (ht : Admissible t) {b k N : ℕ}
    (hN : N = (k + 1) * (b + 1)) (i : ZMod (k + 1))
    (y : HeckeAlgebraB R ((t : R) - 1) t (b + 1)) :
    braidHom ((t : R) - 1) (t : R) N (Garside.ascProd (BraidGroup.σNat N) (N - 1) ^ (b + 1)) *
        slot ((t : R) - 1) (t : R) N (i.val * (b + 1)) y =
      slot ((t : R) - 1) (t : R) N ((i + 1).val * (b + 1)) y *
        braidHom ((t : R) - 1) (t : R) N
          (Garside.ascProd (BraidGroup.σNat N) (N - 1) ^ (b + 1)) := by
  have hkN : k * (b + 1) + b = N - 1 := by
    rw [hN, Nat.succ_mul]
    omega
  have hlN : b + 1 ≤ N := by
    rw [hN, Nat.succ_mul]
    omega
  have h0 : 0 + (b + 1) ≤ N := by omega
  set ζ := braidHom ((t : R) - 1) (t : R) (b + 1)
    (Garside.halfTwist (BraidGroup.σNat (b + 1)) b ^ 2) with hζ
  have hF : braidHom ((t : R) - 1) (t : R) N (Garside.halfTwist (BraidGroup.σNat N) b ^ 2) =
      slot ((t : R) - 1) (t : R) N 0 ζ := by
    rw [hζ, map_pow, map_pow, braidHom_halfTwist_eq_slot (Nat.lt_succ_self b) hlN,
      slot_of_le _ _ h0, slot_of_le _ _ h0, map_pow, map_pow]
  have hsplit : Garside.ascProd (BraidGroup.σNat N) (N - 1) ^ (b + 1) =
      Garside.halfTwist (BraidGroup.σNat N) b ^ 2 *
        ArtinFamily.blockProd (BraidGroup.σNat N) (k * (b + 1)) (b + 1) := by
    rw [(artinFamily_σNat N).halfTwist_sq_mul_blockProd b (by omega), hkN]
  have hc : Commute (slot ((t : R) - 1) (t : R) N 0 ζ)
      (slot ((t : R) - 1) (t : R) N ((i + 1).val * (b + 1)) y) := by
    rcases eq_or_ne (i + 1) 0 with h | h
    · rw [h, ZMod.val_zero, Nat.zero_mul, slot_of_le _ _ h0, slot_of_le _ _ h0]
      exact ((commute_braidHom_halfTwist_sq ht b y).map _).map _
    · have h1 := (commute_slot_val (N := N) (a := (t : R) - 1) (b := (t : R)) h y ζ).symm
      rwa [ZMod.val_zero, Nat.zero_mul] at h1
  rw [hsplit, map_mul, hF, mul_assoc, braidHom_blockProd_mul_slot_val hN, ← mul_assoc, hc.eq,
    mul_assoc]

/-- The powers of the `(b + 1)`-st power of the product of all generators on the copies of a
primitive idempotent. -/
theorem braidHom_ascProd_zpow_mul_bundleProd (ht : Admissible t) {b k N : ℕ}
    (hN : N = (k + 1) * (b + 1)) (S : Std (b + 1)) (z : ℤ) :
    braidHom ((t : R) - 1) (t : R) N
          ((Garside.ascProd (BraidGroup.σNat N) (N - 1) ^ (b + 1)) ^ z) *
        bundleProd ((t : R) - 1) (t : R) N (matUnit ht S S) 0 (k + 1) =
      zp t (z * (((b + 1).choose 2 : ℤ) + contentSum S.shape)) •
        (braidHom ((t : R) - 1) (t : R) N
            (ArtinFamily.blockProd (BraidGroup.σNat N) (k * (b + 1)) (b + 1) ^ z) *
          bundleProd ((t : R) - 1) (t : R) N (matUnit ht S S) 0 (k + 1)) := by
  set P := Garside.ascProd (BraidGroup.σNat N) (N - 1) ^ (b + 1) with hP
  set X := ArtinFamily.blockProd (BraidGroup.σNat N) (k * (b + 1)) (b + 1) with hX
  set E := bundleProd ((t : R) - 1) (t : R) N (matUnit ht S S) 0 (k + 1) with hE
  set w : ℤ := ((b + 1).choose 2 : ℤ) + contentSum S.shape
  have hnat : ∀ j : ℕ, braidHom ((t : R) - 1) (t : R) N (P ^ j) * E =
      zp t (j * w) • (braidHom ((t : R) - 1) (t : R) N (X ^ j) * E) := fun j => by
    rw [hP, ← pow_mul, map_pow, map_pow]
    exact braidHom_ascProd_pow_mul_bundleProd ht hN S j
  have hXE : Commute (braidHom ((t : R) - 1) (t : R) N X) E :=
    commute_braidHom_blockProd_bundleProd _ _ k hN.ge (matUnit ht S S)
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · rw [zpow_natCast, zpow_natCast, hnat]
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have h := congrArg (fun x => braidHom ((t : R) - 1) (t : R) N (P ^ j)⁻¹ * x *
      braidHom ((t : R) - 1) (t : R) N (X ^ j)⁻¹) (hnat j)
    have hc : E * braidHom ((t : R) - 1) (t : R) N (X ^ j)⁻¹ =
        braidHom ((t : R) - 1) (t : R) N (X ^ j)⁻¹ * E := by
      have h1 := (hXE.pow_left j).eq
      rw [← map_pow] at h1
      have h2 := congrArg (fun x => braidHom ((t : R) - 1) (t : R) N (X ^ j)⁻¹ * x *
        braidHom ((t : R) - 1) (t : R) N (X ^ j)⁻¹) h1
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at h2
      simp only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at h2
      exact h2
    have hjc : braidHom ((t : R) - 1) (t : R) N (X ^ j) * E *
        braidHom ((t : R) - 1) (t : R) N (X ^ j)⁻¹ = E := by
      rw [mul_assoc, hc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at h
    rw [hc, mul_smul_comm, smul_mul_assoc, mul_assoc, hjc] at h
    rw [h, smul_smul, neg_mul, zp_neg_mul, one_smul]

variable {K : Type} [Field K] [CharZero K] {S : Type*} [CommRing S] [Algebra K S] {t : Kˣ}
  {τ : ∀ m, HeckeAlgebraB K ((t : K) - 1) t m →ₗ[K] S}

/-- **The satellite of a torus braid under a trace family.**  For `n` prime to `k + 1`, an element
`q` of the algebra of one bundle on which every trace takes its value at a primitive idempotent of
shape `λ`, and the integers `r` of `exists_torusPlethysm`, the trace family sends `R ^ n q` to the
sum of its Schur functions with the coefficients `u ^ (n ((N choose 2) + c_ν)) r_ν`. -/
theorem IsTraceFamily.apply_torusCable_mul_slot [DecidableEq YoungDiagram]
    (hτ : IsTraceFamily t τ) (ht : Admissible t) {u : Kˣ} {N k b : ℕ} (hu : u ^ (k + 1) = t)
    (hN : N = (k + 1) * (b + 1)) (U : Std (b + 1)) (n : ℤ) (hn : IsCoprime ((k + 1 : ℕ) : ℤ) n)
    {r : YoungDiagram → ℤ}
    (hr : ∀ ν, Matrix.blockTrace (seminormalRep ht N
        (braidHom ((t : K) - 1) (t : K) N
            (ArtinFamily.blockProd (BraidGroup.σNat N) (k * (b + 1)) (b + 1) ^ n) *
          bundleProd ((t : K) - 1) (t : K) N (matUnit ht U U) 0 (k + 1))) Std.shape ν =
      zp u (n * ((N.choose 2 : ℤ) + contentSum ν -
        ((k + 1 : ℕ) : ℤ) * (((b + 1).choose 2 : ℤ) + contentSum U.shape))) * r ν)
    {q : HeckeAlgebraB K ((t : K) - 1) t (b + 1)}
    (hq : ∀ φ : HeckeAlgebraB K ((t : K) - 1) t (b + 1) →ₗ[K] S,
      (∀ y z, φ (y * z) = φ (z * y)) → φ q = φ (matUnit ht U U)) :
    τ N (braidHom ((t : K) - 1) (t : K) N
          ((Garside.ascProd (BraidGroup.σNat N) (N - 1) ^ (b + 1)) ^ n) *
        slot ((t : K) - 1) (t : K) N 0 q) =
      ∑ ν ∈ (Finset.univ : Finset (Std N)).image Std.shape,
        (zp u (n * ((N.choose 2 : ℤ) + contentSum ν)) * r ν) •
          jtDet (rowValue τ ht) (ν.rowSeq (ν.colLen 0)) := by
  have hlN : b + 1 ≤ N := by
    rw [hN, Nat.succ_mul]
    omega
  have h0 : 0 + (b + 1) ≤ N := by omega
  set P := Garside.ascProd (BraidGroup.σNat N) (N - 1) ^ (b + 1)
  obtain ⟨c, hc⟩ := exists_mul_intCast_eq_one hn
  have hshift := braidHom_zpow_mul_slot_of_shift P
    (fun i y => braidHom_ascProd_pow_mul_slot_val ht hN i y) n
  let φ : HeckeAlgebraB K ((t : K) - 1) t (b + 1) →ₗ[K] S :=
    (τ N).comp ((LinearMap.mulLeft K (braidHom ((t : K) - 1) (t : K) N (P ^ n))).comp
      ((incl _ _ h0).comp (shift ((t : K) - 1) (t : K) 0)).toLinearMap)
  have hφ : ∀ y, φ y =
      τ N (braidHom ((t : K) - 1) (t : K) N (P ^ n) * slot _ _ N 0 y) := fun y => by
    rw [slot_of_le _ _ h0]
    rfl
  rw [← hφ, hq φ fun y z => by
    rw [hφ, hφ]
    exact apply_mul_slot_mul_comm_of_shift hlN (τ N) (hτ.map_mul_comm N) _ hc hshift y z, hφ,
    ← apply_mul_bundleProd_eq_of_shift (τ N) (hτ.map_mul_comm N) _ hc hshift
      (isIdempotentElem_matUnit_self ht U),
    braidHom_ascProd_zpow_mul_bundleProd ht hN U n, map_smul,
    hτ.apply_blockProd_zpow_mul_bundleProd ht U n hr, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [smul_smul, ← mul_assoc]
  congr 2
  rw [← hu, zp, ← zpow_natCast, ← zpow_mul, ← zp, ← zp_add]
  congr 1
  push_cast
  ring

end ContentRep

end HeckeAlgebraB
