/-
The cabled torus braid on parallel bundles in the seminormal representation.
-/
import Canon.Lemmas.Braid.CableTorus
import Canon.Lemmas.Hecke.Seminormal.Bundles
import Canon.Lemmas.Hecke.Seminormal.FullTwist
import Canon.Lemmas.Hecke.Seminormal.LRTrace

/-!
# The cabled torus braid on bundles that carry one shape

Let `X` be the crossing of the first `k` bundles of `b + 1` strands with the last one, the cable
of the product of the generators on `k + 1` strands, and `E` the product of the copies of the
diagonal matrix unit of a tableau of shape `λ` on the `k + 1` bundles.  The `(b + 1) (k + 1)`-th
power of the product of all generators is the full twist, and it is `X ^ (k + 1)` times the full
twists of the bundles.  So in the seminormal representation `X ^ (k + 1) E` is `E` with the rows
of shape `ν` multiplied by `t ^ ((N choose 2) + c_ν - (k + 1) ((b + 1 choose 2) + c_λ))`,
`N = (k + 1) (b + 1)` and `c` the sum of the contents.

* `HeckeAlgebraB.ContentRep.contentSum`: the sum of the contents of a diagram.
* `HeckeAlgebraB.ContentRep.seminormalRep_blockProd_pow_mul_bundleProd_apply`: this formula.
-/

namespace HeckeAlgebraB

namespace ContentRep

open Braid YoungDiagram

/-- The sum of the contents `column - row` of the cells of a diagram. -/
def contentSum (μ : YoungDiagram) : ℤ :=
  ∑ c ∈ μ.cells, ((c.2 : ℤ) - c.1)

/-- The exponent of the full twist at a tableau: the number of pairs of entries plus the sum of
the contents of the shape. -/
theorem sum_val_add_content {n : ℕ} (U : Std n) :
    ∑ j : Fin n, ((j.val : ℤ) + U.content j) = (n.choose 2 : ℤ) + contentSum U.shape := by
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id,
      Nat.choose_two_right]
  · exact (Finset.sum_image (f := fun c : ℕ × ℕ => ((c.2 : ℤ) - c.1))
      fun _ _ _ _ h => U.isStdSeq.1 h).symm

variable {R : Type*} [CommRing R] {t : Rˣ}

/-- The full twist acts on a diagonal matrix unit by the power of the parameter of its shape. -/
theorem braidHom_halfTwist_sq_mul_matUnit (ht : Admissible t) {b : ℕ} (S : Std (b + 1)) :
    braidHom ((t : R) - 1) (t : R) (b + 1)
          (Garside.halfTwist (BraidGroup.σNat (b + 1)) b ^ 2) * matUnit ht S S =
      zp t (((b + 1).choose 2 : ℤ) + contentSum S.shape) • matUnit ht S S := by
  classical
  apply seminormalRep_injective ht
  rw [map_mul, seminormalRep_braidHom_halfTwist_sq ht (Nat.lt_succ_self b), map_smul,
    seminormalRep_matUnit ht rfl, ← sum_val_add_content]
  ext U V
  rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  split_ifs with h
  · obtain ⟨rfl, -⟩ := h
    rfl
  · simp

/-- The half twist of the first strands is the half twist of the algebra on these strands. -/
theorem braidHom_halfTwist_eq_slot {a c : R} [Invertible c] {l N k : ℕ} (hk : k < l)
    (hlN : l ≤ N) :
    braidHom a c N (Garside.halfTwist (BraidGroup.σNat N) k) =
      slot a c N 0 (braidHom a c l (Garside.halfTwist (BraidGroup.σNat l) k)) := by
  have h0 : 0 + l ≤ N := by omega
  have hasc : ∀ j, j < l → braidHom a c N (Garside.ascProd (BraidGroup.σNat N) j) =
      incl a c h0 (shift a c 0 (braidHom a c l (Garside.ascProd (BraidGroup.σNat l) j))) := by
    intro j hj
    induction j with
    | zero => simp [Garside.ascProd_zero]
    | succ j ih =>
      rw [Garside.ascProd_succ, Garside.ascProd_succ, map_mul, map_mul, map_mul, map_mul,
        ih (by omega), BraidGroup.σNat_of_lt (show j < N - 1 by omega),
        BraidGroup.σNat_of_lt (show j < l - 1 by omega), braidHom_σ, braidHom_σ, ← slot_of_le a c h0,
        ← slot_of_le a c h0, slot_T a c h0]
      congr 2
      exact Fin.ext (by simp)
  rw [slot_of_le a c h0]
  induction k with
  | zero => simp [Garside.halfTwist_zero]
  | succ k ih =>
    rw [Garside.halfTwist_succ, Garside.halfTwist_succ, map_mul, map_mul, map_mul, map_mul,
      ih (by omega), hasc (k + 1) hk]

/-- The power of the product of all generators with exponent a multiple of the width of the
bundles, on the product of the copies of a diagonal matrix unit, is the power of the cyclic
crossing of the bundles times the powers of the full twist of one bundle. -/
theorem braidHom_ascProd_pow_mul_bundleProd (ht : Admissible t) {b k N : ℕ}
    (hN : N = (k + 1) * (b + 1)) (S : Std (b + 1)) (j : ℕ) :
    braidHom ((t : R) - 1) (t : R) N (Garside.ascProd (BraidGroup.σNat N) (N - 1)) ^ ((b + 1) * j) *
        bundleProd ((t : R) - 1) (t : R) N (matUnit ht S S) 0 (k + 1) =
      zp t (j * (((b + 1).choose 2 : ℤ) + contentSum S.shape)) •
        (braidHom ((t : R) - 1) (t : R) N
              (ArtinFamily.blockProd (BraidGroup.σNat N) (k * (b + 1)) (b + 1)) ^ j *
          bundleProd ((t : R) - 1) (t : R) N (matUnit ht S S) 0 (k + 1)) := by
  have hkN : k * (b + 1) + b = N - 1 := by
    rw [hN, Nat.succ_mul]
    omega
  have hlN : b + 1 ≤ N := by
    rw [hN, Nat.succ_mul]
    omega
  set w : ℤ := ((b + 1).choose 2 : ℤ) + contentSum S.shape
  set E := bundleProd ((t : R) - 1) (t : R) N (matUnit ht S S) 0 (k + 1) with hE
  set X := braidHom ((t : R) - 1) (t : R) N
    (ArtinFamily.blockProd (BraidGroup.σNat N) (k * (b + 1)) (b + 1)) with hX
  set A := braidHom ((t : R) - 1) (t : R) N (Garside.ascProd (BraidGroup.σNat N) (N - 1))
    with hA
  set F := braidHom ((t : R) - 1) (t : R) N (Garside.halfTwist (BraidGroup.σNat N) b ^ 2)
    with hF
  have hsplit : A ^ (b + 1) = F * X := by
    rw [hA, ← map_pow, hF, hX, ← map_mul,
      (artinFamily_σNat N).halfTwist_sq_mul_blockProd b (by omega), hkN]
  have hXE : X * E = E * X :=
    commute_braidHom_blockProd_bundleProd _ _ k hN.ge (matUnit ht S S)
  have hFE : F * E = zp t w • E := by
    have h0 : 0 + (b + 1) ≤ N := by omega
    have hFs : F = slot ((t : R) - 1) (t : R) N 0 (braidHom ((t : R) - 1) (t : R) (b + 1)
        (Garside.halfTwist (BraidGroup.σNat (b + 1)) b ^ 2)) := by
      rw [hF, map_pow, map_pow, braidHom_halfTwist_eq_slot (Nat.lt_succ_self b) hlN,
        slot_of_le _ _ h0, slot_of_le _ _ h0, map_pow, map_pow]
    conv_lhs => rw [hE, ← slot_mul_bundleProd_succ _ _ N 0 k (isIdempotentElem_matUnit_self ht S),
      ← mul_assoc, hFs, slot_of_le _ _ h0, slot_of_le _ _ h0, ← map_mul, ← map_mul,
      braidHom_halfTwist_sq_mul_matUnit ht S, map_smul, map_smul, ← slot_of_le _ _ h0,
      smul_mul_assoc, slot_mul_bundleProd_succ _ _ N 0 k (isIdempotentElem_matUnit_self ht S)]
  induction j with
  | zero => simp [zp_zero]
  | succ j ih =>
    calc A ^ ((b + 1) * (j + 1)) * E = A ^ ((b + 1) * j) * (F * (X * E)) := by
          rw [Nat.mul_succ, pow_add, hsplit]
          simp only [mul_assoc]
      _ = zp t w • (A ^ ((b + 1) * j) * E * X) := by
          rw [hXE, ← mul_assoc F, hFE, smul_mul_assoc, mul_smul_comm, mul_assoc]
      _ = zp t (((j + 1 : ℕ) : ℤ) * w) • (X ^ (j + 1) * E) := by
          rw [ih, smul_mul_assoc, smul_smul, ← zp_add, mul_assoc, ← hXE, ← mul_assoc, ← pow_succ]
          congr 2
          push_cast
          ring

/-- **The cable of the torus braid on bundles of one shape.**  In the seminormal representation
the `(k + 1)`-st power of the cyclic crossing of the bundles multiplies the rows of shape `ν` of
the product of the copies of a diagonal matrix unit of shape `λ` by
`t ^ ((N choose 2) + c_ν - (k + 1) ((b + 1 choose 2) + c_λ))`. -/
theorem seminormalRep_blockProd_pow_mul_bundleProd_apply (ht : Admissible t) {b k N : ℕ}
    (hN : N = (k + 1) * (b + 1)) (S : Std (b + 1)) (U V : Std N) :
    seminormalRep ht N
        (braidHom ((t : R) - 1) (t : R) N
              (ArtinFamily.blockProd (BraidGroup.σNat N) (k * (b + 1)) (b + 1)) ^ (k + 1) *
          bundleProd ((t : R) - 1) (t : R) N (matUnit ht S S) 0 (k + 1)) U V =
      zp t ((N.choose 2 : ℤ) + contentSum U.shape -
          ((k + 1 : ℕ) : ℤ) * (((b + 1).choose 2 : ℤ) + contentSum S.shape)) *
        seminormalRep ht N (bundleProd ((t : R) - 1) (t : R) N (matUnit ht S S) 0 (k + 1)) U V := by
  have hpos : 0 < N := by
    rw [hN]
    positivity
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h := congrArg (fun x => seminormalRep ht (n + 1) x U V)
    (braidHom_ascProd_pow_mul_bundleProd ht hN S (k + 1))
  have hfull : Garside.ascProd (BraidGroup.σNat (n + 1)) (n + 1 - 1) ^ ((b + 1) * (k + 1)) =
      Garside.halfTwist (BraidGroup.σNat (n + 1)) n ^ 2 := by
    rw [Nat.mul_comm, ← hN, Nat.add_sub_cancel]
    exact (artinFamily_σNat (n + 1)).ascProd_pow_succ_eq (by omega)
  simp only [← map_pow (braidHom ((t : R) - 1) (t : R) (n + 1)), hfull] at h
  rw [map_mul, seminormalRep_braidHom_halfTwist_sq ht (Nat.lt_succ_self n), Matrix.diagonal_mul,
    map_smul, Matrix.smul_apply, smul_eq_mul, map_pow (braidHom ((t : R) - 1) (t : R) (n + 1))] at h
  have he : ∑ j : Fin (n + 1), ((j.val : ℤ) + U.content (Fin.castLE (Nat.lt_succ_self n) j)) =
      ((n + 1).choose 2 : ℤ) + contentSum U.shape := sum_val_add_content U
  rw [he] at h
  conv_rhs => rw [sub_eq_add_neg, zp_add, mul_comm (zp t _) (zp t _), mul_assoc, h, ← mul_assoc,
    zp_neg_mul, one_mul]

end ContentRep

end HeckeAlgebraB
