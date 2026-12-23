import Canon.Lemmas.LambdaLattice.Shift

/-!
# The multi-step Jones projections of a λ-lattice

In the tower `A 0 0 ⊆ A 0 k ⊆ A 0 (2 k)` of a λ-lattice the large algebra is the basic construction
of the small inclusion, as for the tower of a subfactor (Pimsner–Popa). Its Jones projection is the
`k`-step Jones projection `f k`, a word in the Jones projections `e 1, …, e (2 k - 1)`: `f 0 = 1`
and `f (k + 1) = d ^ (2 k) • u * f k * u⋆` with `u = e (k + 1) ⋯ e (2 k + 1)`.

## Main statements

* `LambdaLattice.multiJones`: the `k`-step Jones projection `f k`, a self-adjoint idempotent of
  `A 0 (2 k)` of trace `d ^ (-2 k)`.
* `LambdaLattice.multiJones_mul_mul_multiJones`: `f k * x * f k = tr x • f k` for `x` in `A 0 k`.
* `LambdaLattice.tr_multiJones_mul`: `tr (f k * w) = d ^ (-2 k) * tr w` for `w` in `A k (2 k)`.
* `LambdaLattice.exists_mem_mul_multiJones_eq`: the pull-down, `A 0 (2 k) * f k = A 0 k * f k`.
* `LambdaLattice.exists_mem_mul_multiJones_eq'`: its mirror, `A 0 (2 k) * f k = A k (2 k) * f k`.
* `LambdaLattice.multiJones_mul_mul_multiJones'`: `f k * w * f k = tr w • f k` for `w` in
  `A k (2 k)`.
-/

open Module

namespace LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  (L : LambdaLattice 𝔄)

/-! ### Words in the Jones projections -/

/-- An element of `A i j` commutes with the ascending words in the Jones projections `e l` with
`j + 1 ≤ l`. -/
private theorem asc_mul_comm_of_mem {i j n : ℕ} (hjn : j ≤ n) (m : ℕ) {x : 𝔄} (hx : x ∈ L.alg i j) :
    L.asc n m * x = x * L.asc n m := by
  induction m with
  | zero => rw [asc_zero, one_mul, mul_one]
  | succ m ih =>
    rw [asc_succ, mul_assoc, L.e_mul_comm_of_mem (by omega) hx, ← mul_assoc, ih, mul_assoc]

/-- An element of `A i j` commutes with the descending words in the Jones projections `e l` with
`j + 1 ≤ l`. -/
private theorem star_asc_mul_comm_of_mem {i j n : ℕ} (hjn : j ≤ n) (m : ℕ) {x : 𝔄}
    (hx : x ∈ L.alg i j) : star (L.asc n m) * x = x * star (L.asc n m) := by
  have h := congrArg star (L.asc_mul_comm_of_mem hjn m (star_mem hx))
  rw [star_mul, star_mul, star_star] at h
  exact h.symm

/-- Two ascending words that overlap in one letter make one ascending word. -/
private theorem asc_mul_asc (i s t : ℕ) :
    L.asc i (s + 1) * L.asc (i + s) (t + 1) = L.asc i (s + t + 1) := by
  induction t with
  | zero =>
    rw [L.asc_succ (i + s) 0, asc_zero, one_mul]
    exact L.asc_mul_e i s
  | succ t ih =>
    rw [L.asc_succ (i + s) (t + 1), ← mul_assoc, ih, show s + (t + 1) + 1 = s + t + 1 + 1 from rfl,
      L.asc_succ i (s + t + 1), show i + s + (t + 1) + 1 = i + (s + t + 1) + 1 by omega]

/-- A nonempty descending word absorbs its first letter on the left. -/
private theorem e_mul_star_asc (i m : ℕ) :
    L.e (i + m + 1) * star (L.asc i (m + 1)) = star (L.asc i (m + 1)) := by
  have h := congrArg star (L.asc_mul_e i m)
  rwa [star_mul, (L.e_isStarProjection (i + m + 1) (by omega)).isSelfAdjoint.star_eq] at h

/-- `d² ^ k * λ ^ k = 1`. -/
private theorem modulus_sq_pow_mul_inv_modulus_sq_pow (k : ℕ) :
    ((L.modulus : ℂ) ^ 2) ^ k * ((L.modulus : ℂ)⁻¹ ^ 2) ^ k = 1 := by
  rw [← mul_pow, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2
    L.modulus_pos.ne')), one_pow]

/-! ### The multi-step Jones projections -/

/-- The `k`-step Jones projection of a λ-lattice, the Jones projection of the inclusion
`A 0 0 ⊆ A 0 k` in `A 0 (2 k)`: `f 0 = 1` and `f (k + 1) = d ^ (2 k) • u * f k * u⋆`, where `u`
is the word `e (k + 1) ⋯ e (2 k + 1)`. -/
noncomputable def multiJones : ℕ → 𝔄
  | 0 => 1
  | k + 1 => ((L.modulus : ℂ) ^ 2) ^ k •
      (L.asc k (k + 1) * multiJones k * star (L.asc k (k + 1)))

/-- The `0`-step Jones projection is `1`. -/
theorem multiJones_zero : L.multiJones 0 = 1 := rfl

/-- The recursion for the multi-step Jones projections. -/
theorem multiJones_succ (k : ℕ) : L.multiJones (k + 1) = ((L.modulus : ℂ) ^ 2) ^ k •
    (L.asc k (k + 1) * L.multiJones k * star (L.asc k (k + 1))) := rfl

/-- The word `e (k + 1) ⋯ e (2 k + 1)` lies in `A 0 (2 k + 2)`. -/
private theorem asc_self_mem (k : ℕ) : L.asc k (k + 1) ∈ L.alg 0 (2 * (k + 1)) :=
  L.alg_mono _ _ _ _ (Nat.zero_le _) (by omega) (L.asc_mem k (k + 1))

/-- The `k`-step Jones projection lies in `A 0 (2 k)`. -/
theorem multiJones_mem (k : ℕ) : L.multiJones k ∈ L.alg 0 (2 * k) := by
  induction k with
  | zero => exact one_mem _
  | succ k ih =>
    rw [multiJones_succ]
    exact (L.alg 0 _).smul_mem (mul_mem (mul_mem (L.asc_self_mem k)
      (L.alg_mono _ _ _ _ le_rfl (by omega) ih)) (star_mem (L.asc_self_mem k))) _

/-- The `k`-step Jones projection is self-adjoint. -/
theorem star_multiJones (k : ℕ) : star (L.multiJones k) = L.multiJones k := by
  induction k with
  | zero => exact star_one _
  | succ k ih =>
    rw [multiJones_succ, star_smul, star_mul, star_mul, star_star, ih, mul_assoc]
    congr 1
    simp

/-- The `k`-step Jones projection commutes with the Jones projections `e m`, `2 k + 1 ≤ m`. -/
theorem e_mul_multiJones_comm (k : ℕ) {m : ℕ} (hm : 2 * k + 1 ≤ m) :
    L.e m * L.multiJones k = L.multiJones k * L.e m :=
  L.e_mul_comm_of_mem hm (L.multiJones_mem k)

/-- Conjugation by the `(k + 1)`-step Jones projection, in terms of the `k`-step one. -/
theorem multiJones_succ_mul_mul (k : ℕ) (y : 𝔄) :
    L.multiJones (k + 1) * y * L.multiJones (k + 1) =
      (((L.modulus : ℂ) ^ 2) ^ k * ((L.modulus : ℂ) ^ 2) ^ k) •
        (L.asc k (k + 1) * (L.multiJones k * (star (L.asc k (k + 1)) * y * L.asc k (k + 1)) *
          L.multiJones k) * star (L.asc k (k + 1))) := by
  rw [multiJones_succ, smul_mul_assoc, smul_mul_smul_comm]
  simp only [mul_assoc]

/-- A multiple of `e (2 k + 1)` between two copies of the `k`-step Jones projection, conjugated
by the word `e (k + 1) ⋯ e (2 k + 1)`. -/
theorem asc_mul_multiJones_mul_e_mul (k : ℕ) (x : 𝔄) :
    L.asc k (k + 1) * (L.multiJones k * (x * L.e (2 * k + 1)) * L.multiJones k) *
      star (L.asc k (k + 1)) =
    L.asc k (k + 1) * (L.multiJones k * x * L.multiJones k) * star (L.asc k (k + 1)) := by
  have h2 : L.e (2 * k + 1) * star (L.asc k (k + 1)) = star (L.asc k (k + 1)) := by
    have := L.e_mul_star_asc k k
    rwa [show k + k + 1 = 2 * k + 1 by omega] at this
  have h3 : L.multiJones k * (x * L.e (2 * k + 1)) * L.multiJones k =
      L.multiJones k * x * L.multiJones k * L.e (2 * k + 1) := by
    rw [mul_assoc, mul_assoc x, L.e_mul_multiJones_comm k le_rfl]
    simp only [mul_assoc]
  rw [h3, mul_assoc, mul_assoc _ (L.e (2 * k + 1)), h2, ← mul_assoc]

/-- The `k`-step Jones projection is idempotent. -/
theorem multiJones_mul_self (k : ℕ) : L.multiJones k * L.multiJones k = L.multiJones k := by
  induction k with
  | zero => exact one_mul _
  | succ k ih =>
    have h1 : star (L.asc k (k + 1)) * 1 * L.asc k (k + 1) =
        ((L.modulus : ℂ)⁻¹ ^ 2) ^ k • ((1 : 𝔄) * L.e (2 * k + 1)) := by
      rw [mul_one, one_mul, L.star_asc_mul_asc k k, show k + k + 1 = 2 * k + 1 by omega]
    have h := L.multiJones_succ_mul_mul k 1
    rw [mul_one, h1, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
      L.asc_mul_multiJones_mul_e_mul, mul_one, ih, mul_assoc (((L.modulus : ℂ) ^ 2) ^ k),
      L.modulus_sq_pow_mul_inv_modulus_sq_pow, mul_one] at h
    exact h

/-- The `k`-step Jones projection is a self-adjoint idempotent. -/
theorem multiJones_isStarProjection (k : ℕ) : IsStarProjection (L.multiJones k) :=
  ⟨L.multiJones_mul_self k, L.star_multiJones k⟩

/-- The trace of the `k`-step Jones projection is `d ^ (-2 k)`. -/
theorem tr_multiJones (k : ℕ) : L.tr (L.multiJones k) = ((L.modulus : ℂ)⁻¹ ^ 2) ^ k := by
  induction k with
  | zero => rw [multiJones_zero, L.tr_one, pow_zero]
  | succ k ih =>
    rw [multiJones_succ, map_smul, smul_eq_mul, L.tr_mul_comm, ← mul_assoc,
      L.star_asc_mul_asc k k, smul_mul_assoc, map_smul, smul_eq_mul, ← mul_assoc,
      L.modulus_sq_pow_mul_inv_modulus_sq_pow, one_mul, L.tr_mul_comm,
      L.tr_mul_e (j := k + k + 1) (by omega)
        (L.alg_mono _ _ _ _ le_rfl (by omega) (L.multiJones_mem k)), ih]
    exact (pow_succ' _ k).symm

/-- The multi-step Jones projections do not vanish. -/
theorem multiJones_ne_zero (k : ℕ) : L.multiJones k ≠ 0 := fun h => by
  have := L.tr_multiJones k
  rw [h, map_zero] at this
  exact pow_ne_zero k L.inv_modulus_sq_ne_zero this.symm

/-! ### The expectation onto the scalars -/

/-- The conditional expectation onto `A i j` with `j ≤ i`, the scalars, is the trace. -/
theorem cond_eq_algebraMap_tr {i j : ℕ} (hji : j ≤ i) (x : 𝔄) :
    L.cond i j x = algebraMap ℂ 𝔄 (L.tr x) := by
  have h := L.cond_mem i j x
  rw [L.alg_eq_bot i j hji, StarSubalgebra.mem_bot] at h
  obtain ⟨c, hc⟩ := h
  have h2 := L.tr_cond i j x
  rw [← hc, L.tr_algebraMap] at h2
  rw [← hc, h2]

/-- The word `u = e (k + 1) ⋯ e (2 k + 1)` carries `x` in `A 0 (k + 1)` to
`u⋆ * x * u = λ ^ k • cond 0 k x * e (2 k + 1)`. -/
private theorem star_asc_mul_mul_asc {k : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 (k + 1)) :
    star (L.asc k (k + 1)) * x * L.asc k (k + 1) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ k • (L.cond 0 k x * L.e (2 * k + 1)) := by
  have he := L.e_isStarProjection (k + 1) (by omega)
  have h1 : L.asc k (k + 1) = L.e (k + 1) * L.asc (k + 1) k := L.asc_succ' k k
  have h2 : L.e (k + 1) * x * L.e (k + 1) = L.cond 0 k x * L.e (k + 1) :=
    L.e_mul_mul_e 0 (k + 1) (by omega) x hx
  have h3 : star (L.asc (k + 1) k) * L.cond 0 k x = L.cond 0 k x * star (L.asc (k + 1) k) :=
    L.star_asc_mul_comm_of_mem (Nat.le_succ k) k (L.cond_mem 0 k x)
  calc star (L.asc k (k + 1)) * x * L.asc k (k + 1)
      = star (L.asc (k + 1) k) * (L.e (k + 1) * x * L.e (k + 1)) * L.asc (k + 1) k := by
        rw [h1, star_mul, he.isSelfAdjoint.star_eq]
        simp only [mul_assoc]
    _ = L.cond 0 k x * (star (L.asc k (k + 1)) * L.asc k (k + 1)) := by
        rw [h2, h1, star_mul, he.isSelfAdjoint.star_eq, ← mul_assoc (star _), h3]
        simp only [mul_assoc]
        rw [← mul_assoc (L.e (k + 1)) (L.e (k + 1)), he.isIdempotentElem.eq]
    _ = _ := by
        rw [L.star_asc_mul_asc k k, mul_smul_comm, show k + k + 1 = 2 * k + 1 by omega]

/-- The `k`-step Jones projection implements the trace on `A 0 k`: `f * x * f = tr x • f`. -/
theorem multiJones_mul_mul_multiJones {k : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 k) :
    L.multiJones k * x * L.multiJones k = L.tr x • L.multiJones k := by
  induction k generalizing x with
  | zero =>
    rw [L.alg_eq_bot 0 0 le_rfl, StarSubalgebra.mem_bot] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [multiJones_zero, one_mul, mul_one, L.tr_algebraMap, Algebra.algebraMap_eq_smul_one]
  | succ k ih =>
    rw [L.multiJones_succ_mul_mul, L.star_asc_mul_mul_asc hx, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm, smul_mul_assoc, smul_smul, L.asc_mul_multiJones_mul_e_mul,
      ih (L.cond_mem 0 k x), L.tr_cond, mul_assoc (((L.modulus : ℂ) ^ 2) ^ k),
      L.modulus_sq_pow_mul_inv_modulus_sq_pow, mul_one, multiJones_succ, mul_smul_comm,
      smul_mul_assoc, smul_comm]

/-- The trace against the `k`-step Jones projection on `A 0 k`: `tr (f * x) = λ ^ k * tr x`. -/
theorem tr_multiJones_mul_of_mem {k : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 k) :
    L.tr (L.multiJones k * x) = ((L.modulus : ℂ)⁻¹ ^ 2) ^ k * L.tr x := by
  have h := congrArg L.tr (L.multiJones_mul_mul_multiJones hx)
  rwa [map_smul, smul_eq_mul, L.tr_multiJones, L.tr_mul_comm, ← mul_assoc, L.multiJones_mul_self,
    mul_comm] at h

/-- The Markov property of the `k`-step Jones projection on the right: `tr (f * w) = λ ^ k * tr w`
for `w` in `A k (2 k)`. -/
theorem tr_multiJones_mul {k : ℕ} {w : 𝔄} (hw : w ∈ L.alg k (2 * k)) :
    L.tr (L.multiJones k * w) = ((L.modulus : ℂ)⁻¹ ^ 2) ^ k * L.tr w := by
  induction k generalizing w with
  | zero => rw [multiJones_zero, one_mul, pow_zero, one_mul]
  | succ k ih =>
    have he := L.e_isStarProjection (k + 1) (by omega)
    have h1 : L.asc k (k + 1) = L.e (k + 1) * L.asc (k + 1) k := L.asc_succ' k k
    have hw₁ : L.cond (k + 2) (2 * (k + 1)) w ∈ L.alg (k + 2) (2 * (k + 1)) := L.cond_mem _ _ w
    have h2 : L.e (k + 1) * w * L.e (k + 1) = L.cond (k + 2) (2 * (k + 1)) w * L.e (k + 1) :=
      L.e_mul_mul_e' (k + 1) (2 * (k + 1)) (by omega) (by omega) w hw
    have h3 : L.e (k + 1) * L.cond (k + 2) (2 * (k + 1)) w =
        L.cond (k + 2) (2 * (k + 1)) w * L.e (k + 1) :=
      L.e_mul_comm_of_mem' (by omega) (by omega) hw₁
    obtain ⟨x₁, hx₁, hsx⟩ := exists_shift_eq (L := L) (i := k) (j := 2 * k)
      (L.alg_mono _ _ _ _ le_rfl (by omega) hw₁)
    obtain ⟨y, hy⟩ := exists_isShift (L := L) (i := k) (m := k) (x := x₁)
      (L.alg_mono _ _ _ _ le_rfl (by omega) hx₁)
    have hyw : y = L.cond (k + 2) (2 * (k + 1)) w := by
      rw [← hsx]
      exact (shift_eq (L.alg_mono _ _ _ _ le_rfl (by omega) hx₁) hy).symm
    have h5 : L.cond (k + 2) (2 * (k + 1)) w * L.asc k (k + 1) = L.asc k (k + 1) * x₁ := by
      rw [← hyw]
      exact hy.2
    have h4 : star (L.asc k (k + 1)) * w * L.asc k (k + 1) =
        ((L.modulus : ℂ)⁻¹ ^ 2) ^ k • (L.e (2 * k + 1) * x₁) := by
      calc star (L.asc k (k + 1)) * w * L.asc k (k + 1)
          = star (L.asc (k + 1) k) * (L.e (k + 1) * w * L.e (k + 1)) * L.asc (k + 1) k := by
            rw [h1, star_mul, he.isSelfAdjoint.star_eq]
            simp only [mul_assoc]
        _ = star (L.asc k (k + 1)) * (L.cond (k + 2) (2 * (k + 1)) w * L.asc k (k + 1)) := by
            rw [h2, h1, star_mul, he.isSelfAdjoint.star_eq, mul_assoc (star _) (L.e (k + 1)),
              ← mul_assoc (L.e (k + 1)), h3]
            simp only [mul_assoc]
            rw [← mul_assoc (L.e (k + 1)) (L.e (k + 1)), he.isIdempotentElem.eq]
        _ = _ := by
            rw [h5, ← mul_assoc, L.star_asc_mul_asc k k, smul_mul_assoc,
              show k + k + 1 = 2 * k + 1 by omega]
    have h7 : L.tr x₁ = L.tr w := by
      rw [← tr_shift (L := L) x₁, hsx, L.tr_cond]
    have hmem : x₁ * L.multiJones k ∈ L.alg 0 (2 * k + 1) :=
      mul_mem (L.alg_mono _ _ _ _ (Nat.zero_le _) (by omega) hx₁)
        (L.alg_mono _ _ _ _ le_rfl (by omega) (L.multiJones_mem k))
    calc L.tr (L.multiJones (k + 1) * w)
        = ((L.modulus : ℂ) ^ 2) ^ k *
            L.tr (L.multiJones k * (star (L.asc k (k + 1)) * w * L.asc k (k + 1))) := by
          rw [multiJones_succ, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc (_ * _),
            mul_assoc (L.asc k (k + 1)), L.tr_mul_comm]
          simp only [mul_assoc]
      _ = L.tr (x₁ * L.multiJones k * L.e (2 * k + 1)) := by
          rw [h4, mul_smul_comm, map_smul, smul_eq_mul, ← mul_assoc,
            L.modulus_sq_pow_mul_inv_modulus_sq_pow, one_mul, ← mul_assoc, L.tr_mul_comm,
            ← mul_assoc]
      _ = _ := by
          rw [L.tr_mul_e (by omega) hmem, L.tr_mul_comm, ih hx₁, h7, ← mul_assoc]
          exact congrArg (· * L.tr w) (pow_succ' _ k).symm

/-! ### The pull-down -/

/-- A dimension count: if right multiplication by `f` is injective on `S ≤ B` and `B * f` has at
most the dimension of `S`, then `B * f = S * f`. -/
private theorem exists_mem_mul_eq_of_finrank_le {B S : StarSubalgebra ℂ 𝔄} [FiniteDimensional ℂ B]
    [FiniteDimensional ℂ S] {f : 𝔄} (hSB : S ≤ B) (hinj : ∀ x ∈ S, x * f = 0 → x = 0)
    (hdim : finrank ℂ (B.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ f)) ≤ finrank ℂ S)
    {y : 𝔄} (hy : y ∈ B) : ∃ x ∈ S, x * f = y * f := by
  let M : Submodule ℂ 𝔄 := B.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ f)
  have hM : ∀ a ∈ S, a * f ∈ M := fun a ha =>
    Submodule.mem_map_of_mem (f := LinearMap.mulRight ℂ f) (hSB ha)
  let g : S →ₗ[ℂ] M :=
    { toFun := fun a => ⟨a.1 * f, hM a.1 a.2⟩
      map_add' := fun a b => Subtype.ext (add_mul a.1 b.1 f)
      map_smul' := fun c a => Subtype.ext (smul_mul_assoc c a.1 f) }
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun a ha => Subtype.ext ?_
    exact hinj a.1 a.2 (congrArg Subtype.val ha)
  have : FiniteDimensional ℂ M := Module.Finite.map _ _
  have hsurj : Function.Surjective g :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (LinearMap.finrank_le_finrank_of_injective hg) hdim)).1 hg
  obtain ⟨a, ha⟩ := hsurj ⟨y * f, Submodule.mem_map_of_mem (f := LinearMap.mulRight ℂ f) hy⟩
  exact ⟨a.1, a.2, congrArg Subtype.val ha⟩

/-- The space `A 0 (n + k) * f k` has at most the dimension of `A 0 n`, for `k ≤ n`. -/
theorem finrank_map_mulRight_multiJones_le (k : ℕ) : ∀ n, k ≤ n →
    finrank ℂ ((L.alg 0 (n + k)).toSubalgebra.toSubmodule.map
      (LinearMap.mulRight ℂ (L.multiJones k))) ≤ finrank ℂ (L.alg 0 n) := by
  induction k with
  | zero =>
    intro n _
    have := L.alg_finite 0 n
    exact Submodule.finrank_map_le _ (L.alg 0 n).toSubalgebra.toSubmodule
  | succ k ih =>
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have := L.alg_finite 0 (k + 1 + m + k)
    have hsub : (L.alg 0 (k + 1 + m + (k + 1))).toSubalgebra.toSubmodule.map
        (LinearMap.mulRight ℂ (L.multiJones (k + 1))) ≤
        ((L.alg 0 (k + 1 + m + k)).toSubalgebra.toSubmodule.map
          (LinearMap.mulRight ℂ (L.multiJones k))).map (LinearMap.mulRight ℂ
            ((((L.modulus : ℂ) ^ 2) ^ k * (((L.modulus : ℂ)⁻¹ ^ 2) ^ m)⁻¹) •
              (L.e (k + (k + m) + 1) * star (L.asc (k + k) (m + 1)) *
                star (L.asc k (k + 1))))) := by
      rintro _ ⟨x, hx, rfl⟩
      have hw : x * L.asc k (k + m) ∈ L.alg 0 (k + (k + m) + 1 + 1) :=
        mul_mem (L.alg_mono _ _ _ _ le_rfl (by omega) hx)
          (L.alg_mono _ _ _ _ (Nat.zero_le _) (by omega) (L.asc_mem k (k + m)))
      obtain ⟨b, hb, hbe⟩ := L.exists_mem_mul_e_eq (i := 0) (j := k + (k + m) + 1) (by omega) hw
      refine ⟨b * L.multiJones k, ⟨b, L.alg_mono _ _ _ _ le_rfl (by omega) hb, rfl⟩, ?_⟩
      show b * L.multiJones k * _ = x * L.multiJones (k + 1)
      have h1 : L.asc k (k + 1) * L.asc (k + k) (m + 1) =
          L.asc k (k + m) * L.e (k + (k + m) + 1) := by
        rw [L.asc_mul_asc k k m, L.asc_succ k (k + m)]
      have h2 : L.asc (k + k) (m + 1) * star (L.asc (k + k) (m + 1)) =
          ((L.modulus : ℂ)⁻¹ ^ 2) ^ m • L.e (k + k + 1) := L.asc_mul_star_asc (k + k) m
      have h3 : L.asc k (k + 1) * L.e (k + k + 1) = L.asc k (k + 1) := L.asc_mul_e k k
      have h4 : L.e (k + (k + m) + 1) * L.multiJones k =
          L.multiJones k * L.e (k + (k + m) + 1) := L.e_mul_multiJones_comm k (by omega)
      have h5 : star (L.asc (k + k) (m + 1)) * L.multiJones k =
          L.multiJones k * star (L.asc (k + k) (m + 1)) :=
        L.star_asc_mul_comm_of_mem (by omega) (m + 1) (L.multiJones_mem k)
      have h0 := pow_ne_zero m L.inv_modulus_sq_ne_zero
      have h6 : (((L.modulus : ℂ)⁻¹ ^ 2) ^ m)⁻¹ •
          (b * L.e (k + (k + m) + 1) * star (L.asc (k + k) (m + 1))) = x * L.asc k (k + 1) := by
        rw [hbe, mul_assoc x, ← h1, mul_assoc x, mul_assoc (L.asc k (k + 1)), h2, mul_smul_comm,
          h3, mul_smul_comm, inv_smul_smul₀ h0]
      calc b * L.multiJones k * ((((L.modulus : ℂ) ^ 2) ^ k * (((L.modulus : ℂ)⁻¹ ^ 2) ^ m)⁻¹) •
            (L.e (k + (k + m) + 1) * star (L.asc (k + k) (m + 1)) * star (L.asc k (k + 1))))
          = ((L.modulus : ℂ) ^ 2) ^ k • ((((L.modulus : ℂ)⁻¹ ^ 2) ^ m)⁻¹ •
              (b * L.e (k + (k + m) + 1) * star (L.asc (k + k) (m + 1))) * L.multiJones k *
                star (L.asc k (k + 1))) := by
            rw [mul_smul_comm, ← smul_smul, smul_mul_assoc, smul_mul_assoc]
            congr 2
            have h9 : L.e (k + (k + m) + 1) * star (L.asc (k + k) (m + 1)) * L.multiJones k =
                L.multiJones k * (L.e (k + (k + m) + 1) * star (L.asc (k + k) (m + 1))) := by
              rw [mul_assoc, h5, ← mul_assoc, h4, mul_assoc]
            rw [mul_assoc b (L.e _) (star _), mul_assoc b (L.e _ * star _) (L.multiJones k), h9]
            simp only [mul_assoc]
        _ = x * L.multiJones (k + 1) := by
            rw [h6, multiJones_succ, mul_smul_comm]
            simp only [mul_assoc]
    have h7 : Module.Finite ℂ ((L.alg 0 (k + 1 + m + k)).toSubalgebra.toSubmodule.map
        (LinearMap.mulRight ℂ (L.multiJones k))) := Module.Finite.map _ _
    have h8 : Module.Finite ℂ (((L.alg 0 (k + 1 + m + k)).toSubalgebra.toSubmodule.map
        (LinearMap.mulRight ℂ (L.multiJones k))).map (LinearMap.mulRight ℂ
          ((((L.modulus : ℂ) ^ 2) ^ k * (((L.modulus : ℂ)⁻¹ ^ 2) ^ m)⁻¹) •
            (L.e (k + (k + m) + 1) * star (L.asc (k + k) (m + 1)) *
              star (L.asc k (k + 1)))))) := Module.Finite.map _ _
    exact ((Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)).trans
      (ih (k + 1 + m) (by omega))

/-- Right multiplication by `f k` is injective on `A 0 k`. -/
theorem eq_zero_of_mul_multiJones_eq_zero {k : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 k)
    (h : x * L.multiJones k = 0) : x = 0 := by
  have h1 := L.multiJones_mul_mul_multiJones (mul_mem (star_mem hx) hx)
  rw [mul_assoc, mul_assoc, h, mul_zero, mul_zero] at h1
  exact L.eq_zero_of_tr_star_mul_self
    ((smul_eq_zero.1 h1.symm).resolve_right (L.multiJones_ne_zero k))

/-- The pull-down for the `k`-step Jones projection: every element of `A 0 (2 k) * f k` is
`x * f k` for some `x` in `A 0 k`. -/
theorem exists_mem_mul_multiJones_eq {k : ℕ} {y : 𝔄} (hy : y ∈ L.alg 0 (2 * k)) :
    ∃ x ∈ L.alg 0 k, x * L.multiJones k = y * L.multiJones k := by
  have := L.alg_finite 0 (2 * k)
  have := L.alg_finite 0 k
  refine exists_mem_mul_eq_of_finrank_le (L.alg_mono _ _ _ _ le_rfl (by omega))
    (fun x hx => L.eq_zero_of_mul_multiJones_eq_zero hx) ?_ hy
  have h := L.finrank_map_mulRight_multiJones_le k k le_rfl
  rwa [← two_mul] at h

/-- The `k`-step Jones projection implements the trace on `A k (2 k)`: `f * w * f = tr w • f`. -/
theorem multiJones_mul_mul_multiJones' {k : ℕ} {w : 𝔄} (hw : w ∈ L.alg k (2 * k)) :
    L.multiJones k * w * L.multiJones k = L.tr w • L.multiJones k := by
  obtain ⟨x, hx, hxw⟩ :=
    L.exists_mem_mul_multiJones_eq (L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl hw)
  have h2 : L.tr x = L.tr w := by
    have e1 := L.tr_multiJones_mul_of_mem hx
    rw [L.tr_mul_comm, hxw, L.tr_mul_comm, L.tr_multiJones_mul hw] at e1
    exact (mul_left_cancel₀ (pow_ne_zero k L.inv_modulus_sq_ne_zero) e1).symm
  rw [mul_assoc, ← hxw, ← mul_assoc, L.multiJones_mul_mul_multiJones hx, h2]

/-- Right multiplication by `f k` is injective on `A k (2 k)`. -/
theorem eq_zero_of_mul_multiJones_eq_zero' {k : ℕ} {w : 𝔄} (hw : w ∈ L.alg k (2 * k))
    (h : w * L.multiJones k = 0) : w = 0 := by
  have h1 := L.multiJones_mul_mul_multiJones' (mul_mem (star_mem hw) hw)
  rw [mul_assoc, mul_assoc, h, mul_zero, mul_zero] at h1
  exact L.eq_zero_of_tr_star_mul_self
    ((smul_eq_zero.1 h1.symm).resolve_right (L.multiJones_ne_zero k))

/-- The Markov condition on dimensions, iterated: `dim A i j = dim A (i + t) (j + t)`. -/
private theorem finrank_alg_add {i j : ℕ} (hij : i ≤ j) (t : ℕ) :
    finrank ℂ (L.alg i j) = finrank ℂ (L.alg (i + t) (j + t)) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [ih, L.finrank_alg_succ (i + t) (j + t) (by omega)]; rfl

/-- The mirror of the pull-down: every element of `A 0 (2 k) * f k` is `w * f k` for some `w`
in `A k (2 k)`. -/
theorem exists_mem_mul_multiJones_eq' {k : ℕ} {y : 𝔄} (hy : y ∈ L.alg 0 (2 * k)) :
    ∃ w ∈ L.alg k (2 * k), w * L.multiJones k = y * L.multiJones k := by
  have := L.alg_finite 0 (2 * k)
  have := L.alg_finite k (2 * k)
  refine exists_mem_mul_eq_of_finrank_le (L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl)
    (fun w hw => L.eq_zero_of_mul_multiJones_eq_zero' hw) ?_ hy
  have h := L.finrank_map_mulRight_multiJones_le k k le_rfl
  rw [← two_mul, L.finrank_alg_add (Nat.zero_le k) k, Nat.zero_add, ← two_mul] at h
  exact h

end LambdaLattice
