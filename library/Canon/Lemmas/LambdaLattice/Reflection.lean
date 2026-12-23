import Canon.Lemmas.LambdaLattice.MultiStep
import Canon.Lemmas.Subfactor.Gap.Dual

/-!
# The reflection of a standard λ-lattice

In the tower `A 0 0 ⊆ A 0 k ⊆ A 0 (2 k)` the multi-step Jones projection `f k` moves an element
`x` of `A 0 k` to the only element `w` of `A k (2 k)` with `w * f k = x * f k`. In a subfactor
this is `x ↦ J x* J` for the modular conjugation of the middle factor; in planar algebras it is
the rotation by half a turn. It is a trace-preserving anti-isomorphism of star-algebras
(`LambdaLattice.reflect`), which carries `A i j` onto `A (2 k - j) (2 k - i)` and `e j` to
`e (2 k - j)`. It is the source of the duality of the vertices of the two principal graphs and
of the associativity of the pair.

## Main results

* `LambdaLattice.reflect`: the reflection at level `k`.
* `LambdaLattice.reflect_mul`, `LambdaLattice.reflect_star`, `LambdaLattice.tr_reflect`: it is a
  trace-preserving anti-homomorphism of star-algebras on `A 0 k`.
* `LambdaLattice.reflect_succ_of_mem`, `LambdaLattice.reflect_succ_of_mem_dual`: the reflection
  at level `k + 1` is the 2-shift of that at level `k` on `A 0 k`, and the reflection of the
  dual lattice on `A 1 (k + 1)`.
* `LambdaLattice.reflect_mem`, `LambdaLattice.exists_reflect_eq`: the image of `A i j`.
* `LambdaLattice.reflect_e`: the image of a Jones projection.
-/

open Module

namespace LambdaLattice

universe u

variable {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

section

variable (L : LambdaLattice 𝔄)

/-- The reflection at level `k`: `d ^ (2 k)` times the expectation onto `A k (2 k)` of `x * f k`. -/
noncomputable def reflect (k : ℕ) : 𝔄 →ₗ[ℂ] 𝔄 :=
  ((L.modulus : ℂ) ^ 2) ^ k • (L.cond k (2 * k)).comp (LinearMap.mulRight ℂ (L.multiJones k))

/-- The expectation of the multi-step Jones projection onto `A k (2 k)` is `d ^ (-2 k)`. -/
theorem cond_multiJones (k : ℕ) :
    L.cond k (2 * k) (L.multiJones k) = ((L.modulus : ℂ)⁻¹ ^ 2) ^ k • (1 : 𝔄) :=
  L.cond_eq_of_tr_mul_eq ((L.alg _ _).smul_mem (one_mem _) _) fun z hz => by
    rw [smul_mul_assoc, one_mul, map_smul, smul_eq_mul, L.tr_multiJones_mul hz]

/-- An element of `A k (2 k)` with `w * f k = x * f k` is the reflection of `x`. -/
theorem reflect_eq_of_mul_eq {k : ℕ} {x w : 𝔄} (hw : w ∈ L.alg k (2 * k))
    (h : w * L.multiJones k = x * L.multiJones k) : L.reflect k x = w := by
  show ((L.modulus : ℂ) ^ 2) ^ k • L.cond k (2 * k) (x * L.multiJones k) = w
  rw [← h, L.cond_mul_of_mem_left hw, L.cond_multiJones, mul_smul_comm, mul_one, smul_smul,
    ← mul_pow, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2
      L.modulus_pos.ne')), one_pow, one_smul]

/-- The reflection takes its values in `A k (2 k)`. -/
theorem reflect_mem_alg (k : ℕ) (x : 𝔄) : L.reflect k x ∈ L.alg k (2 * k) :=
  (L.alg k (2 * k)).smul_mem (L.cond_mem _ _ _) _

/-- The defining equation of the reflection: `reflect k x * f k = x * f k` on `A 0 (2 k)`. -/
theorem reflect_mul_multiJones {k : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 (2 * k)) :
    L.reflect k x * L.multiJones k = x * L.multiJones k := by
  obtain ⟨w, hw, h⟩ := L.exists_mem_mul_multiJones_eq' hx
  rw [L.reflect_eq_of_mul_eq hw h, h]

/-- An element of `A 0 k` lies in `A 0 (2 k)`. -/
theorem mem_alg_two_mul {i k : ℕ} {x : 𝔄} (hx : x ∈ L.alg i k) : x ∈ L.alg 0 (2 * k) :=
  L.alg_mono i k 0 (2 * k) (Nat.zero_le i) (by omega) hx

/-- The reflection is unital. -/
theorem reflect_one (k : ℕ) : L.reflect k 1 = 1 :=
  L.reflect_eq_of_mul_eq (one_mem _) rfl

/-- The reflection preserves the trace on `A 0 k`. -/
theorem tr_reflect {k : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 k) : L.tr (L.reflect k x) = L.tr x := by
  have h := congrArg L.tr (L.reflect_mul_multiJones (L.mem_alg_two_mul hx))
  rw [L.tr_mul_comm, L.tr_multiJones_mul (L.reflect_mem_alg k x), L.tr_mul_comm,
    L.tr_multiJones_mul_of_mem hx] at h
  exact mul_left_cancel₀ (pow_ne_zero k L.inv_modulus_sq_ne_zero) h

/-- The reflection is injective on `A 0 k`. -/
theorem reflect_injective {k : ℕ} {x y : 𝔄} (hx : x ∈ L.alg 0 k) (hy : y ∈ L.alg 0 k)
    (h : L.reflect k x = L.reflect k y) : x = y := by
  refine sub_eq_zero.1 (L.eq_zero_of_mul_multiJones_eq_zero (sub_mem hx hy) ?_)
  rw [sub_mul, ← L.reflect_mul_multiJones (L.mem_alg_two_mul hx),
    ← L.reflect_mul_multiJones (L.mem_alg_two_mul hy), h, sub_self]

/-- The reflection carries `A 0 k` onto `A k (2 k)`. -/
theorem exists_reflect_eq_of_mem {k : ℕ} {w : 𝔄} (hw : w ∈ L.alg k (2 * k)) :
    ∃ x ∈ L.alg 0 k, L.reflect k x = w := by
  obtain ⟨x, hx, h⟩ := L.exists_mem_mul_multiJones_eq
    (L.alg_mono k (2 * k) 0 (2 * k) (Nat.zero_le k) le_rfl hw)
  exact ⟨x, hx, L.reflect_eq_of_mul_eq hw h.symm⟩

variable {L}

/-- In a standard lattice the reflection reverses products on `A 0 k`. -/
theorem IsStandard.reflect_mul (hst : L.IsStandard) {k : ℕ} {x y : 𝔄} (hx : x ∈ L.alg 0 k)
    (hy : y ∈ L.alg 0 k) : L.reflect k (x * y) = L.reflect k y * L.reflect k x := by
  refine L.reflect_eq_of_mul_eq (mul_mem (L.reflect_mem_alg k y) (L.reflect_mem_alg k x)) ?_
  rw [mul_assoc, L.reflect_mul_multiJones (L.mem_alg_two_mul hx), ← mul_assoc,
    ← hst 0 k k (2 * k) le_rfl (Nat.zero_le k) (by omega) x hx _ (L.reflect_mem_alg k y),
    mul_assoc, L.reflect_mul_multiJones (L.mem_alg_two_mul hy), ← mul_assoc]

/-- In a standard lattice the reflection commutes with the adjoint on `A 0 k`. -/
theorem IsStandard.reflect_star (hst : L.IsStandard) {k : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 k) :
    L.reflect k (star x) = star (L.reflect k x) := by
  refine L.reflect_eq_of_mul_eq (star_mem (L.reflect_mem_alg k x)) ?_
  generalize hw : L.reflect k x = w
  generalize hf : L.multiJones k = f
  have hwm : w ∈ L.alg k (2 * k) := hw ▸ L.reflect_mem_alg k x
  have hfs : star f = f := hf ▸ L.star_multiJones k
  have hwf : w * f = x * f := by
    rw [← hw, ← hf]
    exact L.reflect_mul_multiJones (L.mem_alg_two_mul hx)
  have hc : ∀ a ∈ L.alg 0 k, ∀ b ∈ L.alg k (2 * k), a * b = b * a := fun a ha b hb =>
    hst 0 k k (2 * k) le_rfl (Nat.zero_le k) (by omega) a ha b hb
  have hfx : f * star x = f * star w := by
    have := congrArg star hwf
    rw [star_mul, star_mul, hfs] at this
    exact this.symm
  -- the four terms of `‖(w* - x*) f‖²`
  have h3 : f * w * star x * f = f * (star w * w) * f := by
    calc f * w * star x * f = f * (w * star x) * f := by simp only [mul_assoc]
      _ = f * (star x * w) * f := by rw [hc _ (star_mem hx) _ hwm]
      _ = f * star w * w * f := by rw [← mul_assoc, hfx]
      _ = f * (star w * w) * f := by simp only [mul_assoc]
  have h4 : f * x * star w * f = f * (star w * w) * f := by
    calc f * x * star w * f = f * (x * star w) * f := by simp only [mul_assoc]
      _ = f * (star w * x) * f := by rw [hc _ hx _ (star_mem hwm)]
      _ = f * star w * (x * f) := by simp only [mul_assoc]
      _ = f * (star w * w) * f := by rw [← hwf]; simp only [mul_assoc]
  have h5 : f * (star w * w) * f = f * (star x * x) * f := by
    calc f * (star w * w) * f = f * star w * (w * f) := by simp only [mul_assoc]
      _ = f * star x * (x * f) := by rw [hwf, hfx]
      _ = f * (star x * x) * f := by simp only [mul_assoc]
  have hxtr : f * (x * star x) * f = f * (star x * x) * f := by
    rw [← hf, L.multiJones_mul_mul_multiJones (mul_mem hx (star_mem hx)),
      L.multiJones_mul_mul_multiJones (mul_mem (star_mem hx) hx), L.tr_mul_comm]
  have hwtr : f * (w * star w) * f = f * (star w * w) * f := by
    rw [← hf, L.multiJones_mul_mul_multiJones' (mul_mem hwm (star_mem hwm)),
      L.multiJones_mul_mul_multiJones' (mul_mem (star_mem hwm) hwm), L.tr_mul_comm]
  refine sub_eq_zero.1 (L.star_mul_self_eq_zero_iff.1 ?_)
  calc star (star w * f - star x * f) * (star w * f - star x * f)
      = f * (w * star w) * f - f * w * star x * f - f * x * star w * f
          + f * (x * star x) * f := by
        rw [star_sub, star_mul, star_mul, star_star, star_star, hfs]
        simp only [sub_mul, mul_sub, mul_assoc]
        abel
    _ = 0 := by rw [hwtr, h3, h4, h5, hxtr]; abel

variable (L)

/-- The word `e (i + 1) ⋯ e (i + m)` of the dual lattice, read in the lattice. -/
theorem coe_dual_asc (i m : ℕ) :
    ((L.dual.asc i m : L.dualCarrier) : 𝔄) = L.asc (i + 1) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [asc_succ, asc_succ, MulMemClass.coe_mul, ih, L.dual_e (by omega)]
    congr 2
    omega

/-- The multi-step Jones projection of the dual lattice is above that of the lattice one step
higher. -/
theorem dual_multiJones_mul_multiJones (k : ℕ) :
    ((L.dual.multiJones k : L.dualCarrier) : 𝔄) * L.multiJones (k + 1) =
      L.multiJones (k + 1) := by
  induction k with
  | zero => rw [multiJones_zero, OneMemClass.coe_one, one_mul]
  | succ k ih =>
    generalize hg : ((L.dual.multiJones k : L.dualCarrier) : 𝔄) = g at ih
    have hgm : g ∈ L.alg 1 (2 * k + 1) := hg ▸ L.dual.multiJones_mem k
    have hrec : ((L.dual.multiJones (k + 1) : L.dualCarrier) : 𝔄) =
        ((L.modulus : ℂ) ^ 2) ^ k •
          (L.asc (k + 1) (k + 1) * g * star (L.asc (k + 1) (k + 1))) := by
      rw [multiJones_succ, L.dual_modulus, SetLike.val_smul, MulMemClass.coe_mul,
        MulMemClass.coe_mul, StarMemClass.coe_star, L.coe_dual_asc, hg]
    have he := L.e_isStarProjection (2 * k + 2) (by omega)
    have hsplit : L.asc (k + 1) (k + 1 + 1) = L.asc (k + 1) (k + 1) * L.e (2 * k + 3) := by
      rw [asc_succ]
      congr 2
      omega
    have hstar : star (L.asc (k + 1) (k + 1)) * L.asc (k + 1) (k + 1) =
        ((L.modulus : ℂ)⁻¹ ^ 2) ^ k • L.e (2 * k + 2) := by
      rw [L.star_asc_mul_asc (k + 1) k, show k + 1 + k + 1 = 2 * k + 2 by omega]
    have habs : L.asc (k + 1) (k + 1) * L.e (2 * k + 2) = L.asc (k + 1) (k + 1) := by
      have := L.asc_mul_e (k + 1) k
      rwa [show k + 1 + k + 1 = 2 * k + 2 by omega] at this
    have hg2 : g * L.e (2 * k + 2) = L.e (2 * k + 2) * g :=
      (L.e_mul_comm_of_mem (by omega) hgm).symm
    have hg3 : g * L.e (2 * k + 3) = L.e (2 * k + 3) * g :=
      (L.e_mul_comm_of_mem (by omega) hgm).symm
    rw [hrec, L.multiJones_succ (k + 1), smul_mul_assoc, mul_smul_comm,
      smul_comm (((L.modulus : ℂ) ^ 2) ^ k)]
    congr 1
    rw [hsplit]
    calc ((L.modulus : ℂ) ^ 2) ^ k • (L.asc (k + 1) (k + 1) * g * star (L.asc (k + 1) (k + 1)) *
          (L.asc (k + 1) (k + 1) * L.e (2 * k + 3) * L.multiJones (k + 1) *
            star (L.asc (k + 1) (k + 1) * L.e (2 * k + 3))))
        = ((L.modulus : ℂ) ^ 2) ^ k • (L.asc (k + 1) (k + 1) * g *
            (star (L.asc (k + 1) (k + 1)) * L.asc (k + 1) (k + 1)) * L.e (2 * k + 3) *
              L.multiJones (k + 1) * star (L.asc (k + 1) (k + 1) * L.e (2 * k + 3))) := by
          simp only [mul_assoc]
      _ = L.asc (k + 1) (k + 1) * g * L.e (2 * k + 2) * L.e (2 * k + 3) *
            L.multiJones (k + 1) * star (L.asc (k + 1) (k + 1) * L.e (2 * k + 3)) := by
          rw [hstar, mul_smul_comm]
          simp only [smul_mul_assoc]
          rw [smul_smul, ← mul_pow, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2
            (Complex.ofReal_ne_zero.2 L.modulus_pos.ne')), one_pow, one_smul]
      _ = L.asc (k + 1) (k + 1) * L.e (2 * k + 3) * (g * L.multiJones (k + 1)) *
            star (L.asc (k + 1) (k + 1) * L.e (2 * k + 3)) := by
          rw [mul_assoc (L.asc (k + 1) (k + 1)) g, hg2, ← mul_assoc, habs,
            mul_assoc (L.asc (k + 1) (k + 1)) g, hg3, ← mul_assoc]
          simp only [mul_assoc]
      _ = _ := by rw [ih]

variable {L}

/-- On `A 0 k` the reflection at level `k + 1` is the 2-shift of that at level `k`. -/
theorem reflect_succ_of_mem {k : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 k) :
    L.reflect (k + 1) x = L.shift (L.reflect k x) := by
  have hw := L.reflect_mem_alg k x
  obtain ⟨y, hy⟩ := exists_isShift (L := L) (i := k) (m := k) (x := L.reflect k x)
    (L.alg_mono _ _ _ _ le_rfl (by omega) hw)
  have hys : L.shift (L.reflect k x) = y :=
    shift_eq (L.alg_mono _ _ _ _ le_rfl (by omega) hw) hy
  rw [hys]
  refine L.reflect_eq_of_mul_eq (L.alg_mono _ _ _ _ (by omega) (by omega) hy.1) ?_
  have hcomm : ∀ m, x * L.asc k m = L.asc k m * x := by
    intro m
    induction m with
    | zero => rw [asc_zero, one_mul, mul_one]
    | succ m ih =>
      rw [asc_succ, ← mul_assoc, ih, mul_assoc, ← L.e_mul_comm_of_mem (by omega) hx, mul_assoc]
  rw [multiJones_succ, mul_smul_comm, mul_smul_comm]
  congr 1
  calc y * (L.asc k (k + 1) * L.multiJones k * star (L.asc k (k + 1)))
      = y * L.asc k (k + 1) * (L.multiJones k * star (L.asc k (k + 1))) := by
        simp only [mul_assoc]
    _ = L.asc k (k + 1) * (L.reflect k x * L.multiJones k) * star (L.asc k (k + 1)) := by
        rw [hy.2]
        simp only [mul_assoc]
    _ = x * (L.asc k (k + 1) * L.multiJones k * star (L.asc k (k + 1))) := by
        rw [L.reflect_mul_multiJones (L.mem_alg_two_mul hx), ← mul_assoc, ← hcomm]
        simp only [mul_assoc]

/-- On `A 1 (k + 1)` the reflection at level `k + 1` is the reflection of the dual lattice at
level `k`. -/
theorem reflect_succ_of_mem_dual {k : ℕ} {x : L.dualCarrier} (hx : x ∈ L.dual.alg 0 k) :
    L.reflect (k + 1) (x : 𝔄) = (L.dual.reflect k x : 𝔄) := by
  refine L.reflect_eq_of_mul_eq ?_ ?_
  · exact L.alg_mono (k + 1) (2 * k + 1) (k + 1) (2 * (k + 1)) le_rfl (by omega)
      (L.dual.reflect_mem_alg k x)
  · have h := congrArg (fun z : L.dualCarrier => (z : 𝔄))
      (L.dual.reflect_mul_multiJones (L.dual.mem_alg_two_mul hx))
    simp only [MulMemClass.coe_mul] at h
    rw [← L.dual_multiJones_mul_multiJones k, ← mul_assoc, h, mul_assoc]

end

/-- The reflection carries `A i j` into `A (2 k - j) (2 k - i)`, for `j ≤ k`. -/
theorem reflect_mem (L : LambdaLattice 𝔄) {i j k : ℕ} (hjk : j ≤ k) {x : 𝔄}
    (hx : x ∈ L.alg i j) : L.reflect k x ∈ L.alg (2 * k - j) (2 * k - i) := by
  induction k generalizing i j 𝔄 with
  | zero =>
    rw [L.alg_eq_bot i j (by omega), StarSubalgebra.mem_bot] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [Algebra.algebraMap_eq_smul_one, map_smul, reflect_one]
    exact (L.alg _ _).smul_mem (one_mem _) _
  | succ k ih =>
    by_cases hji : j ≤ i
    · rw [L.alg_eq_bot i j hji, StarSubalgebra.mem_bot] at hx
      obtain ⟨c, rfl⟩ := hx
      rw [Algebra.algebraMap_eq_smul_one, map_smul, reflect_one]
      exact (L.alg _ _).smul_mem (one_mem _) _
    rcases Nat.lt_or_ge j (k + 1) with hlt | hge
    · rw [reflect_succ_of_mem (L.alg_mono i j 0 k (Nat.zero_le i) (by omega) hx),
        show 2 * (k + 1) - j = 2 * k - j + 2 by omega,
        show 2 * (k + 1) - i = 2 * k - i + 2 by omega]
      exact shift_mem (ih L (by omega) hx)
    · obtain rfl : j = k + 1 := by omega
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [show 2 * (k + 1) - (k + 1) = k + 1 by omega, Nat.sub_zero]
        exact L.reflect_mem_alg (k + 1) x
      · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        obtain ⟨y, hy, rfl⟩ : ∃ y : L.dualCarrier, y ∈ L.dual.alg i k ∧ (y : 𝔄) = x :=
          ⟨⟨x, L.alg_succ_le_dualCarrier i k hx⟩, hx, rfl⟩
        rw [reflect_succ_of_mem_dual (L.dual.alg_mono i k 0 k (Nat.zero_le i) le_rfl hy)]
        have h := ih L.dual le_rfl hy
        have h' : (L.dual.reflect k y : 𝔄) ∈ L.alg (2 * k - k + 1) (2 * k - i + 1) := h
        rwa [show 2 * k - k + 1 = 2 * (k + 1) - (k + 1) by omega,
          show 2 * k - i + 1 = 2 * (k + 1) - (i + 1) by omega] at h'

/-- The Markov condition on dimensions, iterated. -/
theorem finrank_alg_add_left (L : LambdaLattice 𝔄) {i j : ℕ} (hij : i ≤ j) (t : ℕ) :
    finrank ℂ (L.alg i j) = finrank ℂ (L.alg (i + t) (j + t)) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [ih, L.finrank_alg_succ (i + t) (j + t) (by omega)]; rfl

/-- The algebras that mirror each other in the middle of `A 0 n` have the same dimension. -/
theorem finrank_alg_reflect (L : LambdaLattice 𝔄) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    finrank ℂ (L.alg (2 * k - j) (2 * k - i)) = finrank ℂ (L.alg i j) := by
  rw [L.finrank_alg_add_left hij (2 * k - i - j),
    show i + (2 * k - i - j) = 2 * k - j by omega, show j + (2 * k - i - j) = 2 * k - i by omega]

/-- The reflection carries `A i j` onto `A (2 k - j) (2 k - i)`, for `i ≤ j ≤ k`. -/
theorem exists_reflect_eq (L : LambdaLattice 𝔄) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) {w : 𝔄}
    (hw : w ∈ L.alg (2 * k - j) (2 * k - i)) : ∃ x ∈ L.alg i j, L.reflect k x = w := by
  have := L.alg_finite i j
  have := L.alg_finite (2 * k - j) (2 * k - i)
  let g : L.alg i j →ₗ[ℂ] L.alg (2 * k - j) (2 * k - i) :=
    { toFun := fun x => ⟨L.reflect k x, L.reflect_mem hjk x.2⟩
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      map_smul' := fun c x => Subtype.ext (map_smul _ _ _) }
  have hg : Function.Injective g := fun x y h => Subtype.ext <| L.reflect_injective
    (L.alg_mono i j 0 k (Nat.zero_le i) hjk x.2) (L.alg_mono i j 0 k (Nat.zero_le i) hjk y.2)
    (congrArg Subtype.val h)
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (L.finrank_alg_reflect hij hjk).symm).1 hg ⟨w, hw⟩
  exact ⟨x, x.2, congrArg Subtype.val hx⟩

/-- The reflection carries `e j` to `e (2 k - j)`, for `1 ≤ j` and `j + 1 ≤ k`. -/
theorem reflect_e (L : LambdaLattice 𝔄) {j k : ℕ} (hj : 1 ≤ j) (hjk : j + 1 ≤ k) :
    L.reflect k (L.e j) = L.e (2 * k - j) := by
  induction k generalizing j 𝔄 with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge (j + 1) (k + 1) with hlt | hge
    · rw [reflect_succ_of_mem (L.alg_mono (j - 1) (j + 1) 0 k (Nat.zero_le _) (by omega)
        (L.e_mem j hj)), ih L hj (by omega), shift_e (by omega)]
      congr 1
      omega
    · obtain rfl : k = j := by omega
      rcases Nat.lt_or_ge 1 k with h2 | h1
      · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
        rw [← L.dual_e (j := i) (by omega), reflect_succ_of_mem_dual
          (L.dual.alg_mono (i - 1) (i + 1) 0 (i + 1) (Nat.zero_le _) le_rfl
            (L.dual.e_mem i (by omega))), ih L.dual (by omega) le_rfl, L.dual_e (by omega)]
        congr 1
        omega
      · obtain rfl : k = 1 := by omega
        refine L.reflect_eq_of_mul_eq
          (L.alg_mono 2 4 2 4 le_rfl le_rfl (L.e_mem 3 (by omega))) ?_
        show L.e 3 * L.multiJones 2 = L.e 1 * L.multiJones 2
        have h1 := L.e_isStarProjection 1 le_rfl
        have h2' := L.e_isStarProjection 2 (by omega)
        have h3 := L.e_isStarProjection 3 (by omega)
        have h13 := L.e_mul_comm 1 3 le_rfl le_rfl
        have hf : L.multiJones 2 =
            ((L.modulus : ℂ) ^ 2) • (L.e 2 * L.e 3 * L.e 1 * (L.e 3 * L.e 2)) := by
          have e01 : L.asc 0 1 = L.e 1 := by rw [asc_succ, asc_zero, one_mul]
          have e12 : L.asc 1 (1 + 1) = L.e 2 * L.e 3 := by
            rw [asc_succ, asc_succ, asc_zero, one_mul]
          have hm1 : L.multiJones 1 = L.e 1 := by
            rw [show (1 : ℕ) = 0 + 1 from rfl, multiJones_succ, multiJones_zero, pow_zero,
              one_smul, e01, mul_one, h1.isSelfAdjoint.star_eq, h1.isIdempotentElem.eq]
          rw [show (2 : ℕ) = 1 + 1 from rfl, multiJones_succ, hm1, pow_one, e12, star_mul,
            h3.isSelfAdjoint.star_eq, h2'.isSelfAdjoint.star_eq]
        rw [hf, mul_smul_comm, mul_smul_comm]
        congr 1
        have e323 : L.e 3 * L.e 2 * L.e 3 = ((L.modulus : ℂ)⁻¹ ^ 2) • L.e 3 :=
          L.e_succ_mul_e_mul_e_succ 2 (by omega)
        have e121 : L.e 1 * L.e 2 * L.e 1 = ((L.modulus : ℂ)⁻¹ ^ 2) • L.e 1 :=
          L.e_mul_e_succ_mul_e 1 le_rfl
        calc L.e 3 * (L.e 2 * L.e 3 * L.e 1 * (L.e 3 * L.e 2))
            = (L.e 3 * L.e 2 * L.e 3) * L.e 1 * L.e 3 * L.e 2 := by simp only [mul_assoc]
          _ = ((L.modulus : ℂ)⁻¹ ^ 2) • (L.e 1 * (L.e 3 * L.e 2)) := by
              rw [e323]
              simp only [smul_mul_assoc]
              rw [← h13, mul_assoc (L.e 1) (L.e 3) (L.e 3), h3.isIdempotentElem.eq]
              simp only [mul_assoc]
          _ = (L.e 1 * L.e 2 * L.e 1) * (L.e 3 * L.e 2) := by rw [e121, smul_mul_assoc]
          _ = L.e 1 * L.e 2 * (L.e 1 * L.e 3) * L.e 3 * L.e 2 := by
              rw [mul_assoc (L.e 1 * L.e 2) (L.e 1 * L.e 3), mul_assoc (L.e 1) (L.e 3) (L.e 3),
                h3.isIdempotentElem.eq]
              simp only [mul_assoc]
          _ = L.e 1 * (L.e 2 * L.e 3 * L.e 1 * (L.e 3 * L.e 2)) := by
              rw [h13]
              simp only [mul_assoc]

end LambdaLattice
