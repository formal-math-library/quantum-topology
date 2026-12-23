import Canon.Lemmas.LambdaLattice.Basic

/-!
# The 2-shift of a λ-lattice

A λ-lattice carries an injective endomorphism of its union, the 2-shift, which maps each algebra
`A i j` onto `A (i + 2) (j + 2)`, each Jones projection `e k` to `e (k + 2)`, and preserves the
trace (Bisch; Chen, Prop. 1.3.3). For `x` in `A i n` it is the element `y` of `A (i + 2) (n + 2)`
with `y u = u x`, where `u` is the word `e (i + 1) e (i + 2) ⋯ e (n + 1)`.

* Words in the Jones projections: `LambdaLattice.asc`, with
  `u u* = λ ^ m e (i + 1)` and `u* u = λ ^ m e (i + m + 1)`.
* The vertical pull-down `LambdaLattice.exists_mem_mul_e_eq'`:
  `A i m * e (i + 1) = A (i + 1) m * e (i + 1)`, from the Markov conditions on the dimensions.
* The shift relation `LambdaLattice.IsShift`: existence, uniqueness, and independence of the
  length of the word and of the row.
* The 2-shift `LambdaLattice.shift`: it is a homomorphism of star-algebras
  (`LambdaLattice.shiftHom`), preserves the trace (`LambdaLattice.tr_shift`), is injective,
  carries `e k` to `e (k + 2)` (`LambdaLattice.shift_e`), and `x` lies in `A i j` exactly when
  its shift lies in `A (i + 2) (j + 2)` (`LambdaLattice.shift_mem_iff`,
  `LambdaLattice.exists_shift_eq`); the same for its iterates.
-/

open Module

namespace LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  (L : LambdaLattice 𝔄)

/-! ### Words in the Jones projections -/

/-- The ascending word `e (i + 1) * e (i + 2) * ⋯ * e (i + m)` in the Jones projections. -/
def asc (i : ℕ) : ℕ → 𝔄
  | 0 => 1
  | m + 1 => asc i m * L.e (i + m + 1)

/-- The empty word is `1`. -/
@[simp]
theorem asc_zero (i : ℕ) : L.asc i 0 = 1 := rfl

/-- The ascending word ends with `e (i + m + 1)`. -/
theorem asc_succ (i m : ℕ) : L.asc i (m + 1) = L.asc i m * L.e (i + m + 1) := rfl

/-- The ascending word begins with `e (i + 1)`. -/
theorem asc_succ' (i m : ℕ) : L.asc i (m + 1) = L.e (i + 1) * L.asc (i + 1) m := by
  induction m with
  | zero => rw [asc_succ, asc_zero, asc_zero, one_mul, mul_one, Nat.add_zero]
  | succ m ih =>
    rw [asc_succ, ih, asc_succ, mul_assoc]
    congr 3
    omega

/-- The ascending word `e (i + 1) * ⋯ * e (i + m)` lies in `A i (i + m + 1)`. -/
theorem asc_mem (i m : ℕ) : L.asc i m ∈ L.alg i (i + m + 1) := by
  induction m with
  | zero => exact one_mem _
  | succ m ih =>
    rw [asc_succ]
    refine mul_mem (L.alg_mono i (i + m + 1) i (i + (m + 1) + 1) le_rfl (by omega) ih) ?_
    exact L.alg_mono _ _ _ _ (by omega) (by omega) (L.e_mem (i + m + 1) (by omega))

/-- A nonempty ascending word absorbs its last letter on the right. -/
theorem asc_mul_e (i m : ℕ) : L.asc i (m + 1) * L.e (i + m + 1) = L.asc i (m + 1) := by
  rw [asc_succ, mul_assoc, (L.e_isStarProjection (i + m + 1) (by omega)).isIdempotentElem.eq]

/-- A nonempty ascending word absorbs its first letter on the left. -/
theorem e_mul_asc (i m : ℕ) : L.e (i + 1) * L.asc i (m + 1) = L.asc i (m + 1) := by
  rw [asc_succ', ← mul_assoc, (L.e_isStarProjection (i + 1) (by omega)).isIdempotentElem.eq]

/-- `e (i + 1) ⋯ e (i + m + 1) ⋯ e (i + 1) = λ ^ m e (i + 1)`. -/
theorem asc_mul_star_asc (i m : ℕ) :
    L.asc i (m + 1) * star (L.asc i (m + 1)) = ((L.modulus : ℂ)⁻¹ ^ 2) ^ m • L.e (i + 1) := by
  induction m with
  | zero =>
    rw [asc_succ, asc_zero, one_mul, Nat.add_zero, pow_zero, one_smul,
      (L.e_isStarProjection (i + 1) (by omega)).isSelfAdjoint.star_eq,
      (L.e_isStarProjection (i + 1) (by omega)).isIdempotentElem.eq]
  | succ m ih =>
    have h1 := L.e_isStarProjection (i + (m + 1) + 1) (by omega)
    have h2 := L.e_isStarProjection (i + m + 1) (by omega)
    have h3 := L.e_mul_e_succ_mul_e (i + m + 1) (by omega)
    have key : L.asc i (m + 1 + 1) * star (L.asc i (m + 1 + 1)) =
        ((L.modulus : ℂ)⁻¹ ^ 2) • (L.asc i (m + 1) * star (L.asc i (m + 1))) := by
      rw [L.asc_succ i (m + 1), star_mul, h1.isSelfAdjoint.star_eq]
      have : L.asc i (m + 1) * L.e (i + (m + 1) + 1) *
          (L.e (i + (m + 1) + 1) * star (L.asc i (m + 1))) =
          L.asc i (m + 1) * L.e (i + (m + 1) + 1) * star (L.asc i (m + 1)) := by
        rw [mul_assoc, ← mul_assoc (L.e (i + (m + 1) + 1)), h1.isIdempotentElem.eq, mul_assoc]
      rw [this, L.asc_succ i m, star_mul, h2.isSelfAdjoint.star_eq]
      have : L.asc i m * L.e (i + m + 1) * L.e (i + (m + 1) + 1) *
          (L.e (i + m + 1) * star (L.asc i m)) =
          L.asc i m * (L.e (i + m + 1) * L.e (i + m + 1 + 1) * L.e (i + m + 1)) *
            star (L.asc i m) := by
        simp only [mul_assoc]
        rfl
      rw [this, h3, mul_smul_comm, smul_mul_assoc]
      congr 1
      simp only [mul_assoc]
      rw [← mul_assoc (L.e (i + m + 1)), h2.isIdempotentElem.eq]
    rw [key, ih, smul_smul, ← pow_succ']

/-- `e (i + m + 1) ⋯ e (i + 1) ⋯ e (i + m + 1) = λ ^ m e (i + m + 1)`. -/
theorem star_asc_mul_asc (i m : ℕ) :
    star (L.asc i (m + 1)) * L.asc i (m + 1) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ m • L.e (i + m + 1) := by
  induction m with
  | zero =>
    rw [asc_succ, asc_zero, one_mul, Nat.add_zero, pow_zero, one_smul,
      (L.e_isStarProjection (i + 1) (by omega)).isSelfAdjoint.star_eq,
      (L.e_isStarProjection (i + 1) (by omega)).isIdempotentElem.eq]
  | succ m ih =>
    have h1 := L.e_isStarProjection (i + (m + 1) + 1) (by omega)
    have h3 := L.e_succ_mul_e_mul_e_succ (i + m + 1) (by omega)
    rw [L.asc_succ i (m + 1), star_mul, h1.isSelfAdjoint.star_eq]
    have : L.e (i + (m + 1) + 1) * star (L.asc i (m + 1)) *
        (L.asc i (m + 1) * L.e (i + (m + 1) + 1)) =
        L.e (i + (m + 1) + 1) * (star (L.asc i (m + 1)) * L.asc i (m + 1)) *
          L.e (i + (m + 1) + 1) := by
      simp only [mul_assoc]
    rw [this, ih, mul_smul_comm, smul_mul_assoc]
    have : L.e (i + (m + 1) + 1) * L.e (i + m + 1) * L.e (i + (m + 1) + 1) =
        ((L.modulus : ℂ)⁻¹ ^ 2) • L.e (i + (m + 1) + 1) := h3
    rw [this, smul_smul, ← pow_succ]

/-! ### The vertical pull-down -/

/-- If `p q p = c p` with `c ≠ 0`, the space `B p` has at most the dimension of `B q`. -/
theorem finrank_map_mulRight_le {B : StarSubalgebra ℂ 𝔄} [FiniteDimensional ℂ B] {p q : 𝔄}
    {c : ℂ} (hc : c ≠ 0) (hp : p ∈ B) (h : p * q * p = c • p) :
    finrank ℂ (B.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ p)) ≤
      finrank ℂ (B.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ q)) := by
  have hmem : ∀ z ∈ B.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ p),
      LinearMap.mulRight ℂ q z ∈ B.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ q) := by
    rintro z ⟨b, hb, rfl⟩
    exact ⟨b * p, (mul_mem (show b ∈ B from hb) hp : b * p ∈ B), rfl⟩
  have : FiniteDimensional ℂ (B.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ q)) :=
    Module.Finite.map _ _
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (LinearMap.mulRight ℂ q).restrict hmem) ?_
  refine (injective_iff_map_eq_zero _).2 fun z hz => Subtype.ext ?_
  obtain ⟨b, -, hb⟩ := z.2
  have h1 : (z : 𝔄) * q = 0 := congrArg Subtype.val hz
  have h2 : (z : 𝔄) * q * p = c • (z : 𝔄) := by
    rw [← hb, LinearMap.mulRight_apply, mul_assoc, mul_assoc, ← mul_assoc p, h, mul_smul_comm]
  rw [h1, zero_mul] at h2
  exact (smul_eq_zero.1 h2.symm).resolve_left hc

/-- The spaces `B * e k` and `B * e (k + 1)` have the same dimension, for a finite-dimensional
algebra `B` that contains both projections. -/
theorem finrank_map_mulRight_e_succ {B : StarSubalgebra ℂ 𝔄} [FiniteDimensional ℂ B] {k : ℕ}
    (hk : 1 ≤ k) (h1 : L.e k ∈ B) (h2 : L.e (k + 1) ∈ B) :
    finrank ℂ (B.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (L.e k))) =
      finrank ℂ (B.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (L.e (k + 1)))) :=
  le_antisymm
    (finrank_map_mulRight_le L.inv_modulus_sq_ne_zero h1 (L.e_mul_e_succ_mul_e k hk))
    (finrank_map_mulRight_le L.inv_modulus_sq_ne_zero h2 (L.e_succ_mul_e_mul_e_succ k hk))

/-- The space `A i (m + 1) * e (i + 1)` has the dimension of `A (i + 1) (m + 1)`. -/
theorem finrank_alg_mul_e' {i m : ℕ} (him : i + 1 ≤ m) :
    finrank ℂ ((L.alg i (m + 1)).toSubalgebra.toSubmodule.map
      (LinearMap.mulRight ℂ (L.e (i + 1)))) = finrank ℂ (L.alg (i + 1) (m + 1)) := by
  have := L.alg_finite i (m + 1)
  have key : ∀ t, i + 1 + t ≤ m →
      finrank ℂ ((L.alg i (m + 1)).toSubalgebra.toSubmodule.map
        (LinearMap.mulRight ℂ (L.e (i + 1)))) =
      finrank ℂ ((L.alg i (m + 1)).toSubalgebra.toSubmodule.map
        (LinearMap.mulRight ℂ (L.e (i + 1 + t)))) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [ih (by omega)]
      exact L.finrank_map_mulRight_e_succ (by omega)
        (L.alg_mono _ _ _ _ (by omega) (by omega) (L.e_mem (i + 1 + t) (by omega)))
        (L.alg_mono _ _ _ _ (by omega) (by omega) (L.e_mem (i + 1 + t + 1) (by omega)))
  have h3 := key (m - (i + 1)) (by omega)
  have h4 : i + 1 + (m - (i + 1)) = m := by omega
  rw [h4] at h3
  rw [h3, L.finrank_alg_mul_e i m him, L.finrank_alg_succ i m (by omega)]

/-- The vertical pull-down: every element of `A i (m + 1) * e (i + 1)` is `a * e (i + 1)` for
some `a` in `A (i + 1) (m + 1)`. -/
theorem exists_mem_mul_e_eq' {i m : ℕ} (him : i + 1 ≤ m) {x : 𝔄} (hx : x ∈ L.alg i (m + 1)) :
    ∃ a ∈ L.alg (i + 1) (m + 1), a * L.e (i + 1) = x * L.e (i + 1) := by
  have := L.alg_finite (i + 1) (m + 1)
  have := L.alg_finite i (m + 1)
  let M : Submodule ℂ 𝔄 :=
    (L.alg i (m + 1)).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (L.e (i + 1)))
  have hM : ∀ a ∈ L.alg (i + 1) (m + 1), a * L.e (i + 1) ∈ M := fun a ha =>
    Submodule.mem_map_of_mem (f := LinearMap.mulRight ℂ (L.e (i + 1)))
      (L.alg_mono (i + 1) (m + 1) i (m + 1) (by omega) le_rfl ha)
  let f : L.alg (i + 1) (m + 1) →ₗ[ℂ] M :=
    { toFun := fun a => ⟨a.1 * L.e (i + 1), hM a.1 a.2⟩
      map_add' := fun a b => Subtype.ext (add_mul a.1 b.1 (L.e (i + 1)))
      map_smul' := fun c a => Subtype.ext (smul_mul_assoc c a.1 (L.e (i + 1))) }
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun a ha => Subtype.ext ?_
    exact L.eq_zero_of_mul_e_eq_zero' (by omega) a.2 (congrArg Subtype.val ha)
  have : FiniteDimensional ℂ M := Module.Finite.map _ _
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (L.finrank_alg_mul_e' him).symm).1 hf
  obtain ⟨a, ha⟩ := hsurj ⟨x * L.e (i + 1), Submodule.mem_map_of_mem
    (f := LinearMap.mulRight ℂ (L.e (i + 1))) hx⟩
  exact ⟨a.1, a.2, congrArg Subtype.val ha⟩

/-! ### The shift relation -/

/-- `y` is the 2-shift of `x`, computed in the row `i` with the word of length `m + 1`:
`y` lies in `A (i + 2) (i + m + 2)` and `y * (e (i + 1) ⋯ e (i + m + 1)) =
(e (i + 1) ⋯ e (i + m + 1)) * x`. -/
def IsShift (i m : ℕ) (x y : 𝔄) : Prop :=
  y ∈ L.alg (i + 2) (i + m + 2) ∧ y * L.asc i (m + 1) = L.asc i (m + 1) * x

variable {L}

/-- Right multiplication by the word `e (i + 1) ⋯ e (i + m + 1)` is injective on `A (i + 1) n`. -/
theorem eq_of_mul_asc_eq {i m n : ℕ} {y y' : 𝔄} (hy : y ∈ L.alg (i + 1) n)
    (hy' : y' ∈ L.alg (i + 1) n) (h : y * L.asc i (m + 1) = y' * L.asc i (m + 1)) : y = y' := by
  have h1 : (y - y') * L.asc i (m + 1) * star (L.asc i (m + 1)) = 0 := by
    rw [sub_mul, h, sub_self, zero_mul]
  rw [mul_assoc, L.asc_mul_star_asc, mul_smul_comm] at h1
  have h2 := (smul_eq_zero.1 h1).resolve_left (pow_ne_zero m L.inv_modulus_sq_ne_zero)
  exact sub_eq_zero.1 (L.eq_zero_of_mul_e_eq_zero' (by omega) (sub_mem hy hy') h2)

/-- The shift relation determines `y`. -/
theorem IsShift.unique {i m : ℕ} {x y y' : 𝔄} (h : L.IsShift i m x y) (h' : L.IsShift i m x y') :
    y = y' :=
  eq_of_mul_asc_eq (L.alg_mono _ _ _ _ (by omega) le_rfl h.1)
    (L.alg_mono _ _ _ _ (by omega) le_rfl h'.1) (h.2.trans h'.2.symm)

/-- The shift relation in the form `λ ^ m (y e (i + 1)) = u x u*`, where `u` is the word
`e (i + 1) ⋯ e (i + m + 1)`. -/
theorem IsShift.smul_mul_e {i m : ℕ} {x y : 𝔄} (h : L.IsShift i m x y) :
    ((L.modulus : ℂ)⁻¹ ^ 2) ^ m • (y * L.e (i + 1)) =
      L.asc i (m + 1) * x * star (L.asc i (m + 1)) := by
  rw [← h.2, mul_assoc, L.asc_mul_star_asc, mul_smul_comm]

/-- The shift relation follows from its form `λ ^ m (y e (i + 1)) = u x u*`. -/
theorem isShift_of_smul_mul_e {i m : ℕ} {x y : 𝔄} (hx : x ∈ L.alg i (i + m))
    (hy : y ∈ L.alg (i + 2) (i + m + 2))
    (h : ((L.modulus : ℂ)⁻¹ ^ 2) ^ m • (y * L.e (i + 1)) =
      L.asc i (m + 1) * x * star (L.asc i (m + 1))) : L.IsShift i m x y := by
  refine ⟨hy, ?_⟩
  have h0 := pow_ne_zero m L.inv_modulus_sq_ne_zero
  have h1 : ((L.modulus : ℂ)⁻¹ ^ 2) ^ m • (y * L.asc i (m + 1)) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ m • (L.asc i (m + 1) * x) := by
    calc ((L.modulus : ℂ)⁻¹ ^ 2) ^ m • (y * L.asc i (m + 1))
        = (((L.modulus : ℂ)⁻¹ ^ 2) ^ m • (y * L.e (i + 1))) * L.asc i (m + 1) := by
          rw [smul_mul_assoc, mul_assoc, L.e_mul_asc]
      _ = L.asc i (m + 1) * x * (star (L.asc i (m + 1)) * L.asc i (m + 1)) := by
          rw [h, mul_assoc]
      _ = ((L.modulus : ℂ)⁻¹ ^ 2) ^ m • (L.asc i (m + 1) * x * L.e (i + m + 1)) := by
          rw [L.star_asc_mul_asc, mul_smul_comm]
      _ = ((L.modulus : ℂ)⁻¹ ^ 2) ^ m • (L.asc i (m + 1) * x) := by
          rw [mul_assoc, ← L.e_mul_comm_of_mem (by omega) hx, ← mul_assoc, L.asc_mul_e]
  exact smul_right_injective 𝔄 h0 h1

/-- Every element of `A i (i + m)` has a 2-shift. -/
theorem exists_isShift {i m : ℕ} {x : 𝔄} (hx : x ∈ L.alg i (i + m)) : ∃ y, L.IsShift i m x y := by
  have h0 := pow_ne_zero m L.inv_modulus_sq_ne_zero
  set u := L.asc i (m + 1) with hu
  have hu' : u ∈ L.alg i (i + m + 1 + 1) := L.asc_mem i (m + 1)
  set w := (((L.modulus : ℂ)⁻¹ ^ 2) ^ m)⁻¹ • (u * x * star u) with hw
  have hw' : w ∈ L.alg i (i + m + 1 + 1) :=
    (L.alg i (i + m + 1 + 1)).smul_mem (mul_mem (mul_mem hu'
      (L.alg_mono _ _ _ _ le_rfl (by omega) hx)) (star_mem hu')) _
  have hwe : w * L.e (i + 1) = w := by
    have : star u * L.e (i + 1) = star u := by
      have := congrArg star (L.e_mul_asc i m)
      rwa [star_mul, (L.e_isStarProjection (i + 1) (by omega)).isSelfAdjoint.star_eq] at this
    rw [hw, smul_mul_assoc, mul_assoc, this]
  have hew : L.e (i + 1) * w = w := by
    rw [hw, mul_smul_comm, ← mul_assoc, ← mul_assoc, L.e_mul_asc]
  obtain ⟨y, hy, hyw⟩ := L.exists_mem_mul_e_eq' (i := i) (m := i + m + 1) (by omega) hw'
  rw [hwe] at hyw
  have hy2 : y ∈ L.alg (i + 2) (i + m + 2) := by
    have hc := L.e_mul_mul_e' (i + 1) (i + m + 1 + 1) (by omega) (by omega) y hy
    rw [mul_assoc, hyw, hew, ← hyw] at hc
    have hz : L.cond (i + 1 + 1) (i + m + 1 + 1) y - y = 0 :=
      L.eq_zero_of_mul_e_eq_zero' (i := i + 1) (by omega)
        (sub_mem (L.alg_mono _ _ _ _ (by omega) le_rfl (L.cond_mem _ _ y)) hy)
        (by rw [sub_mul, ← hc, sub_self])
    have := L.cond_mem (i + 1 + 1) (i + m + 1 + 1) y
    rwa [sub_eq_zero.1 hz] at this
  refine ⟨y, isShift_of_smul_mul_e hx hy2 ?_⟩
  rw [hyw, hw, smul_smul, mul_inv_cancel₀ h0, one_smul]

/-- The shift relation at a length is also the shift relation at the next length. -/
theorem IsShift.succ {i m : ℕ} {x y : 𝔄} (hx : x ∈ L.alg i (i + m)) (h : L.IsShift i m x y) :
    L.IsShift i (m + 1) x y := by
  refine ⟨L.alg_mono _ _ _ _ le_rfl (by omega) h.1, ?_⟩
  rw [L.asc_succ i (m + 1), ← mul_assoc, h.2, mul_assoc, mul_assoc,
    L.e_mul_comm_of_mem (by omega) hx]

/-- The shift relation in the row `i + 1` is also the shift relation in the row `i`. -/
theorem IsShift.pred {i m : ℕ} {x y : 𝔄} (h : L.IsShift (i + 1) m x y) :
    L.IsShift i (m + 1) x y := by
  refine ⟨L.alg_mono _ _ _ _ (by omega) (by omega) h.1, ?_⟩
  rw [L.asc_succ' i (m + 1), ← mul_assoc, ← L.e_mul_comm_of_mem' (by omega) (by omega) h.1,
    mul_assoc, h.2, mul_assoc]

/-- The shift relation in any row is the shift relation in the row `0`. -/
theorem IsShift.zero {i m : ℕ} {x y : 𝔄} (h : L.IsShift i m x y) : L.IsShift 0 (i + m) x y := by
  induction i generalizing m with
  | zero => rwa [Nat.zero_add]
  | succ i ih =>
    have := ih h.pred
    rwa [show i + (m + 1) = i + 1 + m by omega] at this

/-! ### The 2-shift -/

variable (L)

/-- Every element has a 2-shift: an element related to it by the shift relation in the row `0`,
at every length `n` for which `x` lies in `A 0 n`. -/
theorem exists_shift (x : 𝔄) : ∃ y, ∀ n, x ∈ L.alg 0 n → L.IsShift 0 n x y := by
  classical
  obtain ⟨n₀, hx, hmin⟩ : ∃ n₀, x ∈ L.alg 0 n₀ ∧ ∀ n, x ∈ L.alg 0 n → n₀ ≤ n :=
    ⟨Nat.find (L.exists_mem_alg x), Nat.find_spec (L.exists_mem_alg x),
      fun n hn => Nat.find_min' _ hn⟩
  obtain ⟨y, hy⟩ := exists_isShift (L := L) (i := 0) (m := n₀) (by rwa [Nat.zero_add])
  have key : ∀ t, L.IsShift 0 (n₀ + t) x y := by
    intro t
    induction t with
    | zero => exact hy
    | succ t ih =>
      have h := ih.succ (L.alg_mono _ _ _ _ le_rfl (by omega) hx)
      rwa [Nat.add_assoc] at h
  refine ⟨y, fun n hn => ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (hmin n hn)
  exact key t

/-- The 2-shift of a λ-lattice: the map of the union into itself that carries `A i j` onto
`A (i + 2) (j + 2)` and `e k` to `e (k + 2)`. For `x` in `A 0 n` it is the element `y` of
`A 2 (n + 2)` with `y * (e 1 ⋯ e (n + 1)) = (e 1 ⋯ e (n + 1)) * x`. -/
noncomputable def shift (x : 𝔄) : 𝔄 := Classical.choose (L.exists_shift x)

variable {L}

/-- The 2-shift of an element of `A 0 n` is related to it by the shift relation in the row
`0`. -/
theorem isShift_shift {n : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 n) : L.IsShift 0 n x (L.shift x) :=
  Classical.choose_spec (L.exists_shift x) n hx

/-- The 2-shift of `x` is the element `y` related to it by the shift relation in any row. -/
theorem shift_eq {i m : ℕ} {x y : 𝔄} (hx : x ∈ L.alg i (i + m)) (h : L.IsShift i m x y) :
    L.shift x = y :=
  (isShift_shift (L.alg_mono _ _ _ _ (Nat.zero_le i) le_rfl hx)).unique h.zero

/-- The 2-shift of `x` is the element `y` related to it by the shift relation in the row `0`. -/
theorem shift_eq_zero {n : ℕ} {x y : 𝔄} (hx : x ∈ L.alg 0 n) (h : L.IsShift 0 n x y) :
    L.shift x = y :=
  (isShift_shift hx).unique h

/-- The 2-shift carries `A i j` into `A (i + 2) (j + 2)`, for `i ≤ j`. -/
theorem shift_mem_of_le {i j : ℕ} (hij : i ≤ j) {x : 𝔄} (hx : x ∈ L.alg i j) :
    L.shift x ∈ L.alg (i + 2) (j + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  obtain ⟨y, hy⟩ := exists_isShift hx
  rw [shift_eq hx hy]
  exact hy.1

/-- The 2-shift is additive. -/
theorem shift_add (x y : 𝔄) : L.shift (x + y) = L.shift x + L.shift y := by
  obtain ⟨n, hn⟩ := L.exists_mem_alg x
  obtain ⟨n', hn'⟩ := L.exists_mem_alg y
  have hx : x ∈ L.alg 0 (max n n') := L.alg_mono _ _ _ _ le_rfl (le_max_left _ _) hn
  have hy : y ∈ L.alg 0 (max n n') := L.alg_mono _ _ _ _ le_rfl (le_max_right _ _) hn'
  have h1 := isShift_shift hx
  have h2 := isShift_shift hy
  exact shift_eq_zero (add_mem hx hy) ⟨add_mem h1.1 h2.1, by rw [add_mul, h1.2, h2.2, mul_add]⟩

/-- The 2-shift is homogeneous. -/
theorem shift_smul (c : ℂ) (x : 𝔄) : L.shift (c • x) = c • L.shift x := by
  obtain ⟨n, hx⟩ := L.exists_mem_alg x
  have h1 := isShift_shift hx
  exact shift_eq_zero ((L.alg 0 n).smul_mem hx c)
    ⟨(L.alg _ _).smul_mem h1.1 c, by rw [smul_mul_assoc, h1.2, mul_smul_comm]⟩

/-- The 2-shift is multiplicative. -/
theorem shift_mul (x y : 𝔄) : L.shift (x * y) = L.shift x * L.shift y := by
  obtain ⟨n, hn⟩ := L.exists_mem_alg x
  obtain ⟨n', hn'⟩ := L.exists_mem_alg y
  have hx : x ∈ L.alg 0 (max n n') := L.alg_mono _ _ _ _ le_rfl (le_max_left _ _) hn
  have hy : y ∈ L.alg 0 (max n n') := L.alg_mono _ _ _ _ le_rfl (le_max_right _ _) hn'
  have h1 := isShift_shift hx
  have h2 := isShift_shift hy
  exact shift_eq_zero (mul_mem hx hy)
    ⟨mul_mem h1.1 h2.1, by rw [mul_assoc, h2.2, ← mul_assoc, h1.2, mul_assoc]⟩

/-- The 2-shift is unital. -/
theorem shift_one : L.shift (1 : 𝔄) = 1 :=
  shift_eq_zero (n := 0) (one_mem _) ⟨one_mem _, by rw [one_mul, mul_one]⟩

/-- The 2-shift of `0` is `0`. -/
theorem shift_zero : L.shift (0 : 𝔄) = 0 := by
  have := shift_smul (L := L) 0 0
  rwa [zero_smul, zero_smul] at this

/-- The 2-shift fixes the scalars. -/
theorem shift_algebraMap (c : ℂ) : L.shift (algebraMap ℂ 𝔄 c) = algebraMap ℂ 𝔄 c := by
  rw [Algebra.algebraMap_eq_smul_one, shift_smul, shift_one]

/-- The 2-shift commutes with the involution. -/
theorem shift_star (x : 𝔄) : L.shift (star x) = star (L.shift x) := by
  obtain ⟨n, hx⟩ := L.exists_mem_alg x
  have h1 := isShift_shift hx
  have h2 := h1.smul_mul_e
  have hlam : star (((L.modulus : ℂ)⁻¹ ^ 2) ^ n) = ((L.modulus : ℂ)⁻¹ ^ 2) ^ n := by
    simp
  have h3 := congrArg star h2
  rw [star_smul, hlam, star_mul, star_mul, star_mul, star_star,
    (L.e_isStarProjection (0 + 1) (by omega)).isSelfAdjoint.star_eq,
    L.e_mul_comm_of_mem' (l := 0 + 1) (by omega) (by omega) (star_mem h1.1), ← mul_assoc] at h3
  refine shift_eq_zero (star_mem hx) (isShift_of_smul_mul_e ?_ (star_mem h1.1) h3)
  rw [Nat.zero_add]
  exact star_mem hx

/-- A scalar multiple of the unit is fixed by the 2-shift, so the 2-shift carries `A i j` into
`A (i + 2) (j + 2)` for all `i` and `j`. -/
theorem shift_mem {i j : ℕ} {x : 𝔄} (hx : x ∈ L.alg i j) : L.shift x ∈ L.alg (i + 2) (j + 2) := by
  rcases Nat.le_total i j with hij | hji
  · exact shift_mem_of_le hij hx
  · rw [L.alg_eq_bot i j hji, StarSubalgebra.mem_bot] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [shift_algebraMap]
    exact algebraMap_mem _ c

/-- The 2-shift carries `e k` to `e (k + 2)`. -/
theorem shift_e {k : ℕ} (hk : 1 ≤ k) : L.shift (L.e k) = L.e (k + 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 := L.e_isStarProjection (k + 1) (by omega)
  have h3 := L.e_isStarProjection (k + 3) (by omega)
  have hmem : L.e (k + 1) ∈ L.alg k (k + 2) := L.e_mem (k + 1) (by omega)
  refine shift_eq (i := k) (m := 2) hmem ⟨L.e_mem (k + 1 + 2) (by omega), ?_⟩
  have hu : L.asc k (2 + 1) = L.e (k + 1) * L.e (k + 2) * L.e (k + 3) := by
    simp [asc_succ]
  have hc : L.e (k + 3) * L.e (k + 1) = L.e (k + 1) * L.e (k + 3) :=
    (L.e_mul_comm (k + 1) (k + 3) (by omega) (by omega)).symm
  have ha : L.e (k + 3) * L.e (k + 2) * L.e (k + 3) = ((L.modulus : ℂ)⁻¹ ^ 2) • L.e (k + 3) :=
    L.e_succ_mul_e_mul_e_succ (k + 2) (by omega)
  have hb : L.e (k + 1) * L.e (k + 2) * L.e (k + 1) = ((L.modulus : ℂ)⁻¹ ^ 2) • L.e (k + 1) :=
    L.e_mul_e_succ_mul_e (k + 1) (by omega)
  rw [hu]
  calc L.e (k + 1 + 2) * (L.e (k + 1) * L.e (k + 2) * L.e (k + 3))
      = L.e (k + 1) * (L.e (k + 3) * L.e (k + 2) * L.e (k + 3)) := by
        simp only [← mul_assoc]
        rw [hc]
    _ = L.e (k + 1) * L.e (k + 2) * L.e (k + 1) * L.e (k + 3) := by
        rw [ha, hb, mul_smul_comm, smul_mul_assoc]
    _ = L.e (k + 1) * L.e (k + 2) * L.e (k + 3) * L.e (k + 1) := by
        simp only [mul_assoc]
        rw [hc]

/-- The vertical Markov property of the trace: `tr (y * e 1) = d⁻² * tr y` for `y` in
`A 1 n`. -/
theorem tr_mul_e_one {n : ℕ} (hn : 2 ≤ n) {y : 𝔄} (hy : y ∈ L.alg 1 n) :
    L.tr (y * L.e 1) = (L.modulus : ℂ)⁻¹ ^ 2 * L.tr y := by
  rw [← L.tr_cond 1 n, L.cond_mul_of_mem_left hy, L.cond_e' 1 n le_rfl hn, mul_smul_comm,
    mul_one, map_smul, smul_eq_mul]

/-- The 2-shift preserves the trace. -/
theorem tr_shift (x : 𝔄) : L.tr (L.shift x) = L.tr x := by
  obtain ⟨n, hx⟩ := L.exists_mem_alg x
  have h1 := isShift_shift hx
  have h2 := congrArg L.tr h1.smul_mul_e
  have h0 := pow_ne_zero n L.inv_modulus_sq_ne_zero
  rw [map_smul, smul_eq_mul, Nat.zero_add,
    L.tr_mul_e_one (by omega) (L.alg_mono _ _ _ _ (by omega) le_rfl h1.1), L.tr_mul_comm,
    ← mul_assoc (star _), L.star_asc_mul_asc, smul_mul_assoc, map_smul, smul_eq_mul,
    L.tr_mul_comm, Nat.zero_add,
    L.tr_mul_e (by omega) (L.alg_mono _ _ _ _ le_rfl (by omega) hx)] at h2
  exact mul_left_cancel₀ L.inv_modulus_sq_ne_zero (mul_left_cancel₀ h0 h2)

/-- The 2-shift is injective, because it preserves the trace. -/
theorem shift_injective : Function.Injective L.shift := by
  intro x y h
  have h1 : L.shift (x - y) = 0 := by
    have := shift_add (L := L) (x - y) y
    rw [sub_add_cancel, h] at this
    exact add_eq_right.1 this.symm
  have h2 : L.tr (star (x - y) * (x - y)) = 0 := by
    rw [← tr_shift, shift_mul, h1, mul_zero, map_zero]
  exact sub_eq_zero.1 (L.eq_zero_of_tr_star_mul_self h2)

/-- The 2-shift carries `A i j` onto `A (i + 2) (j + 2)`. -/
theorem exists_shift_eq {i j : ℕ} {y : 𝔄} (hy : y ∈ L.alg (i + 2) (j + 2)) :
    ∃ x ∈ L.alg i j, L.shift x = y := by
  rcases Nat.le_total i j with hij | hji
  · have := L.alg_finite i j
    have := L.alg_finite (i + 2) (j + 2)
    let f : L.alg i j →ₗ[ℂ] L.alg (i + 2) (j + 2) :=
      { toFun := fun a => ⟨L.shift a.1, shift_mem a.2⟩
        map_add' := fun a b => Subtype.ext (shift_add a.1 b.1)
        map_smul' := fun c a => Subtype.ext (shift_smul c a.1) }
    have hf : Function.Injective f := fun a b hab =>
      Subtype.ext (shift_injective (congrArg Subtype.val hab))
    have hdim : finrank ℂ (L.alg i j) = finrank ℂ (L.alg (i + 2) (j + 2)) := by
      rw [L.finrank_alg_succ i j hij, L.finrank_alg_succ (i + 1) (j + 1) (by omega)]
    obtain ⟨a, ha⟩ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hf ⟨y, hy⟩
    exact ⟨a.1, a.2, congrArg Subtype.val ha⟩
  · rw [L.alg_eq_bot (i + 2) (j + 2) (by omega), StarSubalgebra.mem_bot] at hy
    obtain ⟨c, rfl⟩ := hy
    exact ⟨algebraMap ℂ 𝔄 c, algebraMap_mem _ c, shift_algebraMap c⟩

/-- An element lies in `A i j` exactly when its 2-shift lies in `A (i + 2) (j + 2)`. -/
theorem shift_mem_iff {i j : ℕ} {x : 𝔄} : L.shift x ∈ L.alg (i + 2) (j + 2) ↔ x ∈ L.alg i j := by
  refine ⟨fun h => ?_, shift_mem⟩
  obtain ⟨x', hx', h'⟩ := exists_shift_eq h
  rwa [← shift_injective h']

variable (L)

/-- The 2-shift as a homomorphism of star-algebras. -/
noncomputable def shiftHom : 𝔄 →⋆ₐ[ℂ] 𝔄 where
  toFun := L.shift
  map_one' := shift_one
  map_mul' := shift_mul
  map_zero' := shift_zero
  map_add' := shift_add
  commutes' := shift_algebraMap
  map_star' := shift_star

variable {L}

/-! ### Iterates of the 2-shift -/

/-- An element lies in `A i j` exactly when its `k`-fold 2-shift lies in
`A (i + 2 k) (j + 2 k)`. -/
theorem iterate_shift_mem_iff (k : ℕ) {i j : ℕ} {x : 𝔄} :
    L.shift^[k] x ∈ L.alg (i + 2 * k) (j + 2 * k) ↔ x ∈ L.alg i j := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', show i + 2 * (k + 1) = i + 2 * k + 2 by omega,
      show j + 2 * (k + 1) = j + 2 * k + 2 by omega, shift_mem_iff, ih]

/-- The `k`-fold 2-shift carries `A i j` onto `A (i + 2 k) (j + 2 k)`. -/
theorem exists_iterate_shift_eq (k : ℕ) {i j : ℕ} {y : 𝔄}
    (hy : y ∈ L.alg (i + 2 * k) (j + 2 * k)) : ∃ x ∈ L.alg i j, L.shift^[k] x = y := by
  induction k generalizing y with
  | zero => exact ⟨y, hy, rfl⟩
  | succ k ih =>
    rw [show i + 2 * (k + 1) = i + 2 * k + 2 by omega,
      show j + 2 * (k + 1) = j + 2 * k + 2 by omega] at hy
    obtain ⟨z, hz, rfl⟩ := exists_shift_eq hy
    obtain ⟨x, hx, rfl⟩ := ih hz
    exact ⟨x, hx, Function.iterate_succ_apply' _ _ _⟩

/-- The iterates of the 2-shift are injective. -/
theorem iterate_shift_injective (k : ℕ) : Function.Injective L.shift^[k] :=
  Function.Injective.iterate shift_injective k

/-- The iterates of the 2-shift preserve the trace. -/
theorem tr_iterate_shift (k : ℕ) (x : 𝔄) : L.tr (L.shift^[k] x) = L.tr x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', tr_shift, ih]

/-- The `k`-fold 2-shift carries `e j` to `e (j + 2 k)`. -/
theorem iterate_shift_e (k : ℕ) {j : ℕ} (hj : 1 ≤ j) : L.shift^[k] (L.e j) = L.e (j + 2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, shift_e (by omega)]
    congr 1

end LambdaLattice
