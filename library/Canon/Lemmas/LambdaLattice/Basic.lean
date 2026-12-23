import Canon.LambdaLattice.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# First properties of λ-lattices

The conditional expectations of a λ-lattice are determined by its trace, are unital, preserve
the trace and are linear over their range; the trace has the Markov property; an element of
`A i j` commutes with the Jones projections of index at least `j + 1` and at most `i - 1`; right
multiplication by `e j` or by `e i` is injective on `A i j`; the pull-down identity holds; the
modulus is `1` or at least `√2`; the algebras and the Jones projections determine the trace, the
conditional expectations and the modulus. Isomorphism of λ-lattices is an equivalence relation
which keeps the modulus, the standard condition and the conditional expectations; a λ-lattice
can be transported along an isomorphism of star-algebras (`LambdaLattice.map`), and two
λ-lattices are isomorphic exactly when the second is a transport of the first.
-/

open Module

namespace LambdaLattice

/-- An element `x` with `e x e = x e` and `e (star x) e = (star x) e`, for a self-adjoint `e`,
commutes with `e`. -/
theorem mul_comm_of_mul_mul_eq {R : Type*} [Ring R] [StarRing R] {e x : R} (he : star e = e)
    (h : e * x * e = x * e) (h' : e * star x * e = star x * e) : e * x = x * e := by
  have := congrArg star h'
  rw [star_mul, star_mul, star_mul, star_star, he, ← mul_assoc] at this
  rw [← h, this]

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  (L : LambdaLattice 𝔄)

/-- The parameter `λ = d⁻²` is a nonzero complex number. -/
theorem inv_modulus_sq_ne_zero : ((L.modulus : ℂ)⁻¹ ^ 2) ≠ 0 :=
  pow_ne_zero 2 (inv_ne_zero (Complex.ofReal_ne_zero.2 L.modulus_pos.ne'))

/-- The trace is faithful: `tr (star x * x) = 0` only for `x = 0`. -/
theorem eq_zero_of_tr_star_mul_self {x : 𝔄} (h : L.tr (star x * x) = 0) : x = 0 := by
  by_contra hx
  obtain ⟨r, hr, hr'⟩ := L.tr_star_mul_self_pos x hx
  rw [h] at hr'
  exact hr.ne' (Complex.ofReal_eq_zero.1 hr'.symm)

/-- The trace separates the elements of `A i j`: two of them with the same traces against
`A i j` are equal. -/
theorem eq_of_tr_mul_eq {i j : ℕ} {x y : 𝔄} (hx : x ∈ L.alg i j) (hy : y ∈ L.alg i j)
    (h : ∀ z ∈ L.alg i j, L.tr (x * z) = L.tr (y * z)) : x = y := by
  have hw : x - y ∈ L.alg i j := sub_mem hx hy
  have h0 : L.tr (star (star (x - y)) * star (x - y)) = 0 := by
    rw [star_star, sub_mul, map_sub, h _ (star_mem hw), sub_self]
  have := L.eq_zero_of_tr_star_mul_self h0
  rwa [star_eq_zero, sub_eq_zero] at this

/-- The conditional expectation onto `A i j` is determined by the trace: it is the only map into
`A i j` that preserves the trace against `A i j`. -/
theorem cond_eq_of_tr_mul_eq {i j : ℕ} {x y : 𝔄} (hy : y ∈ L.alg i j)
    (h : ∀ z ∈ L.alg i j, L.tr (y * z) = L.tr (x * z)) : L.cond i j x = y :=
  L.eq_of_tr_mul_eq (L.cond_mem i j x) hy fun z hz => by rw [L.tr_cond_mul i j x z hz, h z hz]

/-- The conditional expectation onto `A i j` fixes `A i j`. -/
theorem cond_of_mem {i j : ℕ} {x : 𝔄} (hx : x ∈ L.alg i j) : L.cond i j x = x :=
  L.cond_eq_of_tr_mul_eq hx fun _ _ => rfl

/-- The conditional expectations are unital. -/
theorem cond_one (i j : ℕ) : L.cond i j 1 = 1 := L.cond_of_mem (one_mem _)

/-- The conditional expectations preserve the trace. -/
theorem tr_cond (i j : ℕ) (x : 𝔄) : L.tr (L.cond i j x) = L.tr x := by
  have := L.tr_cond_mul i j x 1 (one_mem _)
  rwa [mul_one, mul_one] at this

/-- The conditional expectation onto `A i j` is linear over `A i j` on the right. -/
theorem cond_mul_of_mem_right {i j : ℕ} (x : 𝔄) {a : 𝔄} (ha : a ∈ L.alg i j) :
    L.cond i j (x * a) = L.cond i j x * a :=
  L.cond_eq_of_tr_mul_eq (mul_mem (L.cond_mem i j x) ha) fun z hz => by
    rw [mul_assoc, L.tr_cond_mul i j x _ (mul_mem ha hz), mul_assoc]

/-- The conditional expectation onto `A i j` is linear over `A i j` on the left. -/
theorem cond_mul_of_mem_left {i j : ℕ} {a : 𝔄} (ha : a ∈ L.alg i j) (x : 𝔄) :
    L.cond i j (a * x) = a * L.cond i j x :=
  L.cond_eq_of_tr_mul_eq (mul_mem ha (L.cond_mem i j x)) fun z hz => by
    rw [mul_assoc, L.tr_mul_comm, mul_assoc, L.tr_cond_mul i j x _ (mul_mem hz ha), ← mul_assoc,
      L.tr_mul_comm, ← mul_assoc]

/-- The tower property: the conditional expectation onto `A k l` absorbs the conditional
expectation onto a larger algebra `A i j`. -/
theorem cond_cond_of_le {i j k l : ℕ} (hik : i ≤ k) (hlj : l ≤ j) (x : 𝔄) :
    L.cond k l (L.cond i j x) = L.cond k l x :=
  L.cond_eq_of_tr_mul_eq (L.cond_mem k l x) fun z hz => by
    rw [L.tr_cond_mul k l x z hz, L.tr_cond_mul i j x z (L.alg_mono k l i j hik hlj hz)]

/-- The trace of a Jones projection is `d⁻²`. -/
theorem tr_e {j : ℕ} (hj : 1 ≤ j) : L.tr (L.e j) = (L.modulus : ℂ)⁻¹ ^ 2 := by
  rw [← L.tr_cond 0 j, L.cond_e 0 j (by omega), map_smul, L.tr_one, smul_eq_mul, mul_one]

/-- The Jones projections do not vanish. -/
theorem e_ne_zero {j : ℕ} (hj : 1 ≤ j) : L.e j ≠ 0 := fun h => by
  have := L.tr_e hj
  rw [h, map_zero] at this
  exact L.inv_modulus_sq_ne_zero this.symm

/-- The Markov property of the trace: `tr (x * e j) = d⁻² * tr x` for `x` in `A 0 j`. -/
theorem tr_mul_e {j : ℕ} (hj : 1 ≤ j) {x : 𝔄} (hx : x ∈ L.alg 0 j) :
    L.tr (x * L.e j) = (L.modulus : ℂ)⁻¹ ^ 2 * L.tr x := by
  rw [← L.tr_cond 0 j, L.cond_mul_of_mem_left hx, L.cond_e 0 j (by omega), mul_smul_comm,
    mul_one, map_smul, smul_eq_mul]



/-- An element of `A i j` with `j ≤ i` is a scalar, so it commutes with everything. -/
theorem mul_comm_of_mem_of_le {i j : ℕ} (hji : j ≤ i) {x : 𝔄} (hx : x ∈ L.alg i j) (y : 𝔄) :
    x * y = y * x := by
  rw [L.alg_eq_bot i j hji, StarSubalgebra.mem_bot] at hx
  obtain ⟨c, rfl⟩ := hx
  exact Algebra.commutes c y

/-- An element of `A i j` commutes with the Jones projections `e k` for `j + 1 ≤ k`. -/
theorem e_mul_comm_of_mem {i j k : ℕ} (hjk : j + 1 ≤ k) {x : 𝔄} (hx : x ∈ L.alg i j) :
    L.e k * x = x * L.e k := by
  rcases Nat.lt_or_ge i k with hik | hki
  · have key : ∀ y ∈ L.alg i j, L.e k * y * L.e k = y * L.e k := fun y hy => by
      rw [L.e_mul_mul_e i k hik y (L.alg_mono i j i k le_rfl (by omega) hy),
        L.cond_of_mem (L.alg_mono i j i (k - 1) le_rfl (by omega) hy)]
    exact mul_comm_of_mul_mul_eq (L.e_isStarProjection k (by omega)).isSelfAdjoint
      (key x hx) (key _ (star_mem hx))
  · exact (L.mul_comm_of_mem_of_le (by omega) hx _).symm

/-- An element of `A i j` commutes with the Jones projections `e l` for `1 ≤ l` and
`l + 1 ≤ i`. -/
theorem e_mul_comm_of_mem' {i j l : ℕ} (hl : 1 ≤ l) (hli : l + 1 ≤ i) {x : 𝔄}
    (hx : x ∈ L.alg i j) : L.e l * x = x * L.e l := by
  rcases Nat.lt_or_ge l j with hlj | hjl
  · have key : ∀ y ∈ L.alg i j, L.e l * y * L.e l = y * L.e l := fun y hy => by
      rw [L.e_mul_mul_e' l j hl hlj y (L.alg_mono i j l j (by omega) le_rfl hy),
        L.cond_of_mem (L.alg_mono i j (l + 1) j hli le_rfl hy)]
    exact mul_comm_of_mul_mul_eq (L.e_isStarProjection l hl).isSelfAdjoint
      (key x hx) (key _ (star_mem hx))
  · exact (L.mul_comm_of_mem_of_le (by omega) hx _).symm

/-- A scalar multiple of the unit that vanishes after multiplication by a nonzero element is
zero. -/
theorem eq_zero_of_mem_of_le_of_mul_eq_zero {i j : ℕ} (hji : j ≤ i) {x y : 𝔄}
    (hx : x ∈ L.alg i j) (hy : y ≠ 0) (h : x * y = 0) : x = 0 := by
  rw [L.alg_eq_bot i j hji, StarSubalgebra.mem_bot] at hx
  obtain ⟨c, rfl⟩ := hx
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
  rcases smul_eq_zero.1 h with hc | hy'
  · rw [hc, map_zero]
  · exact absurd hy' hy

/-- Right multiplication by `e j` is injective on `A i j`. -/
theorem eq_zero_of_mul_e_eq_zero {i j : ℕ} (hj : 1 ≤ j) {x : 𝔄} (hx : x ∈ L.alg i j)
    (h : x * L.e j = 0) : x = 0 := by
  rcases Nat.lt_or_ge i j with hij | hji
  · have := L.cond_mul_of_mem_left hx (L.e j)
    rw [h, map_zero, L.cond_e i j hij, mul_smul_comm, mul_one] at this
    exact (smul_eq_zero.1 this.symm).resolve_left L.inv_modulus_sq_ne_zero
  · exact L.eq_zero_of_mem_of_le_of_mul_eq_zero hji hx (L.e_ne_zero hj) h

/-- Right multiplication by `e i` is injective on `A i j`. -/
theorem eq_zero_of_mul_e_eq_zero' {i j : ℕ} (hi : 1 ≤ i) {x : 𝔄} (hx : x ∈ L.alg i j)
    (h : x * L.e i = 0) : x = 0 := by
  rcases Nat.lt_or_ge i j with hij | hji
  · have := L.cond_mul_of_mem_left hx (L.e i)
    rw [h, map_zero, L.cond_e' i j hi hij, mul_smul_comm, mul_one] at this
    exact (smul_eq_zero.1 this.symm).resolve_left L.inv_modulus_sq_ne_zero
  · exact L.eq_zero_of_mem_of_le_of_mul_eq_zero hji hx (L.e_ne_zero hi) h

/-- The space `A j (j + 1) * e j` has the dimension of `A j (j + 1)`. -/
theorem finrank_map_mulRight_e {j : ℕ} (hj : 1 ≤ j) :
    finrank ℂ ((L.alg j (j + 1)).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (L.e j))) =
      finrank ℂ (L.alg j (j + 1)) := by
  have hf : Function.Injective ((LinearMap.mulRight ℂ (L.e j)).comp
      (L.alg j (j + 1)).toSubalgebra.toSubmodule.subtype) := by
    refine (injective_iff_map_eq_zero _).2 fun a h => Subtype.ext ?_
    exact L.eq_zero_of_mul_e_eq_zero' hj a.2 h
  have hr : LinearMap.range ((LinearMap.mulRight ℂ (L.e j)).comp
      (L.alg j (j + 1)).toSubalgebra.toSubmodule.subtype) =
        (L.alg j (j + 1)).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (L.e j)) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [← hr, LinearMap.finrank_range_of_inj hf]
  rfl

/-- Every element of `A i (j + 1) * e j` is `a * e j` for some `a` in `A i j`. -/
theorem exists_mem_mul_e_eq {i j : ℕ} (hij : i + 1 ≤ j) {x : 𝔄} (hx : x ∈ L.alg i (j + 1)) :
    ∃ a ∈ L.alg i j, a * L.e j = x * L.e j := by
  have := L.alg_finite i j
  have := L.alg_finite i (j + 1)
  let M : Submodule ℂ 𝔄 :=
    (L.alg i (j + 1)).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (L.e j))
  have hM : ∀ a ∈ L.alg i j, a * L.e j ∈ M := fun a ha =>
    Submodule.mem_map_of_mem (f := LinearMap.mulRight ℂ (L.e j))
      (L.alg_mono i j i (j + 1) le_rfl (by omega) ha)
  let f : L.alg i j →ₗ[ℂ] M :=
    { toFun := fun a => ⟨a.1 * L.e j, hM a.1 a.2⟩
      map_add' := fun a b => Subtype.ext (add_mul a.1 b.1 (L.e j))
      map_smul' := fun c a => Subtype.ext (smul_mul_assoc c a.1 (L.e j)) }
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun a ha => Subtype.ext ?_
    exact L.eq_zero_of_mul_e_eq_zero (by omega) a.2 (congrArg Subtype.val ha)
  have : FiniteDimensional ℂ M := Module.Finite.map _ _
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (L.finrank_alg_mul_e i j hij).symm).1 hf
  obtain ⟨a, ha⟩ := hsurj ⟨x * L.e j, Submodule.mem_map_of_mem
    (f := LinearMap.mulRight ℂ (L.e j)) hx⟩
  exact ⟨a.1, a.2, congrArg Subtype.val ha⟩

/-- The pull-down identity: `d² • cond i j (x * e j) * e j = x * e j` for `x` in
`A i (j + 1)`. -/
theorem pull_down {i j : ℕ} (hij : i + 1 ≤ j) {x : 𝔄} (hx : x ∈ L.alg i (j + 1)) :
    ((L.modulus : ℂ) ^ 2) • (L.cond i j (x * L.e j) * L.e j) = x * L.e j := by
  obtain ⟨a, ha, hax⟩ := L.exists_mem_mul_e_eq hij hx
  rw [← hax, L.cond_mul_of_mem_left ha, L.cond_e i j hij, mul_smul_comm, mul_one, smul_mul_assoc,
    smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2
      L.modulus_pos.ne')), one_smul]

/-- The trace of a self-adjoint idempotent is a nonnegative real number. -/
theorem exists_tr_eq_of_isStarProjection {q : 𝔄} (hq : IsStarProjection q) :
    ∃ r : ℝ, 0 ≤ r ∧ L.tr q = r := by
  by_cases h0 : q = 0
  · exact ⟨0, le_rfl, by rw [h0, map_zero, Complex.ofReal_zero]⟩
  · obtain ⟨r, hr, hr'⟩ := L.tr_star_mul_self_pos q h0
    rw [hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq] at hr'
    exact ⟨r, hr.le, hr'⟩

/-- The parameter `λ = d⁻²`, as a complex number, is the real number `(d⁻¹) ^ 2`. -/
theorem inv_modulus_sq_eq_ofReal : (L.modulus : ℂ)⁻¹ ^ 2 = ((L.modulus⁻¹ ^ 2 : ℝ) : ℂ) := by
  push_cast
  rfl

/-- The modulus is at least `1`. -/
theorem one_le_modulus : 1 ≤ L.modulus := by
  obtain ⟨r, hr, hr'⟩ :=
    L.exists_tr_eq_of_isStarProjection (L.e_isStarProjection 1 le_rfl).one_sub
  rw [map_sub, L.tr_one, L.tr_e le_rfl, L.inv_modulus_sq_eq_ofReal, ← Complex.ofReal_one,
    ← Complex.ofReal_sub] at hr'
  have h₁ : L.modulus⁻¹ ^ 2 ≤ 1 := by
    have := Complex.ofReal_injective hr'
    linarith
  have h₂ : L.modulus⁻¹ ≤ 1 := by
    by_contra h
    have h₃ : 1 < L.modulus⁻¹ := not_le.1 h
    nlinarith
  exact (inv_le_one₀ L.modulus_pos).1 h₂

/-- If the Jones projection `e j` lies in `A j k`, then the modulus is `1`. -/
theorem modulus_eq_one_of_e_mem {j k : ℕ} (hj : 1 ≤ j) (hjk : j + 1 ≤ k)
    (h : L.e j ∈ L.alg j k) : L.modulus = 1 := by
  have h₁ : L.e j = ((L.modulus : ℂ)⁻¹ ^ 2) • (1 : 𝔄) := by
    rw [← L.cond_e' j k hj hjk, L.cond_of_mem h]
  have h₂ := (L.e_isStarProjection j hj).isIdempotentElem.eq
  have h₃ := congrArg L.tr h₂
  rw [h₁, smul_mul_smul_comm, mul_one, map_smul, map_smul, L.tr_one, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one] at h₃
  have h₄ : (L.modulus : ℂ)⁻¹ ^ 2 = 1 :=
    mul_left_cancel₀ L.inv_modulus_sq_ne_zero (h₃.trans (mul_one _).symm)
  rw [L.inv_modulus_sq_eq_ofReal, ← Complex.ofReal_one] at h₄
  have h₅ : L.modulus⁻¹ ^ 2 = 1 := Complex.ofReal_injective h₄
  have h₆ : L.modulus⁻¹ = 1 := by
    have := inv_pos.2 L.modulus_pos
    nlinarith
  exact inv_eq_one.1 h₆

/-- The modulus is determined by the parameter `λ = d⁻²`. -/
theorem modulus_eq_of_inv_sq_eq {𝔅 : Type*} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅]
    [StarModule ℂ 𝔅] (L' : LambdaLattice 𝔅)
    (h : (L.modulus : ℂ)⁻¹ ^ 2 = (L'.modulus : ℂ)⁻¹ ^ 2) : L.modulus = L'.modulus := by
  have h' : (L.modulus⁻¹) ^ 2 = (L'.modulus⁻¹) ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    exact h
  exact inv_injective ((sq_eq_sq₀ (inv_nonneg.2 L.modulus_pos.le)
    (inv_nonneg.2 L'.modulus_pos.le)).1 h')

/-- The involution is proper: `star x * x = 0` only for `x = 0`. -/
theorem star_mul_self_eq_zero_iff (L : LambdaLattice 𝔄) {x : 𝔄} : star x * x = 0 ↔ x = 0 :=
  ⟨fun h => L.eq_zero_of_tr_star_mul_self (by rw [h, map_zero]), fun h => by rw [h, mul_zero]⟩

/-- The trace of `e 1 * e 2` is `d⁻⁴`. -/
theorem tr_e_one_mul_e_two : L.tr (L.e 1 * L.e 2) = ((L.modulus : ℂ)⁻¹ ^ 2) ^ 2 := by
  have h : L.e 1 * L.e 2 = L.e 1 * (L.e 1 * L.e 2) := by
    rw [← mul_assoc, (L.e_isStarProjection 1 le_rfl).isIdempotentElem.eq]
  rw [h, L.tr_mul_comm, mul_assoc, ← mul_assoc, L.e_mul_e_succ_mul_e 1 le_rfl, map_smul,
    L.tr_e le_rfl, smul_eq_mul]
  ring

/-- The first gap in the values of the index: a λ-lattice has modulus `1` or at least `√2`. -/
theorem modulus_eq_one_or_sqrt_two_le : L.modulus = 1 ∨ √2 ≤ L.modulus := by
  by_cases hd : L.modulus = 1
  · exact Or.inl hd
  right
  set lam : ℂ := (L.modulus : ℂ)⁻¹ ^ 2 with hlam
  have hlam' : lam = ((L.modulus⁻¹ ^ 2 : ℝ) : ℂ) := L.inv_modulus_sq_eq_ofReal
  have he := L.e_isStarProjection 1 le_rfl
  have hf := L.e_isStarProjection 2 (by norm_num)
  have hlam1 : L.modulus⁻¹ ^ 2 ≠ 1 := by
    intro h
    have h₁ : L.modulus⁻¹ = 1 := by
      have := (sq_eq_sq₀ (inv_nonneg.2 L.modulus_pos.le) zero_le_one).1 (by rw [h, one_pow])
      exact this
    exact hd (inv_eq_one.1 h₁)
  have hc : (1 - lam) ≠ 0 := by
    rw [hlam', ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero, sub_ne_zero]
    exact fun h => hlam1 h.symm
  set p : 𝔄 := (1 - lam)⁻¹ • (L.e 1 + L.e 2 - L.e 1 * L.e 2 - L.e 2 * L.e 1) with hp
  have hpe : p * L.e 1 = L.e 1 := by
    have h₁ : (L.e 1 + L.e 2 - L.e 1 * L.e 2 - L.e 2 * L.e 1) * L.e 1 = (1 - lam) • L.e 1 := by
      rw [sub_mul, sub_mul, add_mul, he.isIdempotentElem.eq, mul_assoc (L.e 2),
        he.isIdempotentElem.eq, L.e_mul_e_succ_mul_e 1 le_rfl, sub_smul, one_smul]
      abel
    rw [hp, smul_mul_assoc, h₁, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hpf : p * L.e 2 = L.e 2 := by
    have h₁ : (L.e 1 + L.e 2 - L.e 1 * L.e 2 - L.e 2 * L.e 1) * L.e 2 = (1 - lam) • L.e 2 := by
      rw [sub_mul, sub_mul, add_mul, hf.isIdempotentElem.eq, mul_assoc (L.e 1),
        hf.isIdempotentElem.eq, L.e_succ_mul_e_mul_e_succ 1 le_rfl, sub_smul, one_smul]
      abel
    rw [hp, smul_mul_assoc, h₁, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hpp : p * p = p := by
    nth_rewrite 2 [hp]
    rw [mul_smul_comm, mul_sub, mul_sub, mul_add, hpe, hpf, ← mul_assoc, hpe, ← mul_assoc, hpf]
  have hstar : star p = p := by
    have h₁ : star ((1 - lam)⁻¹) = (1 - lam)⁻¹ := by
      rw [hlam', ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv]
      exact Complex.conj_ofReal _
    rw [hp, star_smul, h₁, star_sub, star_sub, star_add, star_mul, star_mul,
      he.isSelfAdjoint.star_eq, hf.isSelfAdjoint.star_eq]
    congr 1
    abel
  have hq : IsStarProjection (1 - p) := IsStarProjection.one_sub ⟨hpp, hstar⟩
  obtain ⟨r, hr, hr'⟩ := L.exists_tr_eq_of_isStarProjection hq
  have htr : L.tr (1 - p) = ((1 - 2 * L.modulus⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [map_sub, L.tr_one, hp, map_smul, map_sub, map_sub, map_add, L.tr_e le_rfl,
      L.tr_e (by norm_num), L.tr_mul_comm (L.e 2), L.tr_e_one_mul_e_two, ← hlam, smul_eq_mul]
    have h₁ : (1 - lam)⁻¹ * (lam + lam - lam ^ 2 - lam ^ 2) = 2 * lam := by
      field_simp
      ring
    rw [h₁, hlam']
    push_cast
    ring
  rw [htr] at hr'
  have h₂ : 1 - 2 * L.modulus⁻¹ ^ 2 = r := Complex.ofReal_injective hr'
  have h₃ : 2 * L.modulus⁻¹ ^ 2 ≤ 1 := by linarith
  have h₄ : 2 ≤ L.modulus ^ 2 := by
    have hpos := L.modulus_pos
    rw [inv_pow] at h₃
    have h₅ : 2 * (L.modulus ^ 2)⁻¹ * L.modulus ^ 2 ≤ 1 * L.modulus ^ 2 :=
      mul_le_mul_of_nonneg_right h₃ (by positivity)
    rwa [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, one_mul] at h₅
  exact Real.sqrt_le_iff.2 ⟨L.modulus_pos.le, h₄⟩



/-- The trace of a scalar is that scalar. -/
theorem tr_algebraMap (c : ℂ) : L.tr (algebraMap ℂ 𝔄 c) = c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, L.tr_one, smul_eq_mul, mul_one]

variable {L} in
/-- Two λ-lattices with the same algebras and the same Jones projections have the same trace:
the trace is the Markov trace, which the Jones projections compute. -/
theorem tr_eq_of_alg_eq_of_e_eq {L' : LambdaLattice 𝔄} (h₁ : ∀ i j, L.alg i j = L'.alg i j)
    (h₂ : ∀ j, L.e j = L'.e j) (x : 𝔄) : L.tr x = L'.tr x := by
  have key : ∀ n, ∀ x ∈ L.alg 0 n, L.tr x = L'.tr x := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [L.alg_eq_bot 0 0 le_rfl, StarSubalgebra.mem_bot] at hx
      obtain ⟨c, rfl⟩ := hx
      rw [L.tr_algebraMap, L'.tr_algebraMap]
    | succ n ih =>
      intro x hx
      have hx' : x ∈ L'.alg 0 (n + 1) := h₁ 0 (n + 1) ▸ hx
      have e₁ := L.e_mul_mul_e 0 (n + 1) (by omega) x hx
      have e₂ := L'.e_mul_mul_e 0 (n + 1) (by omega) x hx'
      rw [Nat.add_sub_cancel] at e₁ e₂
      rw [← h₂ (n + 1), e₁] at e₂
      have hmem : L.cond 0 n x - L'.cond 0 n x ∈ L.alg 0 (n + 1) :=
        L.alg_mono 0 n 0 (n + 1) le_rfl (by omega)
          (sub_mem (L.cond_mem 0 n x) (h₁ 0 n ▸ L'.cond_mem 0 n x))
      have hzero := L.eq_zero_of_mul_e_eq_zero (by omega) hmem (by rw [sub_mul, e₂, sub_self])
      rw [← L.tr_cond 0 n x, ← L'.tr_cond 0 n x, ih _ (L.cond_mem 0 n x), sub_eq_zero.1 hzero]
  obtain ⟨n, hn⟩ := L.exists_mem_alg x
  exact key n x hn

variable {L} in
/-- A λ-lattice is determined by its algebras and its Jones projections: the trace, the
conditional expectations and the modulus are not further choices. -/
theorem eq_of_alg_eq_of_e_eq {L' : LambdaLattice 𝔄} (h₁ : ∀ i j, L.alg i j = L'.alg i j)
    (h₂ : ∀ j, L.e j = L'.e j) : L = L' := by
  have htr : L.tr = L'.tr := LinearMap.ext (tr_eq_of_alg_eq_of_e_eq h₁ h₂)
  have hcond : L.cond = L'.cond := by
    funext i j
    refine LinearMap.ext fun x => ?_
    refine L.cond_eq_of_tr_mul_eq (h₁ i j ▸ L'.cond_mem i j x) fun z hz => ?_
    rw [htr, L'.tr_cond_mul i j x z (h₁ i j ▸ hz)]
  have hmod : L.modulus = L'.modulus := by
    refine L.modulus_eq_of_inv_sq_eq L' ?_
    rw [← L.tr_e le_rfl, ← L'.tr_e le_rfl, htr, h₂ 1]
  have halg : L.alg = L'.alg := funext fun i => funext fun j => h₁ i j
  have he : L.e = L'.e := funext h₂
  cases L
  cases L'
  simp only at htr hcond hmod halg he
  subst htr hcond hmod halg he
  rfl

end LambdaLattice

namespace LambdaLattice

variable {𝔄 𝔅 ℭ : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  [Ring ℭ] [StarRing ℭ] [Algebra ℂ ℭ] [StarModule ℂ ℭ]

/-- Every λ-lattice is isomorphic to itself. -/
theorem Isomorphic.refl (L : LambdaLattice 𝔄) : L.Isomorphic L :=
  ⟨StarAlgEquiv.refl ℂ 𝔄, fun _ _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl⟩

/-- Isomorphism of λ-lattices is symmetric. -/
theorem Isomorphic.symm {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅} (h : L.Isomorphic L') :
    L'.Isomorphic L := by
  obtain ⟨φ, h₁, h₂, h₃⟩ := h
  refine ⟨φ.symm, fun i j x => ?_, fun j => ?_, fun x => ?_⟩
  · rw [h₁ i j (φ.symm x), φ.apply_symm_apply]
  · rw [← h₂ j, φ.symm_apply_apply]
  · rw [← h₃ (φ.symm x), φ.apply_symm_apply]

/-- Isomorphism of λ-lattices is transitive. -/
theorem Isomorphic.trans {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅} {L'' : LambdaLattice ℭ}
    (h : L.Isomorphic L') (h' : L'.Isomorphic L'') : L.Isomorphic L'' := by
  obtain ⟨φ, h₁, h₂, h₃⟩ := h
  obtain ⟨ψ, h₁', h₂', h₃'⟩ := h'
  refine ⟨φ.trans ψ, fun i j x => ?_, fun j => ?_, fun x => ?_⟩
  · rw [h₁ i j x, h₁' i j (φ x)]
    rfl
  · rw [StarAlgEquiv.trans_apply, h₂ j, h₂' j]
  · rw [StarAlgEquiv.trans_apply, h₃' (φ x), h₃ x]

/-- Isomorphic λ-lattices have the same modulus. -/
theorem Isomorphic.modulus_eq {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}
    (h : L.Isomorphic L') : L.modulus = L'.modulus := by
  obtain ⟨φ, -, h₂, h₃⟩ := h
  refine L.modulus_eq_of_inv_sq_eq L' ?_
  rw [← L.tr_e le_rfl, ← L'.tr_e le_rfl, ← h₂ 1, h₃]

/-- A λ-lattice that is isomorphic to a standard one is standard. -/
theorem Isomorphic.isStandard {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}
    (h : L.Isomorphic L') (hs : L'.IsStandard) : L.IsStandard := by
  obtain ⟨φ, h₁, -, -⟩ := h
  intro i j k l hjk hij hkl x hx y hy
  apply φ.injective
  rw [map_mul, map_mul]
  exact hs i j k l hjk hij hkl _ ((h₁ i j x).1 hx) _ ((h₁ k l y).1 hy)

/-- Isomorphic λ-lattices are standard together. -/
theorem Isomorphic.isStandard_iff {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}
    (h : L.Isomorphic L') : L.IsStandard ↔ L'.IsStandard :=
  ⟨h.symm.isStandard, h.isStandard⟩

/-- An isomorphism of λ-lattices intertwines the conditional expectations. -/
theorem cond_apply_of_isomorphism {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅} (φ : 𝔄 ≃⋆ₐ[ℂ] 𝔅)
    (h₁ : ∀ i j x, x ∈ L.alg i j ↔ φ x ∈ L'.alg i j) (h₃ : ∀ x, L'.tr (φ x) = L.tr x)
    (i j : ℕ) (x : 𝔄) : L'.cond i j (φ x) = φ (L.cond i j x) := by
  refine L'.cond_eq_of_tr_mul_eq ((h₁ i j _).1 (L.cond_mem i j x)) fun z hz => ?_
  have hz' : φ (φ.symm z) = z := φ.apply_symm_apply z
  rw [← hz', ← map_mul, ← map_mul, h₃, h₃,
    L.tr_cond_mul i j x _ ((h₁ i j _).2 (by rw [hz']; exact hz))]

/-! ### Transport along an isomorphism of star-algebras -/

/-- A star-subalgebra is linearly isomorphic to its image under an isomorphism of
star-algebras. -/
theorem nonempty_linearEquiv_map_starAlgEquiv (φ : 𝔄 ≃⋆ₐ[ℂ] 𝔅) (S : StarSubalgebra ℂ 𝔄) :
    Nonempty (S ≃ₗ[ℂ] S.map (φ : 𝔄 →⋆ₐ[ℂ] 𝔅)) := by
  let f : S →ₗ[ℂ] S.map (φ : 𝔄 →⋆ₐ[ℂ] 𝔅) :=
    { toFun := fun x => ⟨φ x, ⟨x, x.2, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add φ (x : 𝔄) y)
      map_smul' := fun c x => Subtype.ext (map_smul φ c (x : 𝔄)) }
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext (φ.injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  exact ⟨LinearEquiv.ofBijective f hf⟩

/-- The image of a star-subalgebra under an isomorphism of star-algebras has the same
dimension. -/
theorem finrank_map_starAlgEquiv (φ : 𝔄 ≃⋆ₐ[ℂ] 𝔅) (S : StarSubalgebra ℂ 𝔄) :
    finrank ℂ (S.map (φ : 𝔄 →⋆ₐ[ℂ] 𝔅)) = finrank ℂ S :=
  (nonempty_linearEquiv_map_starAlgEquiv φ S).some.finrank_eq.symm

/-- The image under an isomorphism `φ` of the right multiples of `e` in a star-subalgebra `S` is
the space of right multiples of `φ e` in the image of `S`, and has the same dimension. -/
theorem finrank_map_mulRight_starAlgEquiv (φ : 𝔄 ≃⋆ₐ[ℂ] 𝔅) (S : StarSubalgebra ℂ 𝔄) (e : 𝔄) :
    finrank ℂ ((S.map (φ : 𝔄 →⋆ₐ[ℂ] 𝔅)).toSubalgebra.toSubmodule.map
      (LinearMap.mulRight ℂ (φ e))) =
      finrank ℂ (S.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ e)) := by
  let P := S.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ e)
  let Q := (S.map (φ : 𝔄 →⋆ₐ[ℂ] 𝔅)).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (φ e))
  have hPQ : ∀ x : P, φ (x : 𝔄) ∈ Q := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨φ x, ⟨x, hx, rfl⟩, (map_mul φ x e).symm⟩
  let f : P →ₗ[ℂ] Q :=
    { toFun := fun x => ⟨φ x, hPQ x⟩
      map_add' := fun x y => Subtype.ext (map_add φ (x : 𝔄) y)
      map_smul' := fun c x => Subtype.ext (map_smul φ c (x : 𝔄)) }
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext (φ.injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨_, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨⟨x * e, x, hx, rfl⟩, Subtype.ext (map_mul φ x e)⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq.symm

/-- The transport of a λ-lattice along an isomorphism `φ` of star-algebras: the algebras and the
Jones projections are the images under `φ`, the trace is `tr ∘ φ⁻¹`, the conditional
expectations are the conjugates `φ ∘ cond i j ∘ φ⁻¹`, and the modulus is the same. -/
def map (L : LambdaLattice 𝔄) (φ : 𝔄 ≃⋆ₐ[ℂ] 𝔅) : LambdaLattice 𝔅 where
  alg i j := (L.alg i j).map (φ : 𝔄 →⋆ₐ[ℂ] 𝔅)
  tr :=
    { toFun := fun y => L.tr (φ.symm y)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c x => by rw [map_smul, map_smul, RingHom.id_apply] }
  cond i j :=
    { toFun := fun y => φ (L.cond i j (φ.symm y))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := fun c x => by rw [map_smul, map_smul, map_smul, RingHom.id_apply] }
  e j := φ (L.e j)
  modulus := L.modulus
  alg_eq_bot i j h := by
    rw [L.alg_eq_bot i j h]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.1 hx
      exact StarSubalgebra.mem_bot.2 ⟨c, by simp [Algebra.algebraMap_eq_smul_one]⟩
    · intro hy
      obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.1 hy
      exact ⟨algebraMap ℂ 𝔄 c, StarSubalgebra.mem_bot.2 ⟨c, rfl⟩,
        by simp [Algebra.algebraMap_eq_smul_one]⟩
  alg_mono i j k l h₁ h₂ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, L.alg_mono i j k l h₁ h₂ hx, rfl⟩
  alg_finite i j := by
    have := L.alg_finite i j
    exact Module.Finite.equiv (nonempty_linearEquiv_map_starAlgEquiv φ (L.alg i j)).some
  exists_mem_alg y := by
    obtain ⟨n, hn⟩ := L.exists_mem_alg (φ.symm y)
    exact ⟨n, φ.symm y, hn, φ.apply_symm_apply y⟩
  tr_one := by
    show L.tr (φ.symm 1) = 1
    rw [map_one, L.tr_one]
  tr_mul_comm x y := by
    show L.tr (φ.symm (x * y)) = L.tr (φ.symm (y * x))
    rw [map_mul φ.symm, map_mul φ.symm, L.tr_mul_comm]
  tr_star_mul_self_pos y hy := by
    have h : φ.symm y ≠ 0 := fun h0 => hy (by
      have := congrArg φ h0
      rwa [φ.apply_symm_apply, map_zero] at this)
    obtain ⟨r, hr, h1⟩ := L.tr_star_mul_self_pos _ h
    refine ⟨r, hr, ?_⟩
    show L.tr (φ.symm (star y * y)) = r
    rw [map_mul φ.symm, map_star φ.symm, h1]
  cond_mem i j y := ⟨_, L.cond_mem i j (φ.symm y), rfl⟩
  tr_cond_mul i j y z hz := by
    obtain ⟨x, hx, rfl⟩ := hz
    show L.tr (φ.symm (φ (L.cond i j (φ.symm y)) * φ x)) = L.tr (φ.symm (y * φ x))
    rw [map_mul φ.symm, map_mul φ.symm, φ.symm_apply_apply, φ.symm_apply_apply,
      L.tr_cond_mul i j _ x hx]
  cond_cond i j k l h₁ h₂ h₃ y := by
    show φ (L.cond i j (φ.symm (φ (L.cond k l (φ.symm y))))) = φ (L.cond k j (φ.symm y))
    rw [φ.symm_apply_apply, L.cond_cond i j k l h₁ h₂ h₃]
  e_zero := by rw [L.e_zero, map_zero]
  e_mem j hj := ⟨_, L.e_mem j hj, rfl⟩
  e_isStarProjection j hj := by
    have h := L.e_isStarProjection j hj
    refine ⟨?_, ?_⟩
    · show φ (L.e j) * φ (L.e j) = φ (L.e j)
      rw [← map_mul, h.isIdempotentElem.eq]
    · show star (φ (L.e j)) = φ (L.e j)
      rw [← map_star, h.isSelfAdjoint.star_eq]
  e_mul_comm i j hi hij := by rw [← map_mul, ← map_mul, L.e_mul_comm i j hi hij]
  modulus_pos := L.modulus_pos
  e_mul_e_succ_mul_e j hj := by
    rw [← map_mul, ← map_mul, L.e_mul_e_succ_mul_e j hj, map_smul]
  e_succ_mul_e_mul_e_succ j hj := by
    rw [← map_mul, ← map_mul, L.e_succ_mul_e_mul_e_succ j hj, map_smul]
  e_mul_mul_e i j hij y hy := by
    obtain ⟨x, hx, rfl⟩ := hy
    show φ (L.e j) * φ x * φ (L.e j) = φ (L.cond i (j - 1) (φ.symm (φ x))) * φ (L.e j)
    rw [φ.symm_apply_apply, ← map_mul, ← map_mul, ← map_mul, L.e_mul_mul_e i j hij x hx]
  e_mul_mul_e' i j hi hij y hy := by
    obtain ⟨x, hx, rfl⟩ := hy
    show φ (L.e i) * φ x * φ (L.e i) = φ (L.cond (i + 1) j (φ.symm (φ x))) * φ (L.e i)
    rw [φ.symm_apply_apply, ← map_mul, ← map_mul, ← map_mul, L.e_mul_mul_e' i j hi hij x hx]
  finrank_alg_succ i j hij := by
    rw [finrank_map_starAlgEquiv, finrank_map_starAlgEquiv, L.finrank_alg_succ i j hij]
  finrank_alg_mul_e i j hij := by
    rw [finrank_map_mulRight_starAlgEquiv, finrank_map_starAlgEquiv, L.finrank_alg_mul_e i j hij]
  cond_e i j hij := by
    show φ (L.cond i j (φ.symm (φ (L.e j)))) = _
    rw [φ.symm_apply_apply, L.cond_e i j hij, map_smul, map_one]
  cond_e' j k hj hjk := by
    show φ (L.cond j k (φ.symm (φ (L.e j)))) = _
    rw [φ.symm_apply_apply, L.cond_e' j k hj hjk, map_smul, map_one]

/-- Membership in the algebras of a transported λ-lattice. -/
theorem mem_map_alg (L : LambdaLattice 𝔄) (φ : 𝔄 ≃⋆ₐ[ℂ] 𝔅) (i j : ℕ) (x : 𝔄) :
    φ x ∈ (L.map φ).alg i j ↔ x ∈ L.alg i j := by
  show φ x ∈ (L.alg i j).map (φ : 𝔄 →⋆ₐ[ℂ] 𝔅) ↔ _
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [← φ.injective h]
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- A λ-lattice is isomorphic to its transport along an isomorphism of star-algebras. -/
theorem isomorphic_map (L : LambdaLattice 𝔄) (φ : 𝔄 ≃⋆ₐ[ℂ] 𝔅) : L.Isomorphic (L.map φ) :=
  ⟨φ, fun i j x => (L.mem_map_alg φ i j x).symm, fun _ => rfl, fun x => by
    show L.tr (φ.symm (φ x)) = L.tr x
    rw [φ.symm_apply_apply]⟩

/-- **Isomorphism as transport of structure.** Two λ-lattices are isomorphic exactly when one is
the transport of the other along an isomorphism of star-algebras; the isomorphism need only
match the algebras and the Jones projections, the trace follows. -/
theorem map_eq_of_forall_mem_iff {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅} (φ : 𝔄 ≃⋆ₐ[ℂ] 𝔅)
    (h₁ : ∀ i j x, x ∈ L.alg i j ↔ φ x ∈ L'.alg i j) (h₂ : ∀ j, φ (L.e j) = L'.e j) :
    L.map φ = L' := by
  refine eq_of_alg_eq_of_e_eq (fun i j => ?_) h₂
  show (L.alg i j).map (φ : 𝔄 →⋆ₐ[ℂ] 𝔅) = L'.alg i j
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h₁ i j x).1 hx
  · intro hy
    refine ⟨φ.symm y, (h₁ i j _).2 ?_, φ.apply_symm_apply y⟩
    rwa [φ.apply_symm_apply]

end LambdaLattice
