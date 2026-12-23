import Canon.Lemmas.LambdaLattice.CommutingSquares

/-!
# The Markov conditions and the modulus of a λ-lattice of commuting squares

Consequences of the Markov conditions of a λ-lattice of commuting squares that do not need a
trace: the pull-down identity, the position of the Jones projections, the first gap in the
values of the index (`d = 1` or `d ≥ √2`), and the collapse of a lattice of modulus `1` to the
scalars.

* `CommutingSquareLattice.pull_down`: `d² E (x e j) e j = x e j` for `x` in `A i (j + 1)`.
* `CommutingSquareLattice.pull_down'`: the vertical pull-down identity
  `d² E (x e (i + 1)) e (i + 1) = x e (i + 1)` for `x` in `A i j`.
* `CommutingSquareLattice.modulus_eq_one_of_e_mem`: `e j` lies in `A j k` only in modulus `1`.
* `CommutingSquareLattice.modulus_eq_one_or_sqrt_two_le`: the modulus is `1` or at least `√2`.
* `CommutingSquareLattice.alg_eq_bot_of_modulus_eq_one`,
  `CommutingSquareLattice.algebraMap_bijective_of_modulus_eq_one`: in modulus `1` every algebra,
  and the union, is the scalars.
* `CommutingSquareLattice.isomorphic_of_forall_mem_iff`: an isomorphism of star-algebras that
  matches the algebras, the Jones projections and the vertical expectations of the first row
  matches all the expectations.
-/

open Module

namespace CommutingSquareLattice

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  (L : CommutingSquareLattice 𝔄)

/-- The parameter `λ = d⁻²`, as a complex number, is the real number `(d⁻¹) ^ 2`. -/
theorem inv_modulus_sq_eq_ofReal : (L.modulus : ℂ)⁻¹ ^ 2 = ((L.modulus⁻¹ ^ 2 : ℝ) : ℂ) := by
  push_cast
  rfl

/-- The modulus is `1` as soon as the parameter `λ = d⁻²` is. -/
theorem modulus_eq_one_of_inv_sq_eq_one (h : (L.modulus : ℂ)⁻¹ ^ 2 = 1) : L.modulus = 1 := by
  rw [L.inv_modulus_sq_eq_ofReal, ← Complex.ofReal_one] at h
  have h₁ : L.modulus⁻¹ ^ 2 = 1 := Complex.ofReal_injective h
  have h₂ : L.modulus⁻¹ = 1 := by
    have := inv_pos.2 L.modulus_pos
    nlinarith
  exact inv_eq_one.1 h₂

include L in
/-- A scalar multiple `c • 1` of the unit determines the scalar `c`. -/
theorem eq_of_smul_one_eq {c c' : ℂ} (h : c • (1 : 𝔄) = c' • 1) : c = c' := by
  have := L.nontrivial
  have h' := sub_eq_zero.2 h
  rw [← sub_smul] at h'
  exact sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right one_ne_zero)

/-! ### The Markov conditions -/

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

/-- The pull-down identity: `d² • E (x * e j) * e j = x * e j` for `x` in `A i (j + 1)`, where
`E` is the horizontal expectation onto `A i j`. -/
theorem pull_down {i j : ℕ} (hij : i + 1 ≤ j) {x : 𝔄} (hx : x ∈ L.alg i (j + 1)) :
    ((L.modulus : ℂ) ^ 2) • (L.er i j (x * L.e j) * L.e j) = x * L.e j := by
  obtain ⟨a, ha, hax⟩ := L.exists_mem_mul_e_eq hij hx
  rw [← hax, L.er_mul_left ha (L.e_mem_alg hij le_rfl), L.er_e hij, mul_smul_comm, mul_one,
    smul_mul_assoc, smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2
      L.modulus_pos.ne')), one_smul]

/-- The spaces `A i j * e k` and `A i j * e (k + 1)` have the same dimension when both Jones
projections lie in `A i j`. -/
theorem finrank_map_mulRight_e_succ {i j k : ℕ} (hik : i + 1 ≤ k) (hkj : k + 2 ≤ j) :
    finrank ℂ ((L.alg i j).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (L.e k))) =
      finrank ℂ ((L.alg i j).toSubalgebra.toSubmodule.map
        (LinearMap.mulRight ℂ (L.e (k + 1)))) := by
  have := L.alg_finite i j
  have hk : L.e k ∈ L.alg i j := L.e_mem_alg hik (by omega)
  have hk' : L.e (k + 1) ∈ L.alg i j := L.e_mem_alg (by omega) (by omega)
  have hd : ((L.modulus : ℂ) ^ 2) * ((L.modulus : ℂ)⁻¹ ^ 2) = 1 := by
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 L.modulus_pos.ne'))]
  -- a general inequality: `dim (A p) ≤ dim (A q)` when `p = d² p q p` with `p`, `q` in `A`
  have key : ∀ p q : 𝔄, p ∈ L.alg i j → q ∈ L.alg i j →
      p * q * p = ((L.modulus : ℂ)⁻¹ ^ 2) • p →
      finrank ℂ ((L.alg i j).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ p)) ≤
        finrank ℂ ((L.alg i j).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ q)) := by
    intro p q hp hq hpq
    have : FiniteDimensional ℂ
        ((L.alg i j).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ q)) :=
      Module.Finite.map _ _
    have hle : (L.alg i j).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ p) ≤
        ((L.alg i j).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ q)).map
          (LinearMap.mulRight ℂ p) := by
      rintro _ ⟨a, ha, rfl⟩
      refine ⟨((L.modulus : ℂ) ^ 2) • (a * p) * q, ⟨((L.modulus : ℂ) ^ 2) • (a * p),
        (L.alg i j).smul_mem ((L.alg i j).mul_mem ha hp) _, rfl⟩, ?_⟩
      show ((L.modulus : ℂ) ^ 2) • (a * p) * q * p = a * p
      rw [smul_mul_assoc, smul_mul_assoc, mul_assoc a p q, mul_assoc a (p * q) p, hpq,
        mul_smul_comm, smul_smul, hd, one_smul]
    exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)
  exact le_antisymm (key _ _ hk hk' (L.e_mul_e_succ_mul_e k (by omega)))
    (key _ _ hk' hk (L.e_succ_mul_e_mul_e_succ k (by omega)))

/-- The space `A i j * e (i + 1)` has the dimension of `A (i + 1) j`. -/
theorem finrank_alg_mul_e_succ {i j : ℕ} (hij : i + 2 ≤ j) :
    finrank ℂ ((L.alg i j).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (L.e (i + 1)))) =
      finrank ℂ (L.alg (i + 1) j) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have h : ∀ n, i + 1 + n ≤ m →
      finrank ℂ ((L.alg i (m + 1)).toSubalgebra.toSubmodule.map
        (LinearMap.mulRight ℂ (L.e (i + 1)))) =
      finrank ℂ ((L.alg i (m + 1)).toSubalgebra.toSubmodule.map
        (LinearMap.mulRight ℂ (L.e (i + 1 + n)))) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [ih (by omega), L.finrank_map_mulRight_e_succ (by omega) (by omega)]
      rfl
  have h1 := h (m - (i + 1)) (by omega)
  have h2 : i + 1 + (m - (i + 1)) = m := by omega
  rw [h2] at h1
  rw [h1, L.finrank_alg_mul_e i m (by omega), L.finrank_alg_succ i m (by omega)]

/-- Every element of `A i j * e (i + 1)` is `a * e (i + 1)` for some `a` in `A (i + 1) j`. -/
theorem exists_mem_mul_e_succ_eq {i j : ℕ} (hij : i + 2 ≤ j) {x : 𝔄} (hx : x ∈ L.alg i j) :
    ∃ a ∈ L.alg (i + 1) j, a * L.e (i + 1) = x * L.e (i + 1) := by
  have := L.alg_finite i j
  have := L.alg_finite (i + 1) j
  let M : Submodule ℂ 𝔄 :=
    (L.alg i j).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (L.e (i + 1)))
  have hM : ∀ a ∈ L.alg (i + 1) j, a * L.e (i + 1) ∈ M := fun a ha =>
    Submodule.mem_map_of_mem (f := LinearMap.mulRight ℂ (L.e (i + 1)))
      (L.alg_mono (i + 1) j i j (by omega) le_rfl ha)
  let f : L.alg (i + 1) j →ₗ[ℂ] M :=
    { toFun := fun a => ⟨a.1 * L.e (i + 1), hM a.1 a.2⟩
      map_add' := fun a b => Subtype.ext (add_mul a.1 b.1 (L.e (i + 1)))
      map_smul' := fun c a => Subtype.ext (smul_mul_assoc c a.1 (L.e (i + 1))) }
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun a ha => Subtype.ext ?_
    exact L.eq_zero_of_mul_e_eq_zero' (by omega) a.2 (congrArg Subtype.val ha)
  have : FiniteDimensional ℂ M := Module.Finite.map _ _
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (L.finrank_alg_mul_e_succ hij).symm).1 hf
  obtain ⟨a, ha⟩ := hsurj ⟨x * L.e (i + 1), Submodule.mem_map_of_mem
    (f := LinearMap.mulRight ℂ (L.e (i + 1))) hx⟩
  exact ⟨a.1, a.2, congrArg Subtype.val ha⟩

/-- The vertical pull-down identity: `d² • E (x * e (i + 1)) * e (i + 1) = x * e (i + 1)` for
`x` in `A i j`, where `E` is the vertical expectation onto `A (i + 1) j`. -/
theorem pull_down' {i j : ℕ} (hij : i + 2 ≤ j) {x : 𝔄} (hx : x ∈ L.alg i j) :
    ((L.modulus : ℂ) ^ 2) • (L.el i j (x * L.e (i + 1)) * L.e (i + 1)) = x * L.e (i + 1) := by
  obtain ⟨a, ha, hax⟩ := L.exists_mem_mul_e_succ_eq hij hx
  rw [← hax, L.el_mul_left ha (L.e_mem_alg le_rfl hij), L.el_e hij, mul_smul_comm, mul_one,
    smul_mul_assoc, smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2
      L.modulus_pos.ne')), one_smul]

/-- The pull-down condition of the rows: `A i (j + 1) * e j = A i j * e j`. -/
theorem map_mulRight_e_eq {i j : ℕ} (hij : i + 1 ≤ j) :
    (L.alg i (j + 1)).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (L.e j)) =
      (L.alg i j).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (L.e j)) := by
  refine le_antisymm ?_ (Submodule.map_mono fun x hx => L.alg_le_succ i j hx)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, hax⟩ := L.exists_mem_mul_e_eq hij hx
  exact ⟨a, ha, hax⟩

/-- The pull-down condition of the columns: `A i j * e (i + 1) = A (i + 1) j * e (i + 1)`. -/
theorem map_mulRight_e_succ_eq {i j : ℕ} (hij : i + 2 ≤ j) :
    (L.alg i j).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (L.e (i + 1))) =
      (L.alg (i + 1) j).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (L.e (i + 1))) := by
  refine le_antisymm ?_ (Submodule.map_mono fun x hx => L.alg_succ_le i j hx)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, hax⟩ := L.exists_mem_mul_e_succ_eq hij hx
  exact ⟨a, ha, hax⟩

/-- An element of `A i (j + 1)` lies in `A i j` exactly when it commutes with `e (j + 1)`. -/
theorem mem_alg_iff_e_mul_comm {i j : ℕ} (hij : i ≤ j) {x : 𝔄} (hx : x ∈ L.alg i (j + 1)) :
    x ∈ L.alg i j ↔ L.e (j + 1) * x = x * L.e (j + 1) := by
  refine ⟨fun h => L.e_mul_comm_of_mem le_rfl h, fun h => ?_⟩
  have hp : L.e (j + 1) * L.e (j + 1) = L.e (j + 1) :=
    (L.e_isStarProjection (j + 1) (by omega)).isIdempotentElem
  have h1 : (L.er i j x - x) * L.e (j + 1) = 0 := by
    rw [sub_mul, ← L.e_mul_mul_e_eq hij hx, h, mul_assoc, hp, sub_self]
  have h2 := L.eq_zero_of_mul_e_eq_zero (i := i) (by omega)
    (sub_mem (L.alg_le_succ i j (L.er_mem i j x)) hx) h1
  rw [← sub_eq_zero.1 h2]
  exact L.er_mem i j x

/-- For `1 ≤ i < j`, an element of `A i j` lies in `A (i + 1) j` exactly when it commutes with
`e i`. -/
theorem mem_alg_succ_iff_e_mul_comm {i j : ℕ} (hi : 1 ≤ i) (hij : i + 1 ≤ j) {x : 𝔄}
    (hx : x ∈ L.alg i j) : x ∈ L.alg (i + 1) j ↔ L.e i * x = x * L.e i := by
  refine ⟨fun h => L.e_mul_comm_of_mem' hi le_rfl h, fun h => ?_⟩
  have hp : L.e i * L.e i = L.e i := (L.e_isStarProjection i hi).isIdempotentElem
  have h1 : (L.el i j x - x) * L.e i = 0 := by
    rw [sub_mul, ← L.e_mul_mul_e_eq' hi hij hx, h, mul_assoc, hp, sub_self]
  have h2 := L.eq_zero_of_mul_e_eq_zero' (j := j) hi
    (sub_mem (L.alg_succ_le i j (L.el_mem i j x)) hx) h1
  rw [← sub_eq_zero.1 h2]
  exact L.el_mem i j x

/-! ### The modulus -/

/-- If the Jones projection `e j` lies in `A j k`, then the modulus is `1`. -/
theorem modulus_eq_one_of_e_mem {j k : ℕ} (hj : 1 ≤ j) (hjk : j + 1 ≤ k)
    (h : L.e j ∈ L.alg j k) : L.modulus = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have h₁ : L.e (m + 1) = ((L.modulus : ℂ)⁻¹ ^ 2) • (1 : 𝔄) := by
    rw [← L.el_e (i := m) (j := k) (by omega), L.el_of_mem h]
  have h₂ := (L.e_isStarProjection (m + 1) hj).isIdempotentElem.eq
  rw [h₁, smul_mul_smul_comm, mul_one] at h₂
  have h₃ := L.eq_of_smul_one_eq h₂
  exact L.modulus_eq_one_of_inv_sq_eq_one
    (mul_left_cancel₀ L.inv_modulus_sq_ne_zero (h₃.trans (mul_one _).symm))

/-- If a Jones projection is a scalar, then the modulus is `1`. -/
theorem modulus_eq_one_of_e_eq_smul_one {j : ℕ} (hj : 1 ≤ j) {c : ℂ} (h : L.e j = c • 1) :
    L.modulus = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have h₁ := L.er_e (i := m) (j := m + 1) le_rfl
  rw [h, L.er_smul c (one_mem _), L.er_one] at h₁
  have hc := L.eq_of_smul_one_eq h₁
  have h₂ := (L.e_isStarProjection (m + 1) hj).isIdempotentElem.eq
  rw [h, smul_mul_smul_comm, mul_one] at h₂
  have h₃ := L.eq_of_smul_one_eq h₂
  rw [hc] at h₃
  exact L.modulus_eq_one_of_inv_sq_eq_one
    (mul_left_cancel₀ L.inv_modulus_sq_ne_zero (h₃.trans (mul_one _).symm))

/-- Unless the modulus is `1`, the Jones projection `e j` lies in `A i k` exactly when
`i < j < k`. -/
theorem e_mem_alg_iff (h : L.modulus ≠ 1) {i j k : ℕ} (hj : 1 ≤ j) :
    L.e j ∈ L.alg i k ↔ i + 1 ≤ j ∧ j + 1 ≤ k := by
  refine ⟨fun hmem => ?_, fun ⟨hij, hjk⟩ => L.e_mem_alg hij hjk⟩
  by_contra hcon
  rcases Nat.lt_or_ge j k with hjk | hkj
  · -- then `j ≤ i`, and `e j` lies in `A j k`
    have hji : j ≤ i := by omega
    exact h (L.modulus_eq_one_of_e_mem hj hjk (L.alg_mono i k j k hji le_rfl hmem))
  · rcases Nat.lt_or_ge i j with hij | hji
    · -- `e j` lies in `A i j`, where the expectation fixes it
      have h₁ := L.er_e (i := i) (j := j) hij
      rw [L.er_of_mem (L.alg_mono i k i j le_rfl hkj hmem)] at h₁
      exact h (L.modulus_eq_one_of_e_eq_smul_one hj h₁)
    · -- `A i k` is the scalars
      rw [L.alg_eq_bot i k (by omega), StarSubalgebra.mem_bot] at hmem
      obtain ⟨c, hc⟩ := hmem
      rw [Algebra.algebraMap_eq_smul_one] at hc
      exact h (L.modulus_eq_one_of_e_eq_smul_one hj hc.symm)

/-- Unless the modulus is `1`, consecutive Jones projections do not commute. -/
theorem e_mul_e_succ_ne (h : L.modulus ≠ 1) {j : ℕ} (hj : 1 ≤ j) :
    L.e j * L.e (j + 1) ≠ L.e (j + 1) * L.e j := by
  intro hc
  have hi₁ := (L.e_isStarProjection j hj).isIdempotentElem.eq
  have hi₂ := (L.e_isStarProjection (j + 1) (by omega)).isIdempotentElem.eq
  have ha : L.e j * L.e (j + 1) = ((L.modulus : ℂ)⁻¹ ^ 2) • L.e j :=
    calc L.e j * L.e (j + 1) = L.e j * L.e j * L.e (j + 1) := by rw [hi₁]
      _ = L.e j * (L.e (j + 1) * L.e j) := by rw [mul_assoc, hc]
      _ = L.e j * L.e (j + 1) * L.e j := (mul_assoc _ _ _).symm
      _ = ((L.modulus : ℂ)⁻¹ ^ 2) • L.e j := L.e_mul_e_succ_mul_e j hj
  have hb : L.e j * L.e (j + 1) = ((L.modulus : ℂ)⁻¹ ^ 2) • L.e (j + 1) :=
    calc L.e j * L.e (j + 1) = L.e (j + 1) * L.e j := hc
      _ = L.e (j + 1) * L.e (j + 1) * L.e j := by rw [hi₂]
      _ = L.e (j + 1) * (L.e j * L.e (j + 1)) := by rw [mul_assoc, ← hc]
      _ = L.e (j + 1) * L.e j * L.e (j + 1) := (mul_assoc _ _ _).symm
      _ = ((L.modulus : ℂ)⁻¹ ^ 2) • L.e (j + 1) := L.e_succ_mul_e_mul_e_succ j hj
  have he : L.e j = L.e (j + 1) :=
    smul_right_injective _ L.inv_modulus_sq_ne_zero (ha.symm.trans hb)
  rw [← he, hi₁] at ha
  have h₁ : ((1 : ℂ) - (L.modulus : ℂ)⁻¹ ^ 2) • L.e j = 0 := by
    rw [sub_smul, one_smul, ← ha, sub_self]
  have h₂ := (smul_eq_zero.1 h₁).resolve_right (L.e_ne_zero hj)
  exact h (L.modulus_eq_one_of_inv_sq_eq_one (sub_eq_zero.1 h₂).symm)

/-- The dimension of `A i j` depends on `j - i` only. -/
theorem finrank_alg_add (i k : ℕ) : finrank ℂ (L.alg i (i + k)) = finrank ℂ (L.alg 0 k) := by
  induction i with
  | zero => rw [Nat.zero_add]
  | succ i ih =>
    rw [← ih, L.finrank_alg_succ i (i + k) (Nat.le_add_right i k), Nat.add_right_comm]

/-- The modulus is determined by the first two Jones projections. -/
theorem modulus_eq_of_e_eq (L' : CommutingSquareLattice 𝔄) (h₁ : L.e 1 = L'.e 1)
    (h₂ : L.e 2 = L'.e 2) : L.modulus = L'.modulus := by
  refine L.modulus_eq_of_inv_sq_eq L' ?_
  have h := L.e_mul_e_succ_mul_e 1 le_rfl
  rw [h₁, h₂, L'.e_mul_e_succ_mul_e 1 le_rfl] at h
  have h' := sub_eq_zero.2 h
  rw [← sub_smul] at h'
  exact (sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right (L'.e_ne_zero le_rfl))).symm

/-- The composite of the horizontal expectations of the first row from `A 0 3` down to the
scalars `A 0 0`. -/
noncomputable def state₃ (x : 𝔄) : 𝔄 := L.er 0 0 (L.er 0 1 (L.er 0 2 x))

/-- The composite expectation `state₃` takes `1` to `1`. -/
theorem state₃_one : L.state₃ 1 = 1 := by
  rw [state₃, L.er_one, L.er_one, L.er_one]

/-- The composite expectation `state₃` is additive on `A 0 3`. -/
theorem state₃_add {x y : 𝔄} (hx : x ∈ L.alg 0 3) (hy : y ∈ L.alg 0 3) :
    L.state₃ (x + y) = L.state₃ x + L.state₃ y := by
  rw [state₃, L.er_add hx hy, L.er_add (L.er_mem 0 2 x) (L.er_mem 0 2 y),
    L.er_add (L.er_mem 0 1 _) (L.er_mem 0 1 _)]
  rfl

/-- The composite expectation `state₃` takes a difference of elements of `A 0 3` to the difference
of their values. -/
theorem state₃_sub {x y : 𝔄} (hx : x ∈ L.alg 0 3) (hy : y ∈ L.alg 0 3) :
    L.state₃ (x - y) = L.state₃ x - L.state₃ y := by
  rw [state₃, L.er_sub hx hy, L.er_sub (L.er_mem 0 2 x) (L.er_mem 0 2 y),
    L.er_sub (L.er_mem 0 1 _) (L.er_mem 0 1 _)]
  rfl

/-- The composite expectation `state₃` commutes with multiplication by a scalar on `A 0 3`. -/
theorem state₃_smul (c : ℂ) {x : 𝔄} (hx : x ∈ L.alg 0 3) :
    L.state₃ (c • x) = c • L.state₃ x := by
  rw [state₃, L.er_smul c hx, L.er_smul c (L.er_mem 0 2 x), L.er_smul c (L.er_mem 0 1 _)]
  rfl

/-- The composite expectation takes `star x * x`, for `x` in `A 0 3`, to a nonnegative real
multiple of the unit. -/
theorem exists_state₃_star_mul_self {x : 𝔄} (hx : x ∈ L.alg 0 3) :
    ∃ r : ℝ, 0 ≤ r ∧ L.state₃ (star x * x) = (r : ℂ) • (1 : 𝔄) := by
  obtain ⟨y, hy, hy'⟩ := L.exists_er_star_mul_self (i := 0) (j := 2) hx
  obtain ⟨z, hz, hz'⟩ := L.exists_er_star_mul_self (i := 0) (j := 1) hy
  obtain ⟨w, hw, hw'⟩ := L.exists_er_star_mul_self (i := 0) (j := 0) hz
  rw [L.alg_eq_bot 0 0 le_rfl, StarSubalgebra.mem_bot] at hw
  obtain ⟨c, rfl⟩ := hw
  refine ⟨Complex.normSq c, Complex.normSq_nonneg c, ?_⟩
  rw [state₃, hy', hz', hw', Algebra.algebraMap_eq_smul_one, star_smul, star_one,
    smul_mul_smul_comm, one_mul, Complex.star_def, Complex.normSq_eq_conj_mul_self]

/-- The first gap in the values of the index: a λ-lattice of commuting squares has modulus `1`
or at least `√2`. -/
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
  -- the Jones projections `e 1`, `e 2` and their products lie in `A 0 3`
  have h1 : L.e 1 ∈ L.alg 0 2 := L.e_mem 1 le_rfl
  have h1' : L.e 1 ∈ L.alg 0 3 := L.e_mem_alg le_rfl (by norm_num)
  have h2 : L.e 2 ∈ L.alg 0 3 := L.e_mem_alg (by norm_num) le_rfl
  have hone : ∀ n, (1 : 𝔄) ∈ L.alg 0 n := fun n => one_mem _
  -- the values of the composite expectation
  have hs1 : L.state₃ (L.e 1) = lam • 1 := by
    rw [state₃, L.er_of_mem h1, L.er_e le_rfl, L.er_smul _ (hone 1), L.er_one]
  have hs2 : L.state₃ (L.e 2) = lam • 1 := by
    rw [state₃, L.er_e (by norm_num), L.er_smul _ (hone 2), L.er_one, L.er_smul _ (hone 1),
      L.er_one]
  have hs12 : L.state₃ (L.e 1 * L.e 2) = (lam * lam) • 1 := by
    rw [state₃, L.er_mul_left h1 h2, L.er_e (by norm_num), mul_smul_comm, mul_one,
      L.er_smul _ h1, L.er_e le_rfl, smul_smul, L.er_smul _ (hone 1), L.er_one]
  have hs21 : L.state₃ (L.e 2 * L.e 1) = (lam * lam) • 1 := by
    rw [state₃, L.er_mul_right h2 h1, L.er_e (by norm_num), smul_mul_assoc, one_mul,
      L.er_smul _ h1, L.er_e le_rfl, smul_smul, L.er_smul _ (hone 1), L.er_one]
  have hsum : L.e 1 + L.e 2 - L.e 1 * L.e 2 - L.e 2 * L.e 1 ∈ L.alg 0 3 :=
    sub_mem (sub_mem (add_mem h1' h2) (mul_mem h1' h2)) (mul_mem h2 h1')
  have hp3 : p ∈ L.alg 0 3 := SMulMemClass.smul_mem _ hsum
  have hsp : L.state₃ (1 - p) = (1 - 2 * lam) • (1 : 𝔄) := by
    rw [L.state₃_sub (hone 3) hp3, L.state₃_one, hp, L.state₃_smul _ hsum,
      L.state₃_sub (sub_mem (add_mem h1' h2) (mul_mem h1' h2)) (mul_mem h2 h1'),
      L.state₃_sub (add_mem h1' h2) (mul_mem h1' h2), L.state₃_add h1' h2, hs1, hs2, hs12, hs21,
      ← add_smul, ← sub_smul, ← sub_smul, smul_smul]
    have h₁ : (1 - lam)⁻¹ * (lam + lam - lam * lam - lam * lam) = 2 * lam := by
      field_simp
      ring
    rw [h₁, sub_smul, one_smul]
  obtain ⟨r, hr, hr'⟩ := L.exists_state₃_star_mul_self (sub_mem (hone 3) hp3)
  rw [hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq, hsp] at hr'
  have h₂' := L.eq_of_smul_one_eq hr'
  rw [hlam'] at h₂'
  have h₂ : 1 - 2 * L.modulus⁻¹ ^ 2 = r := by
    apply Complex.ofReal_injective
    rw [← h₂']
    push_cast
    ring
  have h₃ : 2 * L.modulus⁻¹ ^ 2 ≤ 1 := by linarith
  have h₄ : 2 ≤ L.modulus ^ 2 := by
    have hpos := L.modulus_pos
    rw [inv_pow] at h₃
    have h₅ : 2 * (L.modulus ^ 2)⁻¹ * L.modulus ^ 2 ≤ 1 * L.modulus ^ 2 :=
      mul_le_mul_of_nonneg_right h₃ (by positivity)
    rwa [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, one_mul] at h₅
  exact Real.sqrt_le_iff.2 ⟨L.modulus_pos.le, h₄⟩

/-! ### Modulus one -/

/-- In a λ-lattice of commuting squares of modulus `1` the Jones projections are `1`: the
expectation of the projection `1 - e j` is zero. -/
theorem e_eq_one_of_modulus_eq_one (h : L.modulus = 1) {j : ℕ} (hj : 1 ≤ j) : L.e j = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hq : IsStarProjection (1 - L.e (m + 1)) := (L.e_isStarProjection (m + 1) hj).one_sub
  have hmem : L.e (m + 1) ∈ L.alg m (m + 1 + 1) := L.e_mem_alg le_rfl le_rfl
  have h0 : L.er m (m + 1) (star (1 - L.e (m + 1)) * (1 - L.e (m + 1))) = 0 := by
    rw [hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq, L.er_sub (one_mem _) hmem, L.er_one,
      L.er_e le_rfl, h, Complex.ofReal_one, inv_one, one_pow, one_smul, sub_self]
  exact (sub_eq_zero.1 (L.eq_zero_of_er_star_mul_self (sub_mem (one_mem _) hmem) h0)).symm

/-- In a λ-lattice of commuting squares of modulus `1` every algebra `A i j` is the scalars. -/
theorem alg_eq_bot_of_modulus_eq_one (h : L.modulus = 1) (i j : ℕ) : L.alg i j = ⊥ := by
  induction j with
  | zero => exact L.alg_eq_bot i 0 (Nat.zero_le i)
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hij | hij
    · refine le_antisymm (fun x hx => ?_) bot_le
      have hx' := L.e_mul_mul_e_eq (i := i) (j := j) (by omega) hx
      rw [L.e_eq_one_of_modulus_eq_one h (by omega), one_mul, mul_one, mul_one] at hx'
      rw [← ih, hx']
      exact L.er_mem i j x
    · exact L.alg_eq_bot i (j + 1) hij

/-- The union of a λ-lattice of commuting squares of modulus `1` is the scalars. -/
theorem algebraMap_bijective_of_modulus_eq_one (h : L.modulus = 1) :
    Function.Bijective (algebraMap ℂ 𝔄) := by
  have := L.nontrivial
  refine ⟨(algebraMap ℂ 𝔄).injective, fun x => ?_⟩
  obtain ⟨n, hn⟩ := L.exists_mem_alg x
  rw [L.alg_eq_bot_of_modulus_eq_one h] at hn
  exact StarSubalgebra.mem_bot.1 hn

/-- Every λ-lattice of commuting squares of modulus `1` is standard. -/
theorem isStandard_of_modulus_eq_one (h : L.modulus = 1) : L.IsStandard := by
  intro i j k l _ _ _ x hx y _
  rw [L.alg_eq_bot_of_modulus_eq_one h, StarSubalgebra.mem_bot] at hx
  obtain ⟨c, rfl⟩ := hx
  exact Algebra.commutes c y

/-- Any two λ-lattices of commuting squares of modulus `1` are isomorphic, whatever their
ambient algebras. -/
theorem isomorphic_of_modulus_eq_one (L' : CommutingSquareLattice 𝔅) (h : L.modulus = 1)
    (h' : L'.modulus = 1) : L.Isomorphic L' := by
  have hb := L.algebraMap_bijective_of_modulus_eq_one h
  have hb' := L'.algebraMap_bijective_of_modulus_eq_one h'
  let ψ : ℂ ≃⋆ₐ[ℂ] 𝔄 := StarAlgEquiv.ofBijective (StarAlgHom.ofId ℂ 𝔄) hb
  let ψ' : ℂ ≃⋆ₐ[ℂ] 𝔅 := StarAlgEquiv.ofBijective (StarAlgHom.ofId ℂ 𝔅) hb'
  have hall : ∀ i j (x : 𝔄), x ∈ L.alg i j := fun i j x => by
    rw [L.alg_eq_bot_of_modulus_eq_one h]
    exact StarSubalgebra.mem_bot.2 (hb.2 x)
  have hall' : ∀ i j (x : 𝔅), x ∈ L'.alg i j := fun i j x => by
    rw [L'.alg_eq_bot_of_modulus_eq_one h']
    exact StarSubalgebra.mem_bot.2 (hb'.2 x)
  refine isomorphic_iff.2
    ⟨ψ.symm.trans ψ', fun i j x => ⟨fun _ => hall' i j _, fun _ => hall i j x⟩,
    fun j => ?_, fun i j x _ => ?_, fun i j x _ => ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [L.e_zero, L'.e_zero, map_zero]
    · rw [L.e_eq_one_of_modulus_eq_one h hj, L'.e_eq_one_of_modulus_eq_one h' hj, map_one]
  · rw [L.er_of_mem (hall i j x), L'.er_of_mem (hall' i j _)]
  · rw [L.el_of_mem (hall (i + 1) j x), L'.el_of_mem (hall' (i + 1) j _)]

/-! ### The clauses of an isomorphism -/

/-- An isomorphism of star-algebras that matches the algebras and the Jones projections of two
λ-lattices of commuting squares matches their horizontal expectations: `e (j + 1)` implements
the expectation of `A i (j + 1)` onto `A i j`, and right multiplication by it is injective. -/
theorem map_er_of_forall_mem_iff {L : CommutingSquareLattice 𝔄} {L' : CommutingSquareLattice 𝔅}
    (φ : 𝔄 ≃⋆ₐ[ℂ] 𝔅) (h₁ : ∀ i j x, x ∈ L.alg i j ↔ φ x ∈ L'.alg i j)
    (h₂ : ∀ j, φ (L.e j) = L'.e j) {i j : ℕ} {x : 𝔄} (hx : x ∈ L.alg i (j + 1)) :
    φ (L.er i j x) = L'.er i j (φ x) := by
  rcases Nat.lt_or_ge j i with hji | hij
  · have hx' : x ∈ L.alg i j := by
      rw [L.alg_eq_bot i j (by omega)]
      rwa [L.alg_eq_bot i (j + 1) (by omega)] at hx
    rw [L.er_of_mem hx', L'.er_of_mem ((h₁ i j x).1 hx')]
  · have h := congrArg φ (L.e_mul_mul_e_eq hij hx)
    rw [map_mul, map_mul, map_mul, h₂, L'.e_mul_mul_e_eq hij ((h₁ i (j + 1) x).1 hx)] at h
    have h4 : (L'.er i j (φ x) - φ (L.er i j x)) * L'.e (j + 1) = 0 := by
      rw [sub_mul, h, sub_self]
    have h5 := L'.eq_zero_of_mul_e_eq_zero (i := i) (j := j + 1) (by omega)
      (L'.alg_le_succ i j (sub_mem (L'.er_mem i j _) ((h₁ i j _).1 (L.er_mem i j x)))) h4
    exact (sub_eq_zero.1 h5).symm

/-- An isomorphism of star-algebras that matches the algebras and the Jones projections of two
λ-lattices of commuting squares matches their vertical expectations from the second row on:
`e i` implements the expectation of `A i j` onto `A (i + 1) j`, and right multiplication by it
is injective. -/
theorem map_el_of_forall_mem_iff {L : CommutingSquareLattice 𝔄} {L' : CommutingSquareLattice 𝔅}
    (φ : 𝔄 ≃⋆ₐ[ℂ] 𝔅) (h₁ : ∀ i j x, x ∈ L.alg i j ↔ φ x ∈ L'.alg i j)
    (h₂ : ∀ j, φ (L.e j) = L'.e j) {i j : ℕ} (hi : 1 ≤ i) {x : 𝔄} (hx : x ∈ L.alg i j) :
    φ (L.el i j x) = L'.el i j (φ x) := by
  rcases Nat.lt_or_ge i j with hij | hji
  · have h := congrArg φ (L.e_mul_mul_e_eq' hi hij hx)
    rw [map_mul, map_mul, map_mul, h₂, L'.e_mul_mul_e_eq' hi hij ((h₁ i j x).1 hx)] at h
    have h4 : (L'.el i j (φ x) - φ (L.el i j x)) * L'.e i = 0 := by
      rw [sub_mul, h, sub_self]
    have h5 := L'.eq_zero_of_mul_e_eq_zero' (i := i) (j := j) hi
      (L'.alg_succ_le i j (sub_mem (L'.el_mem i j _) ((h₁ (i + 1) j _).1 (L.el_mem i j x)))) h4
    exact (sub_eq_zero.1 h5).symm
  · have hx' : x ∈ L.alg (i + 1) j := by
      rw [L.alg_eq_bot (i + 1) j (by omega)]
      rwa [L.alg_eq_bot i j hji] at hx
    rw [L.el_of_mem hx', L'.el_of_mem ((h₁ (i + 1) j x).1 hx')]

/-- Two λ-lattices of commuting squares are isomorphic as soon as an isomorphism of
star-algebras matches their algebras, their Jones projections and the vertical expectations of
their first rows: it then matches all the expectations. -/
theorem isomorphic_of_forall_mem_iff {L : CommutingSquareLattice 𝔄}
    {L' : CommutingSquareLattice 𝔅} (φ : 𝔄 ≃⋆ₐ[ℂ] 𝔅)
    (h₁ : ∀ i j x, x ∈ L.alg i j ↔ φ x ∈ L'.alg i j) (h₂ : ∀ j, φ (L.e j) = L'.e j)
    (h₃ : ∀ j x, x ∈ L.alg 0 j → φ (L.el 0 j x) = L'.el 0 j (φ x)) : L.Isomorphic L' :=
  isomorphic_iff.2 ⟨φ, h₁, h₂, fun _ _ _ hx => map_er_of_forall_mem_iff φ h₁ h₂ hx,
    fun i j x hx => by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact h₃ j x hx
      · exact map_el_of_forall_mem_iff φ h₁ h₂ hi hx⟩

end CommutingSquareLattice
