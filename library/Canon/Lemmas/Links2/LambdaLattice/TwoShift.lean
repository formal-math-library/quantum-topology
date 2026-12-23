import Canon.Lemmas.LambdaLattice.CommutingSquares
import Canon.Lemmas.LambdaLattice.Shift
import Mathlib.Data.List.Intervals

/-!
# Sliding elements along words in the Jones projections

In a λ-lattice of commuting squares let `u` be the word `e (i + 1) * e (i + 2) * ⋯ * e (j + 1)`.
For every `x` in `A i j` there is exactly one `y` in `A (i + 1) (j + 2)` with `y u = u x`. It lies
in `A (i + 2) (j + 2)`, and up to a power of the modulus it is the vertical expectation of
`u x u*` (`slide_mem`, `slide_mul_jonesWord`, `eq_of_mul_jonesWord_eq`). These are the facts
behind the 2-shift.
-/

open Module

namespace Published2.LambdaLattice

open CommutingSquareLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  (L : CommutingSquareLattice 𝔄)

/-- The word `e (i + 1) * e (i + 2) * ⋯ * e j` in the Jones projections; it is `1` for `j ≤ i`. -/
def jonesWord (i j : ℕ) : 𝔄 := ((List.Ico (i + 1) (j + 1)).map L.e).prod

variable {L} {i j : ℕ}

/-- The word without letters is `1`. -/
@[simp]
theorem jonesWord_self : jonesWord L i i = 1 := by simp [jonesWord]

/-- A longer word ends with the next Jones projection. -/
theorem jonesWord_succ (hij : i ≤ j) : jonesWord L i (j + 1) = jonesWord L i j * L.e (j + 1) := by
  rw [jonesWord, jonesWord, List.Ico.succ_top (by omega), List.map_append, List.prod_append]
  simp

/-- A nonempty word begins with its first Jones projection. -/
theorem jonesWord_eq_e_mul (hij : i < j) :
    jonesWord L i j = L.e (i + 1) * jonesWord L (i + 1) j := by
  rw [jonesWord, jonesWord, List.Ico.eq_cons (by omega), List.map_cons, List.prod_cons]

/-- Consecutive words multiply to the longer word. -/
theorem jonesWord_mul_jonesWord {k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    jonesWord L i j * jonesWord L j k = jonesWord L i k := by
  rw [jonesWord, jonesWord, jonesWord, ← List.prod_append, ← List.map_append,
    List.Ico.append_consecutive (by omega) (by omega)]

/-- An element of `A k l` commutes with the words in Jones projections of index above `l`. -/
theorem jonesWord_comm {k l : ℕ} (hli : l ≤ i) {x : 𝔄} (hx : x ∈ L.alg k l) :
    Commute (jonesWord L i j) x := by
  refine (Commute.list_prod_right _ _ fun y hy => ?_).symm
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hy
  rw [List.Ico.mem] at hn
  exact (L.e_mul_comm_of_mem (by omega) hx).symm

/-- An element of `A k l` commutes with the words in Jones projections of index below `k`. -/
theorem jonesWord_comm' {k l : ℕ} (hjk : j + 1 ≤ k) {x : 𝔄} (hx : x ∈ L.alg k l) :
    Commute (jonesWord L i j) x := by
  refine (Commute.list_prod_right _ _ fun y hy => ?_).symm
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hy
  rw [List.Ico.mem] at hn
  exact (L.e_mul_comm_of_mem' (by omega) (by omega) hx).symm

/-- The word `e (i + 1) * ⋯ * e j` lies in `A k l` for `k ≤ i` and `j < l`. -/
theorem jonesWord_mem {k l : ℕ} (hk : k ≤ i) (hl : j + 1 ≤ l) : jonesWord L i j ∈ L.alg k l := by
  refine list_prod_mem fun x hx => ?_
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
  rw [List.Ico.mem] at hn
  exact L.e_mem_alg (by omega) (by omega)

/-- The first letter of a nonempty word is absorbed on the left. -/
theorem e_mul_jonesWord (hij : i ≤ j) :
    L.e (i + 1) * jonesWord L i (j + 1) = jonesWord L i (j + 1) := by
  rw [jonesWord_eq_e_mul (by omega), ← mul_assoc,
    (L.e_isStarProjection (i + 1) (by omega)).isIdempotentElem.eq]

/-- The last letter of a nonempty word is absorbed on the right. -/
theorem jonesWord_mul_e (hij : i ≤ j) :
    jonesWord L i (j + 1) * L.e (j + 1) = jonesWord L i (j + 1) := by
  rw [jonesWord_succ hij, mul_assoc, (L.e_isStarProjection (j + 1) (by omega)).isIdempotentElem.eq]

/-- The product of a nonempty word `u` and its adjoint: `u u* = λ ^ (j - i) e (i + 1)`. -/
theorem jonesWord_mul_star (hij : i ≤ j) : jonesWord L i (j + 1) * star (jonesWord L i (j + 1)) =
    ((L.modulus : ℂ)⁻¹ ^ 2) ^ (j - i) • L.e (i + 1) := by
  induction j, hij using Nat.le_induction with
  | base =>
    have h := L.e_isStarProjection (i + 1) (by omega)
    rw [jonesWord_succ le_rfl, jonesWord_self, one_mul, Nat.sub_self, pow_zero, one_smul,
      h.isSelfAdjoint.star_eq, h.isIdempotentElem.eq]
  | succ j hij ih =>
    have h1 := L.e_isStarProjection (j + 1 + 1) (by omega)
    have h2 := L.e_isStarProjection (j + 1) (by omega)
    calc jonesWord L i (j + 1 + 1) * star (jonesWord L i (j + 1 + 1))
        = jonesWord L i (j + 1) * (L.e (j + 1) * L.e (j + 1 + 1) * L.e (j + 1)) *
            star (jonesWord L i (j + 1)) := by
          have h3 : star (jonesWord L i (j + 1)) = L.e (j + 1) * star (jonesWord L i (j + 1)) := by
            conv_lhs => rw [← jonesWord_mul_e hij, star_mul, h2.isSelfAdjoint.star_eq]
          rw [jonesWord_succ (j := j + 1) (by omega), star_mul, h1.isSelfAdjoint.star_eq]
          conv_lhs => rw [← jonesWord_mul_e hij, star_mul, h2.isSelfAdjoint.star_eq]
          simp only [mul_assoc]
          rw [← mul_assoc (L.e (j + 1 + 1)) (L.e (j + 1 + 1)), h1.isIdempotentElem.eq]
      _ = _ := by
        rw [L.e_mul_e_succ_mul_e (j + 1) (by omega), mul_smul_comm, smul_mul_assoc,
          jonesWord_mul_e hij, ih, smul_smul, ← pow_succ', Nat.succ_sub hij]

/-- The product of the adjoint of a nonempty word `u` and `u`: `u* u = λ ^ (j - i) e (j + 1)`. -/
theorem star_jonesWord_mul (hij : i ≤ j) : star (jonesWord L i (j + 1)) * jonesWord L i (j + 1) =
    ((L.modulus : ℂ)⁻¹ ^ 2) ^ (j - i) • L.e (j + 1) := by
  induction j, hij using Nat.le_induction with
  | base =>
    have h := L.e_isStarProjection (i + 1) (by omega)
    rw [jonesWord_succ le_rfl, jonesWord_self, one_mul, Nat.sub_self, pow_zero, one_smul,
      h.isSelfAdjoint.star_eq, h.isIdempotentElem.eq]
  | succ j hij ih =>
    have h1 := L.e_isStarProjection (j + 1 + 1) (by omega)
    calc star (jonesWord L i (j + 1 + 1)) * jonesWord L i (j + 1 + 1)
        = L.e (j + 1 + 1) * (star (jonesWord L i (j + 1)) * jonesWord L i (j + 1)) *
            L.e (j + 1 + 1) := by
          rw [jonesWord_succ (j := j + 1) (by omega), star_mul, h1.isSelfAdjoint.star_eq]
          simp only [mul_assoc]
      _ = _ := by
        rw [ih, mul_smul_comm, smul_mul_assoc, L.e_succ_mul_e_mul_e_succ (j + 1) (by omega),
          smul_smul, ← pow_succ, Nat.succ_sub hij]

/-- The space `A i (j + 1) * e (i + 1)` has the dimension of `A (i + 1) (j + 1)`. -/
theorem finrank_alg_mul_first (hij : i + 1 ≤ j) :
    finrank ℂ ((L.alg i (j + 1)).toSubalgebra.toSubmodule.map
      (LinearMap.mulRight ℂ (L.e (i + 1)))) = finrank ℂ (L.alg (i + 1) (j + 1)) := by
  have := L.alg_finite i (j + 1)
  have key : ∀ k, i + 1 ≤ k → k ≤ j →
      finrank ℂ ((L.alg i (j + 1)).toSubalgebra.toSubmodule.map
        (LinearMap.mulRight ℂ (L.e (i + 1)))) =
      finrank ℂ ((L.alg i (j + 1)).toSubalgebra.toSubmodule.map
        (LinearMap.mulRight ℂ (L.e k))) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rfl
    | succ k hk ih =>
      intro hkj
      rw [ih (by omega)]
      exact le_antisymm
        (_root_.LambdaLattice.finrank_map_mulRight_le L.inv_modulus_sq_ne_zero
          (L.e_mem_alg hk (by omega)) (L.e_mul_e_succ_mul_e k (by omega)))
        (_root_.LambdaLattice.finrank_map_mulRight_le L.inv_modulus_sq_ne_zero
          (L.e_mem_alg (by omega) (by omega)) (L.e_succ_mul_e_mul_e_succ k (by omega)))
  rw [key j hij le_rfl, L.finrank_alg_mul_e i j hij, L.finrank_alg_succ i j (by omega)]

/-- The vertical pull-down: every element of `A i (j + 1) * e (i + 1)` is `a * e (i + 1)` for
some `a` in `A (i + 1) (j + 1)`. -/
theorem exists_mem_mul_first_eq (hij : i + 1 ≤ j) {x : 𝔄} (hx : x ∈ L.alg i (j + 1)) :
    ∃ a ∈ L.alg (i + 1) (j + 1), a * L.e (i + 1) = x * L.e (i + 1) := by
  have := L.alg_finite (i + 1) (j + 1)
  have := L.alg_finite i (j + 1)
  let M : Submodule ℂ 𝔄 :=
    (L.alg i (j + 1)).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (L.e (i + 1)))
  let f : L.alg (i + 1) (j + 1) →ₗ[ℂ] M :=
    ((LinearMap.mulRight ℂ (L.e (i + 1))).comp
      (L.alg (i + 1) (j + 1)).toSubalgebra.toSubmodule.subtype).codRestrict M fun a =>
        Submodule.mem_map_of_mem (f := LinearMap.mulRight ℂ (L.e (i + 1)))
          (L.alg_succ_le i (j + 1) a.2)
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun a ha =>
    Subtype.ext (L.eq_zero_of_mul_e_eq_zero' (by omega) a.2 (congrArg Subtype.val ha))
  have : FiniteDimensional ℂ M := Module.Finite.map _ _
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_alg_mul_first hij).symm).1 hf ⟨x * L.e (i + 1), Submodule.mem_map_of_mem
      (f := LinearMap.mulRight ℂ (L.e (i + 1))) hx⟩
  exact ⟨a.1, a.2, congrArg Subtype.val ha⟩

/-- The vertical expectation recovers an element of `A i (j + 1)` cut down by `e (i + 1)`. -/
theorem el_mul_first (hij : i + 1 ≤ j) {x : 𝔄} (hx : x ∈ L.alg i (j + 1)) :
    L.el i (j + 1) (x * L.e (i + 1)) * L.e (i + 1) =
      ((L.modulus : ℂ)⁻¹ ^ 2) • (x * L.e (i + 1)) := by
  obtain ⟨a, ha, h⟩ := exists_mem_mul_first_eq hij hx
  rw [← h, L.el_mul_left ha (L.e_mem_alg le_rfl (by omega)), L.el_e (by omega), mul_smul_comm,
    mul_one, smul_mul_assoc]

/-- Right multiplication by a nonempty word from `i + 1` on is injective on `A (i + 1) k`. -/
theorem eq_of_mul_jonesWord_eq (hij : i ≤ j) {k : ℕ} {y y' : 𝔄} (hy : y ∈ L.alg (i + 1) k)
    (hy' : y' ∈ L.alg (i + 1) k)
    (h : y * jonesWord L i (j + 1) = y' * jonesWord L i (j + 1)) : y = y' := by
  have h1 : (y - y') * jonesWord L i (j + 1) * star (jonesWord L i (j + 1)) = 0 := by
    rw [sub_mul, h, sub_self, zero_mul]
  rw [mul_assoc, jonesWord_mul_star hij, mul_smul_comm] at h1
  exact sub_eq_zero.1 (L.eq_zero_of_mul_e_eq_zero' (by omega) (sub_mem hy hy')
    ((smul_eq_zero.1 h1).resolve_left (pow_ne_zero _ L.inv_modulus_sq_ne_zero)))

/-- An element of `A i j` moves through the last letter of a word from `i + 1` to `j + 1`. -/
theorem jonesWord_mul_mul_star (hij : i ≤ j) {x : 𝔄} (hx : x ∈ L.alg i j) :
    jonesWord L i j * x * star (jonesWord L i (j + 1)) =
      jonesWord L i (j + 1) * x * star (jonesWord L i (j + 1)) := by
  have h := L.e_isStarProjection (j + 1) (by omega)
  have h1 : star (jonesWord L i (j + 1)) = L.e (j + 1) * star (jonesWord L i (j + 1)) := by
    conv_lhs => rw [← jonesWord_mul_e hij, star_mul, h.isSelfAdjoint.star_eq]
  conv_lhs => rw [h1, ← mul_assoc, mul_assoc _ x, ← L.e_mul_comm_of_mem le_rfl hx, ← mul_assoc,
    ← jonesWord_succ hij]

/-- The product `u x v*` of an element `x` of `A i j` and of the words `u = e (i + 1) ⋯ e j` and
`v = e (i + 1) ⋯ e (j + 1)` lies in `A i (j + 2)`. -/
theorem jonesWord_mul_mul_star_mem (x : L.alg i j) :
    jonesWord L i j * x * star (jonesWord L i (j + 1)) ∈ L.alg i (j + 2) :=
  mul_mem (mul_mem (jonesWord_mem le_rfl (by omega)) (L.alg_mono i j i (j + 2) le_rfl (by omega)
    x.2)) (star_mem (jonesWord_mem le_rfl le_rfl))

/-- The element of `A (i + 1) (j + 2)` along which `x` slides: the multiple by
`d ^ (2 (j - i) + 2)` of the vertical expectation of
`e (i + 1) ⋯ e j * x * e (j + 1) ⋯ e (i + 1)`. -/
noncomputable def slide (x : L.alg i j) : L.alg (i + 1) (j + 2) :=
  (L.modulus : ℂ) ^ (2 * (j - i) + 2) • L.condL i (j + 2)
    ⟨jonesWord L i j * x * star (jonesWord L i (j + 1)), jonesWord_mul_mul_star_mem x⟩

/-- The slide of `x`, cut down by the first letter. -/
theorem slide_mul_first (hij : i ≤ j) (x : L.alg i j) :
    ((L.modulus : ℂ)⁻¹ ^ 2) ^ (j - i) • ((slide x : 𝔄) * L.e (i + 1)) =
      jonesWord L i (j + 1) * x * star (jonesWord L i (j + 1)) := by
  have hd : (L.modulus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 L.modulus_pos.ne'
  have h := L.e_isStarProjection (i + 1) (by omega)
  have h1 : star (jonesWord L i (j + 1)) * L.e (i + 1) = star (jonesWord L i (j + 1)) := by
    conv_rhs => rw [← e_mul_jonesWord hij, star_mul, h.isSelfAdjoint.star_eq]
  have h2 := el_mul_first (L := L) (i := i) (j := j + 1) (by omega) (jonesWord_mul_mul_star_mem x)
  rw [mul_assoc _ (star _), h1] at h2
  have h3 : (slide x : 𝔄) = (L.modulus : ℂ) ^ (2 * (j - i) + 2) •
      L.el i (j + 2) (jonesWord L i j * x * star (jonesWord L i (j + 1))) := by
    rw [L.el_eq (jonesWord_mul_mul_star_mem x)]
    rfl
  rw [h3, smul_mul_assoc, h2, smul_smul, smul_smul, ← jonesWord_mul_mul_star hij x.2]
  conv_rhs => rw [← one_smul ℂ (jonesWord L i j * x * star (jonesWord L i (j + 1)))]
  congr 1
  rw [← pow_mul, inv_pow, inv_pow, pow_add]
  field_simp

/-- An element `y` of `A (i + 1) k` with `p y p = y p` for the projection `p = e (i + 1)` lies in
`A (i + 2) k`. -/
theorem mem_of_first_mul_mul_first {k : ℕ} (hik : i + 2 ≤ k) {y : 𝔄} (hy : y ∈ L.alg (i + 1) k)
    (h : L.e (i + 1) * y * L.e (i + 1) = y * L.e (i + 1)) : y ∈ L.alg (i + 2) k := by
  rw [L.e_mul_mul_e_eq' (by omega) hik hy] at h
  have h1 := L.eq_zero_of_mul_e_eq_zero' (i := i + 1) (by omega)
    (sub_mem (L.alg_succ_le _ _ (L.el_mem (i + 1) k y)) hy) (by rw [sub_mul, h, sub_self])
  rw [← sub_eq_zero.1 h1]
  exact L.el_mem (i + 1) k y

/-- The slide of an element of `A i j` lies in `A (i + 2) (j + 2)`. -/
theorem slide_mem (hij : i ≤ j) (x : L.alg i j) : (slide x : 𝔄) ∈ L.alg (i + 2) (j + 2) := by
  refine mem_of_first_mul_mul_first (by omega) (slide x).2
    (smul_right_injective 𝔄 (pow_ne_zero (j - i) L.inv_modulus_sq_ne_zero) ?_)
  dsimp only
  rw [mul_assoc, ← mul_smul_comm, slide_mul_first hij, ← mul_assoc, ← mul_assoc,
    e_mul_jonesWord hij]

/-- The slide of `x` satisfies `y u = u x` for the word `u = e (i + 1) ⋯ e (j + 1)`. -/
theorem slide_mul_jonesWord (hij : i ≤ j) (x : L.alg i j) :
    (slide x : 𝔄) * jonesWord L i (j + 1) = jonesWord L i (j + 1) * x := by
  refine smul_right_injective 𝔄 (pow_ne_zero (j - i) L.inv_modulus_sq_ne_zero) ?_
  dsimp only
  rw [← e_mul_jonesWord hij, ← mul_assoc, ← smul_mul_assoc, slide_mul_first hij, mul_assoc,
    star_jonesWord_mul hij, mul_smul_comm, mul_assoc, ← L.e_mul_comm_of_mem le_rfl x.2,
    ← mul_assoc, jonesWord_mul_e hij, e_mul_jonesWord hij]

/-- The slide is the only element of `A (i + 1) (j + 2)` with this property. -/
theorem slide_eq (hij : i ≤ j) {x : L.alg i j} {y : 𝔄} (hy : y ∈ L.alg (i + 1) (j + 2))
    (h : y * jonesWord L i (j + 1) = jonesWord L i (j + 1) * x) : (slide x : 𝔄) = y :=
  eq_of_mul_jonesWord_eq hij (slide x).2 hy ((slide_mul_jonesWord hij x).trans h.symm)

/-! ### The slide is an isomorphism of star-algebras -/

/-- The slide fixes the scalars. -/
theorem slide_algebraMap (hij : i ≤ j) (c : ℂ) :
    (slide (algebraMap ℂ (L.alg i j) c) : 𝔄) = algebraMap ℂ 𝔄 c :=
  slide_eq hij (algebraMap_mem _ c) (Algebra.commutes c _)

/-- The slide fixes the unit. -/
theorem slide_one (hij : i ≤ j) : (slide (1 : L.alg i j) : 𝔄) = 1 :=
  slide_eq hij (one_mem _) (by simp)

/-- The slide fixes zero. -/
theorem slide_zero (hij : i ≤ j) : (slide (0 : L.alg i j) : 𝔄) = 0 :=
  slide_eq hij (zero_mem _) (by simp)

/-- The slide is additive. -/
theorem slide_add (hij : i ≤ j) (x y : L.alg i j) :
    (slide (x + y) : 𝔄) = slide x + slide y :=
  slide_eq hij (add_mem (slide x).2 (slide y).2) (by
    rw [add_mul, slide_mul_jonesWord hij, slide_mul_jonesWord hij, ← mul_add]
    rfl)

/-- The slide is multiplicative. -/
theorem slide_mul (hij : i ≤ j) (x y : L.alg i j) :
    (slide (x * y) : 𝔄) = slide x * slide y :=
  slide_eq hij (mul_mem (slide x).2 (slide y).2) (by
    rw [mul_assoc, slide_mul_jonesWord hij, ← mul_assoc, slide_mul_jonesWord hij, mul_assoc]
    rfl)

/-- The slide preserves the involution. -/
theorem slide_star (hij : i ≤ j) (x : L.alg i j) : (slide (star x) : 𝔄) = star (slide x : 𝔄) := by
  have h := L.e_isStarProjection (i + 1) (by omega)
  have h1 := congrArg star (slide_mul_first hij x)
  have h2 := slide_mul_first hij (star x)
  rw [StarMemClass.coe_star] at h2
  have h3 : star (((L.modulus : ℂ)⁻¹ ^ 2) ^ (j - i)) = ((L.modulus : ℂ)⁻¹ ^ 2) ^ (j - i) := by
    simp
  rw [star_smul, star_mul, h.isSelfAdjoint.star_eq, star_mul, star_mul, star_star, ← mul_assoc,
    ← h2,
    L.e_mul_comm_of_mem' (by omega) le_rfl (star_mem (slide_mem hij x)), h3] at h1
  refine (sub_eq_zero.1 (L.eq_zero_of_mul_e_eq_zero' (i := i + 1) (j := j + 2) (by omega)
    (sub_mem (star_mem (slide x).2) (slide (star x)).2) ?_)).symm
  rw [sub_mul, smul_right_injective 𝔄 (pow_ne_zero (j - i) L.inv_modulus_sq_ne_zero) h1, sub_self]

/-- The slide is a bijection of `A i j` onto `A (i + 2) (j + 2)`. -/
theorem slide_bijective (hij : i ≤ j) : Function.Bijective
    fun x : L.alg i j => (⟨slide x, slide_mem hij x⟩ : L.alg (i + 2) (j + 2)) := by
  let f : L.alg i j →ₗ[ℂ] L.alg (i + 2) (j + 2) :=
    { toFun := fun x => ⟨slide x, slide_mem hij x⟩
      map_add' := fun x y => Subtype.ext (slide_add hij x y)
      map_smul' := fun c x => Subtype.ext (slide_eq hij
        (SMulMemClass.smul_mem c (slide x).2) (by
          show c • (slide x : 𝔄) * jonesWord L i (j + 1) = jonesWord L i (j + 1) * c • (x : 𝔄)
          rw [smul_mul_assoc, slide_mul_jonesWord hij, mul_smul_comm])) }
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx => Subtype.ext (by
    have h1 := slide_mul_jonesWord hij x
    rw [show (slide x : 𝔄) = 0 from congrArg Subtype.val hx, zero_mul] at h1
    have h2 := congrArg (star (jonesWord L i (j + 1)) * ·) h1
    rw [mul_zero, ← mul_assoc, star_jonesWord_mul hij, smul_mul_assoc,
      L.e_mul_comm_of_mem le_rfl x.2] at h2
    exact L.eq_zero_of_mul_e_eq_zero (i := i) (j := j + 1) (by omega) (L.alg_le_succ i j x.2)
      ((smul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ L.inv_modulus_sq_ne_zero)))
  have := L.alg_finite i j
  have := L.alg_finite (i + 2) (j + 2)
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) ?_).1 hinj⟩
  rw [L.finrank_alg_succ i j hij, L.finrank_alg_succ (i + 1) (j + 1) (by omega)]

end Published2.LambdaLattice
