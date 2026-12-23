import Canon.LambdaLattice.CommutingSquares
import Canon.Lemmas.LambdaLattice.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# First properties of λ-lattices of commuting squares

The expectations of a λ-lattice of commuting squares are unital and preserve the involution; an
element of `A i j` commutes with the Jones projections of index at least `j + 1` and at most
`i - 1`; right multiplication by `e j` or by `e i` is injective on `A i j`; the horizontal
expectations of the rows are restrictions of one another, and so are the vertical expectations
of the columns from the second row on; the involution is proper; the modulus is at least `1`.
Isomorphism is an equivalence relation which keeps the modulus and the standard condition.

For computations inside the union, `er i j` and `el i j` are the expectations as maps of the
whole algebra, zero outside their domains.
-/

open Module

/-- A linear map between complex star-modules that takes every `star x * x` to a self-adjoint
element preserves the involution. -/
theorem LinearMap.map_star_of_forall_star_map_star_mul_self {A B : Type*} [Ring A] [StarRing A]
    [Algebra ℂ A] [StarModule ℂ A] [AddCommGroup B] [Module ℂ B] [StarAddMonoid B]
    [StarModule ℂ B] (f : A →ₗ[ℂ] B) (h : ∀ x, star (f (star x * x)) = f (star x * x)) (x : A) :
    f (star x) = star (f x) := by
  have h0 := h x
  have h1 := h 1
  rw [star_one, one_mul] at h1
  have e1 : star (1 + x) * (1 + x) = 1 + x + star x + star x * x := by
    rw [star_add, star_one]; noncomm_ring
  have e2 : star (1 + Complex.I • x) * (1 + Complex.I • x)
      = 1 + Complex.I • x + (-Complex.I) • star x + star x * x := by
    rw [star_add, star_one, star_smul, Complex.star_def, Complex.conj_I, add_mul, mul_add,
      mul_add, one_mul, one_mul, mul_one, smul_mul_smul_comm]
    have : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [this, one_smul]
    abel
  have hA := h (1 + x)
  rw [e1, map_add, map_add, map_add, star_add, star_add, star_add, h0, h1] at hA
  have hB := h (1 + Complex.I • x)
  rw [e2, map_add, map_add, map_add, map_smul, map_smul, star_add, star_add, star_add, h0, h1,
    star_smul, star_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg] at hB
  have hA' : star (f x) + star (f (star x)) = f x + f (star x) := by
    linear_combination (norm := module) hA
  have hB' : (-Complex.I) • star (f x) + Complex.I • star (f (star x))
      = Complex.I • f x + (-Complex.I) • f (star x) := by
    linear_combination (norm := module) hB
  have hB'' : star (f (star x)) - star (f x) = f x - f (star x) := by
    have := congrArg (fun t => (-Complex.I) • t) hB'
    simp only [smul_add, smul_smul] at this
    have hI : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    have hI' : -Complex.I * -Complex.I = -1 := by rw [neg_mul_neg, Complex.I_mul_I]
    rw [hI, hI'] at this
    linear_combination (norm := module) this
  have h2 : (2 : ℂ) • f (star x) = (2 : ℂ) • star (f x) := by
    linear_combination (norm := module) hB'' - hA'
  exact smul_right_injective B (two_ne_zero : (2 : ℂ) ≠ 0) h2

namespace CommutingSquareLattice

variable {𝔄 𝔅 ℭ : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  [Ring ℭ] [StarRing ℭ] [Algebra ℂ ℭ] [StarModule ℂ ℭ]
  (L : CommutingSquareLattice 𝔄)

/-- The parameter `λ = d⁻²` is a nonzero complex number. -/
theorem inv_modulus_sq_ne_zero : ((L.modulus : ℂ)⁻¹ ^ 2) ≠ 0 :=
  pow_ne_zero 2 (inv_ne_zero (Complex.ofReal_ne_zero.2 L.modulus_pos.ne'))

/-- `A i j` lies in `A i (j + 1)`. -/
theorem alg_le_succ (i j : ℕ) : L.alg i j ≤ L.alg i (j + 1) :=
  L.alg_mono i j i (j + 1) le_rfl (Nat.le_succ j)

/-- `A (i + 1) j` lies in `A i j`. -/
theorem alg_succ_le (i j : ℕ) : L.alg (i + 1) j ≤ L.alg i j :=
  L.alg_mono (i + 1) j i j (Nat.le_succ i) le_rfl

/-- The Jones projection `e j` lies in `A i k` for `i < j < k`. -/
theorem e_mem_alg {i j k : ℕ} (hij : i + 1 ≤ j) (hjk : j + 1 ≤ k) : L.e j ∈ L.alg i k :=
  L.alg_mono (j - 1) (j + 1) i k (by omega) hjk (L.e_mem j (by omega))

/-- An element of `A i j` with `j ≤ i` is a scalar, so it commutes with everything. -/
theorem mul_comm_of_mem_of_le {i j : ℕ} (hji : j ≤ i) {x : 𝔄} (hx : x ∈ L.alg i j) (y : 𝔄) :
    x * y = y * x := by
  rw [L.alg_eq_bot i j hji, StarSubalgebra.mem_bot] at hx
  obtain ⟨c, rfl⟩ := hx
  exact Algebra.commutes c y

/-! ### The expectations as maps of the union -/

open Classical in
/-- The horizontal expectation as a map of the union: `condR i j` on `A i (j + 1)`, zero
elsewhere. -/
noncomputable def er (i j : ℕ) (x : 𝔄) : 𝔄 :=
  if h : x ∈ L.alg i (j + 1) then (L.condR i j ⟨x, h⟩ : 𝔄) else 0

open Classical in
/-- The vertical expectation as a map of the union: `condL i j` on `A i j`, zero elsewhere. -/
noncomputable def el (i j : ℕ) (x : 𝔄) : 𝔄 :=
  if h : x ∈ L.alg i j then (L.condL i j ⟨x, h⟩ : 𝔄) else 0

/-- On `L.alg i (j + 1)` the map `L.er i j` is the conditional expectation `L.condR i j`. -/
theorem er_eq {i j : ℕ} {x : 𝔄} (hx : x ∈ L.alg i (j + 1)) :
    L.er i j x = L.condR i j ⟨x, hx⟩ := dif_pos hx

/-- On `L.alg i j` the map `L.el i j` is the conditional expectation `L.condL i j`. -/
theorem el_eq {i j : ℕ} {x : 𝔄} (hx : x ∈ L.alg i j) : L.el i j x = L.condL i j ⟨x, hx⟩ :=
  dif_pos hx

/-- At an element of the subalgebra `L.alg i (j + 1)`, the map `L.er i j` takes the value of
`L.condR i j`. -/
theorem er_coe (i j : ℕ) (x : L.alg i (j + 1)) : L.er i j x = L.condR i j x := L.er_eq x.2

/-- At an element of the subalgebra `L.alg i j`, the map `L.el i j` takes the value of `L.condL i
j`. -/
theorem el_coe (i j : ℕ) (x : L.alg i j) : L.el i j x = L.condL i j x := L.el_eq x.2

/-- The values of `L.er i j` lie in `L.alg i j`. -/
theorem er_mem (i j : ℕ) (x : 𝔄) : L.er i j x ∈ L.alg i j := by
  unfold er
  split_ifs
  exacts [Subtype.mem _, zero_mem _]

/-- The values of `L.el i j` lie in `L.alg (i + 1) j`. -/
theorem el_mem (i j : ℕ) (x : 𝔄) : L.el i j x ∈ L.alg (i + 1) j := by
  unfold el
  split_ifs
  exacts [Subtype.mem _, zero_mem _]

/-- The horizontal expectation fixes `A i j`. -/
theorem er_of_mem {i j : ℕ} {x : 𝔄} (hx : x ∈ L.alg i j) : L.er i j x = x := by
  rw [L.er_eq (L.alg_le_succ i j hx)]
  exact L.condR_of_mem i j _ hx

/-- The vertical expectation fixes `A (i + 1) j`. -/
theorem el_of_mem {i j : ℕ} {x : 𝔄} (hx : x ∈ L.alg (i + 1) j) : L.el i j x = x := by
  rw [L.el_eq (L.alg_succ_le i j hx)]
  exact L.condL_of_mem i j _ hx

/-- `L.er i j` fixes the unit. -/
theorem er_one (i j : ℕ) : L.er i j 1 = 1 := L.er_of_mem (one_mem _)

/-- `L.er i j` sends zero to zero. -/
theorem er_zero (i j : ℕ) : L.er i j 0 = 0 := L.er_of_mem (zero_mem _)

/-- `L.el i j` sends zero to zero. -/
theorem el_zero (i j : ℕ) : L.el i j 0 = 0 := L.el_of_mem (zero_mem _)

/-- `L.er i j` is additive on `L.alg i (j + 1)`. -/
theorem er_add {i j : ℕ} {x y : 𝔄} (hx : x ∈ L.alg i (j + 1)) (hy : y ∈ L.alg i (j + 1)) :
    L.er i j (x + y) = L.er i j x + L.er i j y := by
  rw [L.er_eq hx, L.er_eq hy, L.er_eq (add_mem hx hy)]
  exact congrArg Subtype.val (map_add (L.condR i j) ⟨x, hx⟩ ⟨y, hy⟩)

/-- `L.el i j` is additive on `L.alg i j`. -/
theorem el_add {i j : ℕ} {x y : 𝔄} (hx : x ∈ L.alg i j) (hy : y ∈ L.alg i j) :
    L.el i j (x + y) = L.el i j x + L.el i j y := by
  rw [L.el_eq hx, L.el_eq hy, L.el_eq (add_mem hx hy)]
  exact congrArg Subtype.val (map_add (L.condL i j) ⟨x, hx⟩ ⟨y, hy⟩)

/-- `L.er i j` commutes with scalar multiplication on `L.alg i (j + 1)`. -/
theorem er_smul {i j : ℕ} (c : ℂ) {x : 𝔄} (hx : x ∈ L.alg i (j + 1)) :
    L.er i j (c • x) = c • L.er i j x := by
  rw [L.er_eq hx, L.er_eq (SMulMemClass.smul_mem c hx)]
  exact congrArg Subtype.val (map_smul (L.condR i j) c ⟨x, hx⟩)

/-- `L.el i j` commutes with scalar multiplication on `L.alg i j`. -/
theorem el_smul {i j : ℕ} (c : ℂ) {x : 𝔄} (hx : x ∈ L.alg i j) :
    L.el i j (c • x) = c • L.el i j x := by
  rw [L.el_eq hx, L.el_eq (SMulMemClass.smul_mem c hx)]
  exact congrArg Subtype.val (map_smul (L.condL i j) c ⟨x, hx⟩)

/-- `L.er i j` commutes with subtraction on `L.alg i (j + 1)`. -/
theorem er_sub {i j : ℕ} {x y : 𝔄} (hx : x ∈ L.alg i (j + 1)) (hy : y ∈ L.alg i (j + 1)) :
    L.er i j (x - y) = L.er i j x - L.er i j y := by
  rw [L.er_eq hx, L.er_eq hy, L.er_eq (sub_mem hx hy)]
  exact congrArg Subtype.val (map_sub (L.condR i j) ⟨x, hx⟩ ⟨y, hy⟩)

/-- The horizontal expectation is a map of bimodules over `A i j`. -/
theorem er_mul_mul {i j : ℕ} {a b x : 𝔄} (ha : a ∈ L.alg i j) (hb : b ∈ L.alg i j)
    (hx : x ∈ L.alg i (j + 1)) : L.er i j (a * x * b) = a * L.er i j x * b := by
  have h : a * x * b ∈ L.alg i (j + 1) :=
    mul_mem (mul_mem (L.alg_le_succ i j ha) hx) (L.alg_le_succ i j hb)
  rw [L.er_eq hx, L.er_eq h]
  exact L.condR_mul_mul i j ⟨a, ha⟩ ⟨b, hb⟩ ⟨x, hx⟩ ⟨a * x * b, h⟩ rfl

/-- The vertical expectation is a map of bimodules over `A (i + 1) j`. -/
theorem el_mul_mul {i j : ℕ} {a b x : 𝔄} (ha : a ∈ L.alg (i + 1) j) (hb : b ∈ L.alg (i + 1) j)
    (hx : x ∈ L.alg i j) : L.el i j (a * x * b) = a * L.el i j x * b := by
  have h : a * x * b ∈ L.alg i j :=
    mul_mem (mul_mem (L.alg_succ_le i j ha) hx) (L.alg_succ_le i j hb)
  rw [L.el_eq hx, L.el_eq h]
  exact L.condL_mul_mul i j ⟨a, ha⟩ ⟨b, hb⟩ ⟨x, hx⟩ ⟨a * x * b, h⟩ rfl

/-- `L.er i j` is linear for left multiplication by `L.alg i j`. -/
theorem er_mul_left {i j : ℕ} {a x : 𝔄} (ha : a ∈ L.alg i j) (hx : x ∈ L.alg i (j + 1)) :
    L.er i j (a * x) = a * L.er i j x := by
  have := L.er_mul_mul ha (one_mem _) hx
  rwa [mul_one, mul_one] at this

/-- `L.er i j` is linear for right multiplication by `L.alg i j`. -/
theorem er_mul_right {i j : ℕ} {x b : 𝔄} (hx : x ∈ L.alg i (j + 1)) (hb : b ∈ L.alg i j) :
    L.er i j (x * b) = L.er i j x * b := by
  have := L.er_mul_mul (one_mem _) hb hx
  rwa [one_mul, one_mul] at this

/-- `L.el i j` is linear for left multiplication by `L.alg (i + 1) j`. -/
theorem el_mul_left {i j : ℕ} {a x : 𝔄} (ha : a ∈ L.alg (i + 1) j) (hx : x ∈ L.alg i j) :
    L.el i j (a * x) = a * L.el i j x := by
  have := L.el_mul_mul ha (one_mem _) hx
  rwa [mul_one, mul_one] at this

/-- `L.el i j` is linear for right multiplication by `L.alg (i + 1) j`. -/
theorem el_mul_right {i j : ℕ} {x b : 𝔄} (hx : x ∈ L.alg i j) (hb : b ∈ L.alg (i + 1) j) :
    L.el i j (x * b) = L.el i j x * b := by
  have := L.el_mul_mul (one_mem _) hb hx
  rwa [one_mul, one_mul] at this

/-- The horizontal expectation takes `star x * x` to an element `star y * y`. -/
theorem exists_er_star_mul_self {i j : ℕ} {x : 𝔄} (hx : x ∈ L.alg i (j + 1)) :
    ∃ y ∈ L.alg i j, L.er i j (star x * x) = star y * y := by
  obtain ⟨y, hy⟩ := L.condR_nonneg i j ⟨x, hx⟩
  refine ⟨y, y.2, ?_⟩
  rw [L.er_eq (mul_mem (star_mem hx) hx)]
  exact congrArg Subtype.val hy

/-- The vertical expectation takes `star x * x` to an element `star y * y`. -/
theorem exists_el_star_mul_self {i j : ℕ} {x : 𝔄} (hx : x ∈ L.alg i j) :
    ∃ y ∈ L.alg (i + 1) j, L.el i j (star x * x) = star y * y := by
  obtain ⟨y, hy⟩ := L.condL_nonneg i j ⟨x, hx⟩
  refine ⟨y, y.2, ?_⟩
  rw [L.el_eq (mul_mem (star_mem hx) hx)]
  exact congrArg Subtype.val hy

/-- The horizontal expectation is faithful. -/
theorem eq_zero_of_er_star_mul_self {i j : ℕ} {x : 𝔄} (hx : x ∈ L.alg i (j + 1))
    (h : L.er i j (star x * x) = 0) : x = 0 := by
  rw [L.er_eq (mul_mem (star_mem hx) hx)] at h
  exact congrArg Subtype.val (L.condR_faithful i j ⟨x, hx⟩ (Subtype.ext h))

/-- The vertical expectation is faithful. -/
theorem eq_zero_of_el_star_mul_self {i j : ℕ} {x : 𝔄} (hx : x ∈ L.alg i j)
    (h : L.el i j (star x * x) = 0) : x = 0 := by
  rw [L.el_eq (mul_mem (star_mem hx) hx)] at h
  exact congrArg Subtype.val (L.condL_faithful i j ⟨x, hx⟩ (Subtype.ext h))

/-- The horizontal expectations preserve the involution. -/
theorem condR_star (i j : ℕ) (x : L.alg i (j + 1)) : L.condR i j (star x) = star (L.condR i j x) :=
  (L.condR i j).map_star_of_forall_star_map_star_mul_self (fun x => by
    obtain ⟨y, hy⟩ := L.condR_nonneg i j x
    rw [hy, star_mul, star_star]) x

/-- The vertical expectations preserve the involution. -/
theorem condL_star (i j : ℕ) (x : L.alg i j) : L.condL i j (star x) = star (L.condL i j x) :=
  (L.condL i j).map_star_of_forall_star_map_star_mul_self (fun x => by
    obtain ⟨y, hy⟩ := L.condL_nonneg i j x
    rw [hy, star_mul, star_star]) x

/-- The commuting square relations. -/
theorem el_er {i j : ℕ} (hij : i + 1 ≤ j) {x : 𝔄} (hx : x ∈ L.alg i (j + 1)) :
    L.el i j (L.er i j x) = L.er (i + 1) j (L.el i (j + 1) x) := by
  rw [L.er_eq hx, L.el_coe, L.el_eq hx, L.er_coe]
  exact congrArg Subtype.val (L.condL_condR i j hij ⟨x, hx⟩)

/-- `e (j + 1)` implements the horizontal expectation of `A i (j + 1)` onto `A i j`. -/
theorem e_mul_mul_e_eq {i j : ℕ} (hij : i ≤ j) {x : 𝔄} (hx : x ∈ L.alg i (j + 1)) :
    L.e (j + 1) * x * L.e (j + 1) = L.er i j x * L.e (j + 1) := by
  rw [L.er_eq hx]
  exact L.e_mul_mul_e i j hij ⟨x, hx⟩

/-- `e i` implements the vertical expectation of `A i j` onto `A (i + 1) j`. -/
theorem e_mul_mul_e_eq' {i j : ℕ} (hi : 1 ≤ i) (hij : i + 1 ≤ j) {x : 𝔄} (hx : x ∈ L.alg i j) :
    L.e i * x * L.e i = L.el i j x * L.e i := by
  rw [L.el_eq hx]
  exact L.e_mul_mul_e' i j hi hij ⟨x, hx⟩

/-- The horizontal expectation of `e j` in `A i j` is `d⁻²`. -/
theorem er_e {i j : ℕ} (hij : i + 1 ≤ j) : L.er i j (L.e j) = ((L.modulus : ℂ)⁻¹ ^ 2) • 1 := by
  have h : L.e j ∈ L.alg i (j + 1) := L.e_mem_alg hij le_rfl
  rw [L.er_eq h]
  exact L.condR_e i j hij ⟨_, h⟩ rfl

/-- The vertical expectation of `e (i + 1)` in `A (i + 1) j` is `d⁻²`. -/
theorem el_e {i j : ℕ} (hij : i + 2 ≤ j) :
    L.el i j (L.e (i + 1)) = ((L.modulus : ℂ)⁻¹ ^ 2) • 1 := by
  have h : L.e (i + 1) ∈ L.alg i j := L.e_mem_alg le_rfl hij
  rw [L.el_eq h]
  exact L.condL_e i j hij ⟨_, h⟩ rfl

/-! ### The Jones projections -/

/-- The Jones projections do not vanish. -/
theorem e_ne_zero {j : ℕ} (hj : 1 ≤ j) : L.e j ≠ 0 := fun h => by
  have h1 := L.er_e (i := j - 1) (j := j) (by omega)
  rw [h, L.er_zero] at h1
  have := L.nontrivial
  exact (smul_ne_zero L.inv_modulus_sq_ne_zero (one_ne_zero : (1 : 𝔄) ≠ 0)) h1.symm

/-- An element of `A i j` commutes with the Jones projections `e k` for `j + 1 ≤ k`. -/
theorem e_mul_comm_of_mem {i j k : ℕ} (hjk : j + 1 ≤ k) {x : 𝔄} (hx : x ∈ L.alg i j) :
    L.e k * x = x * L.e k := by
  rcases Nat.lt_or_ge i k with hik | hki
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have key : ∀ y ∈ L.alg i j, L.e (m + 1) * y * L.e (m + 1) = y * L.e (m + 1) := fun y hy => by
      rw [L.e_mul_mul_e_eq (by omega) (L.alg_mono i j i (m + 1) le_rfl (by omega) hy),
        L.er_of_mem (L.alg_mono i j i m le_rfl (by omega) hy)]
    exact LambdaLattice.mul_comm_of_mul_mul_eq (L.e_isStarProjection (m + 1) (by omega)).isSelfAdjoint
      (key x hx) (key _ (star_mem hx))
  · exact (L.mul_comm_of_mem_of_le (by omega) hx _).symm

/-- An element of `A i j` commutes with the Jones projections `e l` for `1 ≤ l` and
`l + 1 ≤ i`. -/
theorem e_mul_comm_of_mem' {i j l : ℕ} (hl : 1 ≤ l) (hli : l + 1 ≤ i) {x : 𝔄}
    (hx : x ∈ L.alg i j) : L.e l * x = x * L.e l := by
  rcases Nat.lt_or_ge l j with hlj | hjl
  · have key : ∀ y ∈ L.alg i j, L.e l * y * L.e l = y * L.e l := fun y hy => by
      rw [L.e_mul_mul_e_eq' hl hlj (L.alg_mono i j l j (by omega) le_rfl hy),
        L.el_of_mem (L.alg_mono i j (l + 1) j hli le_rfl hy)]
    exact LambdaLattice.mul_comm_of_mul_mul_eq (L.e_isStarProjection l hl).isSelfAdjoint
      (key x hx) (key _ (star_mem hx))
  · exact (L.mul_comm_of_mem_of_le (by omega) hx _).symm

/-- A scalar multiple of a nonzero element vanishes only if the scalar does. -/
theorem eq_zero_of_mem_of_le_of_mul_eq_zero {i j : ℕ} (hji : j ≤ i) {x y : 𝔄}
    (hx : x ∈ L.alg i j) (hy : y ≠ 0) (h : x * y = 0) : x = 0 := by
  rw [L.alg_eq_bot i j hji, StarSubalgebra.mem_bot] at hx
  obtain ⟨c, rfl⟩ := hx
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
  rcases smul_eq_zero.1 h with h | h
  · rw [h, map_zero]
  · exact absurd h hy

/-- Right multiplication by `e j` is injective on `A i j`. -/
theorem eq_zero_of_mul_e_eq_zero {i j : ℕ} (hj : 1 ≤ j) {x : 𝔄} (hx : x ∈ L.alg i j)
    (h : x * L.e j = 0) : x = 0 := by
  rcases Nat.lt_or_ge i j with hij | hji
  · have h1 := L.er_mul_left hx (L.e_mem_alg (i := i) (j := j) hij le_rfl)
    rw [h, L.er_zero, L.er_e hij, mul_smul_comm, mul_one] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left L.inv_modulus_sq_ne_zero
  · exact L.eq_zero_of_mem_of_le_of_mul_eq_zero hji hx (L.e_ne_zero hj) h

/-- Right multiplication by `e i` is injective on `A i j`. -/
theorem eq_zero_of_mul_e_eq_zero' {i j : ℕ} (hi : 1 ≤ i) {x : 𝔄} (hx : x ∈ L.alg i j)
    (h : x * L.e i = 0) : x = 0 := by
  rcases Nat.lt_or_ge i j with hij | hji
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have h1 := L.el_mul_left hx (L.e_mem_alg (i := m) (j := m + 1) (k := j) le_rfl (by omega))
    rw [h, L.el_zero, L.el_e (by omega), mul_smul_comm, mul_one] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left L.inv_modulus_sq_ne_zero
  · exact L.eq_zero_of_mem_of_le_of_mul_eq_zero hji hx (L.e_ne_zero hi) h

/-- The horizontal expectations of the rows are restrictions of one another: on `A k (j + 1)`
the expectation of the row `i ≤ k` is that of the row `k`. -/
theorem er_eq_er {i k j : ℕ} (hik : i ≤ k) (hkj : k ≤ j) {x : 𝔄} (hx : x ∈ L.alg k (j + 1)) :
    L.er i j x = L.er k j x := by
  have hx' : x ∈ L.alg i (j + 1) := L.alg_mono k (j + 1) i (j + 1) hik le_rfl hx
  have h1 := L.e_mul_mul_e_eq (hik.trans hkj) hx'
  rw [L.e_mul_mul_e_eq hkj hx] at h1
  have h2 : (L.er k j x - L.er i j x) * L.e (j + 1) = 0 := by rw [sub_mul, h1, sub_self]
  have h3 := L.eq_zero_of_mul_e_eq_zero (i := i) (j := j + 1) (by omega)
    (L.alg_le_succ i j (sub_mem (L.alg_mono k j i j hik le_rfl (L.er_mem k j x))
      (L.er_mem i j x))) h2
  exact (sub_eq_zero.1 h3).symm

/-- The commuting square condition in its usual form: the horizontal expectation of the row `i`
carries `A k (j + 1)` into `A k j`, for `i ≤ k ≤ j`. -/
theorem er_mem_of_mem {i k j : ℕ} (hik : i ≤ k) (hkj : k ≤ j) {x : 𝔄}
    (hx : x ∈ L.alg k (j + 1)) : L.er i j x ∈ L.alg k j := by
  rw [L.er_eq_er hik hkj hx]
  exact L.er_mem k j x

/-- The vertical expectations of the columns are restrictions of one another from the second
row on: on `A i j` the expectation of the column `l ≥ j` is that of the column `j`. -/
theorem el_eq_el {i j l : ℕ} (hi : 1 ≤ i) (hij : i + 1 ≤ j) (hjl : j ≤ l) {x : 𝔄}
    (hx : x ∈ L.alg i j) : L.el i l x = L.el i j x := by
  have hx' : x ∈ L.alg i l := L.alg_mono i j i l le_rfl hjl hx
  have h1 := L.e_mul_mul_e_eq' hi (hij.trans hjl) hx'
  rw [L.e_mul_mul_e_eq' hi hij hx] at h1
  have h2 : (L.el i j x - L.el i l x) * L.e i = 0 := by rw [sub_mul, h1, sub_self]
  have h3 := L.eq_zero_of_mul_e_eq_zero' (i := i) (j := l) hi
    (L.alg_succ_le i l (sub_mem (L.alg_mono (i + 1) j (i + 1) l le_rfl hjl (L.el_mem i j x))
      (L.el_mem i l x))) h2
  exact (sub_eq_zero.1 h3).symm

/-! ### The involution is proper -/

/-- The involution is proper: `star x * x = 0` only for `x = 0`. So each `A i j` is a
finite-dimensional C*-algebra. -/
theorem star_mul_self_eq_zero_iff (L : CommutingSquareLattice 𝔄) {x : 𝔄} :
    star x * x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, mul_zero]⟩
  obtain ⟨n, hn⟩ := L.exists_mem_alg x
  refine L.eq_zero_of_er_star_mul_self (L.alg_le_succ 0 n hn) ?_
  rw [h, L.er_zero]

/-! ### The modulus -/

/-- A scalar `c` such that `c • 1` is of the form `star z * z` with `z` a scalar is a
nonnegative real number. -/
theorem exists_eq_ofReal_of_smul_one_eq [Nontrivial 𝔄] {c : ℂ} {z : 𝔄}
    (hz : z ∈ (⊥ : StarSubalgebra ℂ 𝔄)) (h : c • (1 : 𝔄) = star z * z) :
    ∃ r : ℝ, 0 ≤ r ∧ c = r := by
  rw [StarSubalgebra.mem_bot] at hz
  obtain ⟨w, rfl⟩ := hz
  rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, smul_mul_smul_comm, one_mul] at h
  have h' : c = star w * w := by
    have := sub_eq_zero.2 h
    rw [← sub_smul] at this
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right one_ne_zero)
  refine ⟨Complex.normSq w, Complex.normSq_nonneg w, ?_⟩
  rw [h', Complex.star_def, Complex.normSq_eq_conj_mul_self]

/-- The parameter `λ = d⁻²` is at most `1`: the modulus is at least `1`. -/
theorem one_le_modulus : 1 ≤ L.modulus := by
  -- the expectation of `1 - e 1` onto `A 0 1` and then onto `A 0 0 = ℂ` is `1 - d⁻²`
  have he : L.e 1 ∈ L.alg 0 2 := L.e_mem 1 le_rfl
  have hp := L.e_isStarProjection 1 le_rfl
  have hx : 1 - L.e 1 ∈ L.alg 0 2 := sub_mem (one_mem _) he
  obtain ⟨y, hy, hy'⟩ := L.exists_er_star_mul_self (i := 0) (j := 1) hx
  have h1 : star (1 - L.e 1) * (1 - L.e 1) = 1 - L.e 1 := by
    rw [star_sub, star_one, hp.isSelfAdjoint.star_eq, mul_sub, mul_one, sub_mul, one_mul,
      hp.isIdempotentElem.eq, sub_self, sub_zero]
  rw [h1, L.er_sub (one_mem _) he, L.er_one, L.er_e le_rfl] at hy'
  obtain ⟨z, hz, hz'⟩ := L.exists_er_star_mul_self (i := 0) (j := 0) hy
  rw [← hy', L.er_sub (one_mem _) (SMulMemClass.smul_mem _ (one_mem _)), L.er_one,
    L.er_smul _ (one_mem _), L.er_one] at hz'
  rw [L.alg_eq_bot 0 0 le_rfl] at hz
  have h2 : (1 - (L.modulus : ℂ)⁻¹ ^ 2) • (1 : 𝔄) = star z * z := by rw [sub_smul, one_smul, hz']
  have := L.nontrivial
  obtain ⟨r, hr, hr'⟩ := exists_eq_ofReal_of_smul_one_eq hz h2
  have h3 : (1 : ℝ) - L.modulus⁻¹ ^ 2 = r := by
    apply Complex.ofReal_injective
    rw [← hr']
    push_cast
    ring
  have h4 : L.modulus⁻¹ ^ 2 ≤ 1 := by linarith
  have h5 : 0 < L.modulus⁻¹ := inv_pos.2 L.modulus_pos
  have h6 : L.modulus⁻¹ ≤ 1 := by nlinarith
  exact (inv_le_one₀ L.modulus_pos).1 h6

/-- The modulus is determined by the parameter `λ = d⁻²`. -/
theorem modulus_eq_of_inv_sq_eq (L' : CommutingSquareLattice 𝔅)
    (h : (L.modulus : ℂ)⁻¹ ^ 2 = (L'.modulus : ℂ)⁻¹ ^ 2) : L.modulus = L'.modulus := by
  have h' : (L.modulus⁻¹) ^ 2 = (L'.modulus⁻¹) ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    exact h
  exact inv_injective ((sq_eq_sq₀ (inv_nonneg.2 L.modulus_pos.le)
    (inv_nonneg.2 L'.modulus_pos.le)).1 h')

/-! ### Isomorphism -/

/-- Isomorphism in terms of the expectations as maps of the unions. -/
theorem isomorphic_iff {L : CommutingSquareLattice 𝔄} {L' : CommutingSquareLattice 𝔅} :
    L.Isomorphic L' ↔ ∃ φ : 𝔄 ≃⋆ₐ[ℂ] 𝔅, (∀ i j x, x ∈ L.alg i j ↔ φ x ∈ L'.alg i j) ∧
      (∀ j, φ (L.e j) = L'.e j) ∧
      (∀ i j x, x ∈ L.alg i (j + 1) → φ (L.er i j x) = L'.er i j (φ x)) ∧
      ∀ i j x, x ∈ L.alg i j → φ (L.el i j x) = L'.el i j (φ x) := by
  constructor
  · rintro ⟨φ, h₁, h₂, h₃, h₄⟩
    refine ⟨φ, h₁, h₂, fun i j x hx => ?_, fun i j x hx => ?_⟩
    · rw [L.er_eq hx, L'.er_eq ((h₁ i (j + 1) x).1 hx)]
      exact h₃ i j ⟨x, hx⟩ ⟨φ x, (h₁ i (j + 1) x).1 hx⟩ rfl
    · rw [L.el_eq hx, L'.el_eq ((h₁ i j x).1 hx)]
      exact h₄ i j ⟨x, hx⟩ ⟨φ x, (h₁ i j x).1 hx⟩ rfl
  · rintro ⟨φ, h₁, h₂, h₃, h₄⟩
    refine ⟨φ, h₁, h₂, fun i j x y h => ?_, fun i j x y h => ?_⟩
    · rw [← L.er_coe, ← L'.er_coe, ← h]
      exact h₃ i j x x.2
    · rw [← L.el_coe, ← L'.el_coe, ← h]
      exact h₄ i j x x.2

/-- Every λ-lattice of commuting squares is isomorphic to itself. -/
theorem Isomorphic.refl (L : CommutingSquareLattice 𝔄) : L.Isomorphic L :=
  isomorphic_iff.2 ⟨StarAlgEquiv.refl ℂ 𝔄, fun _ _ _ => Iff.rfl, fun _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- Isomorphism of λ-lattices of commuting squares is symmetric. -/
theorem Isomorphic.symm {L : CommutingSquareLattice 𝔄} {L' : CommutingSquareLattice 𝔅}
    (h : L.Isomorphic L') : L'.Isomorphic L := by
  obtain ⟨φ, h₁, h₂, h₃, h₄⟩ := isomorphic_iff.1 h
  refine isomorphic_iff.2 ⟨φ.symm, fun i j x => ?_, fun j => ?_, fun i j x hx => ?_,
    fun i j x hx => ?_⟩
  · rw [h₁ i j (φ.symm x), φ.apply_symm_apply]
  · rw [← h₂ j, φ.symm_apply_apply]
  · have hx' : φ.symm x ∈ L.alg i (j + 1) := by rwa [h₁, φ.apply_symm_apply]
    have h := h₃ i j _ hx'
    rw [φ.apply_symm_apply] at h
    rw [← h, φ.symm_apply_apply]
  · have hx' : φ.symm x ∈ L.alg i j := by rwa [h₁, φ.apply_symm_apply]
    have h := h₄ i j _ hx'
    rw [φ.apply_symm_apply] at h
    rw [← h, φ.symm_apply_apply]

/-- Isomorphism of λ-lattices of commuting squares is transitive. -/
theorem Isomorphic.trans {L : CommutingSquareLattice 𝔄} {L' : CommutingSquareLattice 𝔅}
    {L'' : CommutingSquareLattice ℭ} (h : L.Isomorphic L') (h' : L'.Isomorphic L'') :
    L.Isomorphic L'' := by
  obtain ⟨φ, h₁, h₂, h₃, h₄⟩ := isomorphic_iff.1 h
  obtain ⟨ψ, h₁', h₂', h₃', h₄'⟩ := isomorphic_iff.1 h'
  refine isomorphic_iff.2 ⟨φ.trans ψ, fun i j x => ?_, fun j => ?_, fun i j x hx => ?_,
    fun i j x hx => ?_⟩
  · rw [h₁ i j x, h₁' i j (φ x)]
    rfl
  · rw [StarAlgEquiv.trans_apply, h₂ j, h₂' j]
  · rw [StarAlgEquiv.trans_apply, StarAlgEquiv.trans_apply, h₃ i j x hx,
      h₃' i j _ ((h₁ i (j + 1) x).1 hx)]
  · rw [StarAlgEquiv.trans_apply, StarAlgEquiv.trans_apply, h₄ i j x hx,
      h₄' i j _ ((h₁ i j x).1 hx)]

/-- Isomorphic λ-lattices of commuting squares have the same modulus. -/
theorem Isomorphic.modulus_eq {L : CommutingSquareLattice 𝔄} {L' : CommutingSquareLattice 𝔅}
    (h : L.Isomorphic L') : L.modulus = L'.modulus := by
  obtain ⟨φ, -, h₂, h₃, -⟩ := isomorphic_iff.1 h
  refine L.modulus_eq_of_inv_sq_eq L' ?_
  have h1 := h₃ 0 1 (L.e 1) (L.e_mem 1 le_rfl)
  rw [h₂ 1, L.er_e le_rfl, L'.er_e le_rfl, map_smul, map_one] at h1
  have := L'.nontrivial
  have h2 := sub_eq_zero.2 h1
  rw [← sub_smul] at h2
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right one_ne_zero)

/-- A λ-lattice of commuting squares that is isomorphic to a standard one is standard. -/
theorem Isomorphic.isStandard {L : CommutingSquareLattice 𝔄} {L' : CommutingSquareLattice 𝔅}
    (h : L.Isomorphic L') (hs : L'.IsStandard) : L.IsStandard := by
  obtain ⟨φ, h₁, -, -⟩ := h
  intro i j k l hjk hij hkl x hx y hy
  apply φ.injective
  rw [map_mul, map_mul]
  exact hs i j k l hjk hij hkl _ ((h₁ i j x).1 hx) _ ((h₁ k l y).1 hy)

/-- Isomorphic λ-lattices of commuting squares are standard together. -/
theorem Isomorphic.isStandard_iff {L : CommutingSquareLattice 𝔄}
    {L' : CommutingSquareLattice 𝔅} (h : L.Isomorphic L') : L.IsStandard ↔ L'.IsStandard :=
  ⟨h.symm.isStandard, h.isStandard⟩

end CommutingSquareLattice
