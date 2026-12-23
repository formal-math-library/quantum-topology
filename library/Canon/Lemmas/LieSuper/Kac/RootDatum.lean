/-
The roots of a metrized simple Lie superalgebra, without the algebra.
-/
import Canon.Lemmas.LieSuper.Kac.ChevalleyOfRoots

/-!
# Root data of Lie superalgebras

The roots of a simple Lie superalgebra that is metrized by a form, with respect to a Cartan
subspace, form two finite sets of vectors, the even and the odd roots, in a space with a
symmetric pairing.  This file records the properties of these sets on which the classification
rests when the root spaces are lines, as a structure that does not mention the algebra, and the
shapes that the classification finds.

## Main definitions

* `LieSuperalgebraB.SuperRootDatum K V`: even and odd roots in `V` with a pairing: strings
  through even roots, the double of an odd root of non-zero length, the neighbours of a root
  along an odd root of length zero, and no orthogonal splitting.
* `LieSuperalgebraB.SuperRootDatum.IsKillingScalar`: the Killing form of the roots is a given
  multiple of the pairing.
* `LieSuperalgebraB.SuperRootDatum.IsTypeA`, `IsTypeB`, `IsTypeD`, `IsTypeG`, `IsTypeF`,
  `IsTypeDTwoOne`: the roots are those of `sl(a + 1 | b + 1)`, `osp(2m + 1 | 2n)`,
  `osp(2m | 2n)`, `G(3)`, `F(4)`, `D(2, 1; α)` in given coordinates.
* `LieSuperalgebraB.SuperRootDatum.IsBase`: a family of roots with given parities and Gram
  matrix, no difference of two members being a root, from which every root or its opposite is
  reached.
-/

namespace LieSuperalgebraB

/-- A scalar that is `1` or `-1`. -/
def IsSign {K : Type*} [Field K] (s : K) : Prop :=
  s = 1 ∨ s = -1

/-- The square of a sign is `1`. -/
theorem IsSign.mul_self {K : Type*} [Field K] {s : K} (h : IsSign s) : s * s = 1 := by
  rcases h with rfl | rfl <;> ring

/-- A sign is not zero. -/
theorem IsSign.ne_zero {K : Type*} [Field K] {s : K} (h : IsSign s) : s ≠ 0 := fun h0 => by
  have := h.mul_self
  rw [h0, mul_zero] at this
  exact zero_ne_one this

/-- The opposite of a sign is a sign. -/
theorem IsSign.neg {K : Type*} [Field K] {s : K} (h : IsSign s) : IsSign (-s) := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (neg_neg 1)

/-- The **root datum** of a metrized simple Lie superalgebra whose root spaces are lines: finite
sets of even and of odd roots in a space with a symmetric pairing `form`, such that

* no root is zero, no root is both even and odd, and the opposite of a root is a root of the
  same parity;
* only the zero vector is orthogonal to all the roots, and the roots do not split into two
  non-empty parts orthogonal to each other;
* an even root `e` has non-zero length and its only even multiples are `e` and `-e`; the even
  roots on a line `b + ℤ e` through an even root `b ≠ ±e`, and the odd roots on a line
  `b + ℤ e` through an odd root `b`, form an unbroken string `b - q e, …, b + p e` with
  `2 (b, e) = (q - p) (e, e)`;
* the double of an odd root of non-zero length is an even root;
* for an odd root `a` of length zero and a root `b` not orthogonal to it, exactly one of
  `b + a`, `b - a` is a root, and its parity is opposite to the parity of `b`. -/
structure SuperRootDatum (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V] where
  /-- The pairing of the roots. -/
  form : LinearMap.BilinForm K V
  /-- The even roots. -/
  even : Set V
  /-- The odd roots. -/
  odd : Set V
  form_symm : ∀ x y : V, form x y = form y x
  finite_even : even.Finite
  finite_odd : odd.Finite
  zero_notMem_even : (0 : V) ∉ even
  zero_notMem_odd : (0 : V) ∉ odd
  notMem_odd : ∀ e ∈ even, e ∉ odd
  neg_mem_even : ∀ e ∈ even, -e ∈ even
  neg_mem_odd : ∀ a ∈ odd, -a ∈ odd
  eq_zero_of_forall_form : ∀ x : V, (∀ b ∈ even ∪ odd, form x b = 0) → x = 0
  mem_of_orthogonal : ∀ S : Set V,
    (∀ a ∈ S, a ∈ even ∪ odd → ∀ b ∉ S, b ∈ even ∪ odd → form a b = 0) →
    ∀ a ∈ S, a ∈ even ∪ odd → ∀ b ∈ even ∪ odd, b ∈ S
  form_self_ne_zero : ∀ e ∈ even, form e e ≠ 0
  smul_mem_even : ∀ e ∈ even, ∀ c : K, c • e ∈ even → c = 1 ∨ c = -1
  string_even : ∀ e ∈ even, ∀ b ∈ even, b ≠ e → b ≠ -e → ∃ p q : ℕ,
    (∀ k : ℤ, b + k • e ∈ even ↔ -(q : ℤ) ≤ k ∧ k ≤ p) ∧
      2 * form b e = ((q : K) - p) * form e e
  string_odd : ∀ e ∈ even, ∀ b ∈ odd, ∃ p q : ℕ,
    (∀ k : ℤ, b + k • e ∈ odd ↔ -(q : ℤ) ≤ k ∧ k ≤ p) ∧
      2 * form b e = ((q : K) - p) * form e e
  two_smul_mem_even : ∀ a ∈ odd, form a a ≠ 0 → (2 : K) • a ∈ even
  isotropic_even : ∀ a ∈ odd, form a a = 0 → ∀ b ∈ even, form a b ≠ 0 →
    (b + a ∈ odd ∧ b - a ∉ even ∪ odd) ∨ (b - a ∈ odd ∧ b + a ∉ even ∪ odd)
  isotropic_odd : ∀ a ∈ odd, form a a = 0 → ∀ b ∈ odd, form a b ≠ 0 →
    (b + a ∈ even ∧ b - a ∉ even ∪ odd) ∨ (b - a ∈ even ∧ b + a ∉ even ∪ odd)

namespace SuperRootDatum

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The **Killing identity**: `c` times the pairing is the sum over the even roots `b` of
`(x, b) (b, y)` minus the same sum over the odd roots.  For the roots of a Lie superalgebra this
says that the Killing form is `c` times the metrizing form. -/
def IsKillingScalar (D : SuperRootDatum K V) (c : K) : Prop :=
  ∀ x y : V, c * D.form x y =
    ∑ b ∈ D.finite_even.toFinset, D.form x b * D.form b y -
      ∑ b ∈ D.finite_odd.toFinset, D.form x b * D.form b y

/-- The roots are those of `sl(a + 1 | b + 1)`: the even roots are the `ε i - ε k` with `i ≠ k`
and the `δ j - δ l` with `j ≠ l`, the odd roots are the `±(ε i - δ j)`, and
`(ε i - δ j, ε k - δ l)` is `c` times `[i = k] - [j = l]`, for a scalar `c ≠ 0`. -/
structure IsTypeA (D : SuperRootDatum K V) (a b : ℕ) (ε : Fin (a + 1) → V)
    (δ : Fin (b + 1) → V) (c : K) : Prop where
  ne_zero : c ≠ 0
  form_sub : ∀ i j k l, D.form (ε i - δ j) (ε k - δ l) =
    c * ((if i = k then 1 else 0) - (if j = l then 1 else 0))
  mem_even_iff : ∀ v : V, v ∈ D.even ↔
    (∃ i k, i ≠ k ∧ v = ε i - ε k) ∨ ∃ j l, j ≠ l ∧ v = δ j - δ l
  mem_odd_iff : ∀ v : V, v ∈ D.odd ↔ ∃ i j, v = ε i - δ j ∨ v = δ j - ε i

/-- The roots are those of `osp(2m + 1 | 2n)`: for orthogonal vectors `ε i` of length `c ≠ 0`
and `δ j` of length `-c`, the even roots are the `±ε i ± ε k` with `i ≠ k`, `±ε i`,
`±δ j ± δ l` with `j ≠ l`, `±2 δ j` and the odd roots are the `±δ j` and the `±ε i ± δ j`. -/
structure IsTypeB (D : SuperRootDatum K V) (m n : ℕ) (ε : Fin m → V) (δ : Fin n → V)
    (c : K) : Prop where
  ne_zero : c ≠ 0
  form_ε : ∀ i k, D.form (ε i) (ε k) = if i = k then c else 0
  form_δ : ∀ j l, D.form (δ j) (δ l) = if j = l then -c else 0
  form_ε_δ : ∀ i j, D.form (ε i) (δ j) = 0
  mem_even_iff : ∀ v : V, v ∈ D.even ↔
    (∃ i k, ∃ s t : K, i ≠ k ∧ IsSign s ∧ IsSign t ∧ v = s • ε i + t • ε k) ∨
    (∃ i, ∃ s : K, IsSign s ∧ v = s • ε i) ∨
    (∃ j l, ∃ s t : K, j ≠ l ∧ IsSign s ∧ IsSign t ∧ v = s • δ j + t • δ l) ∨
    ∃ j, ∃ s : K, IsSign s ∧ v = (2 * s) • δ j
  mem_odd_iff : ∀ v : V, v ∈ D.odd ↔
    (∃ j, ∃ s : K, IsSign s ∧ v = s • δ j) ∨
    ∃ i j, ∃ s t : K, IsSign s ∧ IsSign t ∧ v = s • ε i + t • δ j

/-- The roots are those of `osp(2m | 2n)`: for orthogonal vectors `ε i` of length `c ≠ 0` and
`δ j` of length `-c`, the even roots are the `±ε i ± ε k` with `i ≠ k`, `±δ j ± δ l` with
`j ≠ l`, `±2 δ j` and the odd roots are the `±ε i ± δ j`. -/
structure IsTypeD (D : SuperRootDatum K V) (m n : ℕ) (ε : Fin m → V) (δ : Fin n → V)
    (c : K) : Prop where
  ne_zero : c ≠ 0
  form_ε : ∀ i k, D.form (ε i) (ε k) = if i = k then c else 0
  form_δ : ∀ j l, D.form (δ j) (δ l) = if j = l then -c else 0
  form_ε_δ : ∀ i j, D.form (ε i) (δ j) = 0
  mem_even_iff : ∀ v : V, v ∈ D.even ↔
    (∃ i k, ∃ s t : K, i ≠ k ∧ IsSign s ∧ IsSign t ∧ v = s • ε i + t • ε k) ∨
    (∃ j l, ∃ s t : K, j ≠ l ∧ IsSign s ∧ IsSign t ∧ v = s • δ j + t • δ l) ∨
    ∃ j, ∃ s : K, IsSign s ∧ v = (2 * s) • δ j
  mem_odd_iff : ∀ v : V, v ∈ D.odd ↔
    ∃ i j, ∃ s t : K, IsSign s ∧ IsSign t ∧ v = s • ε i + t • δ j

/-- The roots are those of `G(3)`: for vectors `x`, `y` of length `a ≠ 0` with `(x, y) = a / 2`
and a vector `d` of length `-a` orthogonal to them, the even roots are `±2 d` and the vectors
`±x`, `±y`, `±(x - y)`, `±(x + y)`, `±(2 x - y)`, `±(2 y - x)`, and the odd roots are `±d`,
`±d ± x`, `±d ± y`, `±d ± (x - y)`. -/
structure IsTypeG (D : SuperRootDatum K V) (d x y : V) (a : K) : Prop where
  ne_zero : a ≠ 0
  form_x_x : D.form x x = a
  form_y_y : D.form y y = a
  form_x_y : D.form x y = a / 2
  form_d_d : D.form d d = -a
  form_d_x : D.form d x = 0
  form_d_y : D.form d y = 0
  mem_even_iff : ∀ v : V, v ∈ D.even ↔ ∃ s : K, IsSign s ∧
    (v = s • (2 : K) • d ∨ v = s • x ∨ v = s • y ∨ v = s • (x - y) ∨ v = s • (x + y) ∨
      v = s • ((2 : K) • x - y) ∨ v = s • ((2 : K) • y - x))
  mem_odd_iff : ∀ v : V, v ∈ D.odd ↔ ∃ s : K, IsSign s ∧
    (v = s • d ∨ ∃ t : K, IsSign t ∧
      (v = s • d + t • x ∨ v = s • d + t • y ∨ v = s • d + t • (x - y)))

/-- The roots are those of `F(4)`: for orthogonal vectors `e 0`, `e 1`, `e 2` of length `s ≠ 0`
and a vector `d` of length `-3 s` orthogonal to them, the even roots are `±d`, `±e i`,
`±e i ± e j` with `i ≠ j` and the odd roots are the `(±d ± e 0 ± e 1 ± e 2) / 2`. -/
structure IsTypeF (D : SuperRootDatum K V) (d : V) (e : Fin 3 → V) (s : K) : Prop where
  ne_zero : s ≠ 0
  form_e : ∀ i j, D.form (e i) (e j) = if i = j then s else 0
  form_d_d : D.form d d = -3 * s
  form_d_e : ∀ i, D.form d (e i) = 0
  mem_even_iff : ∀ v : V, v ∈ D.even ↔
    (∃ t : K, IsSign t ∧ v = t • d) ∨ (∃ i, ∃ t : K, IsSign t ∧ v = t • e i) ∨
    ∃ i j, ∃ t u : K, i ≠ j ∧ IsSign t ∧ IsSign u ∧ v = t • e i + u • e j
  mem_odd_iff : ∀ v : V, v ∈ D.odd ↔ ∃ t u₀ u₁ u₂ : K, IsSign t ∧ IsSign u₀ ∧ IsSign u₁ ∧
    IsSign u₂ ∧ v = (2 : K)⁻¹ • (t • d + u₀ • e 0 + u₁ • e 1 + u₂ • e 2)

/-- The roots are those of `D(2, 1; α)`: for orthogonal vectors `x`, `y`, `z` of which the lengths
add up to zero, the even roots are the `±2 x`, `±2 y`, `±2 z` and the odd roots are the
`±x ± y ± z`. -/
structure IsTypeDTwoOne (D : SuperRootDatum K V) (x y z : V) : Prop where
  form_x_y : D.form x y = 0
  form_x_z : D.form x z = 0
  form_y_z : D.form y z = 0
  form_sum : D.form x x + D.form y y + D.form z z = 0
  mem_even_iff : ∀ v : V, v ∈ D.even ↔
    ∃ s : K, IsSign s ∧ (v = (2 * s) • x ∨ v = (2 * s) • y ∨ v = (2 * s) • z)
  mem_odd_iff : ∀ v : V, v ∈ D.odd ↔
    ∃ s t u : K, IsSign s ∧ IsSign t ∧ IsSign u ∧ v = s • x + t • y + u • z

/-- A **base** of a root datum with Gram matrix a multiple of `G` and parities `p`: a family of
roots `α i`, even or odd as `p i` says, with `(α i, α j) = s G i j` for a non-zero `s`, such
that no `α i - α j` is a root or zero, and every root or its opposite is reached from the family
by adding members of it without leaving the roots. -/
structure IsBase (D : SuperRootDatum K V) {ι : Type*} (α : ι → V) (G : Matrix ι ι K)
    (p : ι → ZMod 2) : Prop where
  mem_even : ∀ i, p i = 0 → α i ∈ D.even
  mem_odd : ∀ i, p i = 1 → α i ∈ D.odd
  gram : ∃ s : K, s ≠ 0 ∧ ∀ i j, D.form (α i) (α j) = s * G i j
  sub_notMem : ∀ i j, i ≠ j → α i - α j ≠ 0 ∧ α i - α j ∉ D.even ∪ D.odd
  isReached : ∀ β ∈ D.even ∪ D.odd,
    IsReached (D.even ∪ D.odd) α β ∨ IsReached (D.even ∪ D.odd) α (-β)

end SuperRootDatum

end LieSuperalgebraB
