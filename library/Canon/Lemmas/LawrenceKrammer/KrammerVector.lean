import Canon.Lemmas.Braid.ArtinFamily
import Canon.Lemmas.LawrenceKrammer.Relations
import Mathlib.Tactic.LinearCombination

/-!
# The Lawrence–Krammer module from one vector

Let `A` be an algebra over a commutative ring `R`, let `S 0, S 1, …` be units of `A` whose first
`K - 1` members satisfy the braid relations, and let `y` be a vector of an `A`-module `M`. This
file shows that four facts about the single vector `y`,

* `S_0 y = -t q² y`,
* `S_i y = y` for `i ≥ 2`,
* `S_0² S_1 y = q S_1 y + (q² - q) y + (1 - q) S_0 S_1 y`,
* `S_1² y = q y + (1 - q) S_1 y - (q² - q) t S_0 S_1 y`,

imply that the vectors `w_{j,k} = S_{j-1} ⋯ S_0 S_{k-1} ⋯ S_1 y`, `j < k < K`, are permuted by
the `S_i` according to the six formulas of the Lawrence–Krammer representation (Bigelow,
Theorem 4.1): the linear map `LawrenceKrammer.krammerMap` from the Lawrence–Krammer module to
`M` which sends the basis vector `v_{j,k}` to `w_{j,k}` intertwines the matrix
`genMatrix q t K i` with the action of `S i` (`KrammerVector.krammerMap_mulVec`). No relation is
assumed on the whole of `M` besides the braid relations: the last two facts are the cases
`(j, k, i) = (1, 2, 0)` and `(0, 2, 1)` of the formulas, and the other cases follow from them by
conjugation.

The last two facts follow from the action of `S 0` and `S 1` on three vectors that behave as the
classes of the cells of pairs of points on the first two edges between neighbouring punctures
(`KrammerVector.of_cells`), or from the values of `S 0` and `S 1` on the first of these vectors
together with the action on all three of `S_0 S_1 S_0`, the half turn of the first three
punctures (`KrammerVector.of_halfTurn`).
-/

namespace LawrenceKrammer

open ArtinFamily Finsupp

open scoped Matrix

section vec

variable {A : Type*} [Ring A] {M : Type*} [AddCommGroup M] [Module A M] {S : ℕ → Aˣ} {K : ℕ}

/-- The vector `w_{j,k} = S_{j-1} ⋯ S_0 S_{k-1} ⋯ S_1 y` attached to a family of units `S` of a
ring acting on a module, and to a vector `y` of the module. -/
def vec (S : ℕ → Aˣ) (y : M) (j k : ℕ) : M :=
  (descProd S j * descProd (shift 1 S) (k - 1)) • y

/-- The vector `w_{0,1}` is `y`. -/
theorem vec_zero_one (y : M) : vec S y 0 1 = y := by
  simp [vec]

/-- The vector `w_{j,k}` is the image of `w_{0,k}` under `S_{j-1} ⋯ S_0`. -/
theorem descProd_smul_vec_zero (y : M) (j k : ℕ) : descProd S j • vec S y 0 k = vec S y j k := by
  simp [vec, mul_smul]

/-- The vector `w_{0,k+1}` is the image of `y` under `S_k ⋯ S_1`. -/
theorem descProd_shift_smul (y : M) (k : ℕ) : descProd (shift 1 S) k • y = vec S y 0 (k + 1) := by
  simp [vec]

/-- The third of the six formulas: `S_j w_{j,k} = w_{j+1,k}`. -/
theorem gen_smul_vec_left (y : M) (j k : ℕ) : S j • vec S y j k = vec S y (j + 1) k := by
  rw [vec, vec, ← mul_smul, descProd_succ, mul_assoc]

/-- The fifth of the six formulas: `S_k w_{j,k} = w_{j,k+1}`. -/
theorem gen_smul_vec_right (h : Rel S (K - 1)) (y : M) {j k : ℕ} (hjk : j < k)
    (hk : k + 1 < K) : S k • vec S y j k = vec S y j (k + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hc : Commute (S (k + 1)) (descProd S j) :=
    descProd_commute fun i hi => h.commute (by omega) (by omega) (Or.inr (by omega))
  have e : shift 1 S k = S (k + 1) := by simp [shift, add_comm]
  rw [vec, vec, ← mul_smul, Nat.add_sub_cancel, Nat.add_sub_cancel, descProd_succ, e,
    ← mul_assoc, hc.eq, mul_assoc]

/-- Moving a generator through the product `S_k ⋯ S_1` raises its index by one. -/
theorem gen_mul_descProd_shift (h : Rel S (K - 1)) {i k : ℕ} (hi : i + 1 < k)
    (hk : k + 1 < K) :
    S (i + 1) * descProd (shift 1 S) k = descProd (shift 1 S) k * S (i + 2) := by
  have := (h.shifted 1).descProd_mul_succ (k := k) (i := i) hi (by omega)
  simp only [shift_apply] at this
  rw [show 1 + (i + 1) = i + 2 by omega, show 1 + i = i + 1 by omega] at this
  exact this.symm

/-- The first of the six formulas: `S_i w_{j,k} = w_{j,k}` when `i` is none of `j - 1`, `j`,
`k - 1`, `k`. -/
theorem gen_smul_vec_fix (h : Rel S (K - 1)) {y : M}
    (hy : ∀ i, 2 ≤ i → i + 1 < K → S i • y = y) {i j k : ℕ} (hjk : j < k) (hk : k < K)
    (hi : i + 1 < K) (hijk : i + 1 < j ∨ k < i ∨ (j < i ∧ i + 1 < k)) :
    S i • vec S y j k = vec S y j k := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [vec, Nat.add_sub_cancel]
  rcases hijk with h1 | h1 | ⟨h1, h2⟩
  · have e1 : S i * descProd S j = descProd S j * S (i + 1) :=
      (h.descProd_mul_succ h1 (by omega)).symm
    have e2 := gen_mul_descProd_shift h (i := i) (k := k) (by omega) (by omega)
    rw [← mul_smul, ← mul_assoc, e1, mul_assoc, e2, ← mul_assoc, mul_smul,
      hy (i + 2) (by omega) (by omega)]
  · have hc1 : Commute (S i) (descProd S j) :=
      descProd_commute fun i' hi' => h.commute (by omega) (by omega) (Or.inr (by omega))
    have hc2 : Commute (S i) (descProd (shift 1 S) k) :=
      descProd_commute fun i' hi' => by
        simpa using h.commute (i := i) (j := 1 + i') (by omega) (by omega) (Or.inr (by omega))
    rw [← mul_smul, (hc1.mul_right hc2).eq, mul_smul, hy i (by omega) hi]
  · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hc1 : Commute (S (i + 1)) (descProd S j) :=
      descProd_commute fun i' hi' => h.commute (by omega) (by omega) (Or.inr (by omega))
    have e2 := gen_mul_descProd_shift h (i := i) (k := k) (by omega) (by omega)
    rw [← mul_smul, ← mul_assoc, hc1.eq, mul_assoc, e2, ← mul_assoc, mul_smul,
      hy (i + 2) (by omega) (by omega)]

/-- The element `(S_{i-1} ⋯ S_0)(S_i ⋯ S_1)` conjugates `S_0` into `S_i`. -/
theorem descProd_mul_descProd_shift_mul (h : Rel S (K - 1)) {i : ℕ} (hi : i + 1 < K) :
    descProd S i * descProd (shift 1 S) i * S 0 =
      S i * (descProd S i * descProd (shift 1 S) i) := by
  have e1 : descProd S (i + 1) * descProd (shift 1 S) i = descProd S i * descProd S (i + 1) :=
    (h.mono (show i + 1 ≤ K - 1 by omega)).descProd_mul_descProd_shift (Nat.lt_succ_self i)
  rw [← mul_assoc, ← descProd_succ, e1, descProd_succ_eq i, mul_assoc]

variable (R : Type*) [CommRing R] [Module R M]

/-- The linear map from the free module on `ℕ × ℕ` that sends the basis vector `(j, k)` to
the vector `w_{j,k}`. -/
noncomputable def vecMap (S : ℕ → Aˣ) (y : M) : (ℕ × ℕ →₀ R) →ₗ[R] M :=
  Finsupp.linearCombination R fun p => vec S y p.1 p.2

/-- The value of `vecMap` on a basis vector. -/
theorem vecMap_single (y : M) (j k : ℕ) : vecMap R S y (single (j, k) 1) = vec S y j k := by
  rw [vecMap, linearCombination_single, one_smul]

/-- The linear map from the coordinate vectors on the pairs `(j, k)`, `j < k < K`, that sends
the basis vector `v_{j,k}` to the vector `w_{j,k}`. -/
noncomputable def krammerMap (S : ℕ → Aˣ) (y : M) (K : ℕ) : (Pair K → R) →ₗ[R] M :=
  vecMap R S y ∘ₗ emb K

/-- The value of `krammerMap` on a basis vector. -/
theorem krammerMap_single (y : M) (β : Pair K) :
    krammerMap R S y K (Pi.single β 1) = vec S y β.1.1 β.1.2 := by
  rw [krammerMap, LinearMap.comp_apply, emb, Fintype.linearCombination_apply_single, one_smul,
    vecMap_single]

end vec

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]
  {M : Type*} [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- The element `S_i² - (1 - q) S_i - q = (S_i - 1)(S_i + q)` of the algebra. -/
def quadElt (q : R) (S : ℕ → Aˣ) (i : ℕ) : A :=
  (S i : A) * S i - (1 - q) • (S i : A) - algebraMap R A q

/-- The action of `quadElt q S i` on a vector. -/
theorem quadElt_smul (q : R) (S : ℕ → Aˣ) (i : ℕ) (x : M) :
    quadElt q S i • x = S i • S i • x - (1 - q) • S i • x - q • x := by
  simp only [quadElt, sub_smul, mul_smul, Units.smul_def, smul_assoc, algebraMap_smul]

/-- The square of `S i` on a vector, in terms of `quadElt q S i`. -/
theorem gen_smul_gen_smul (q : R) (S : ℕ → Aˣ) (i : ℕ) (x : M) :
    S i • S i • x = q • x + (1 - q) • S i • x + quadElt q S i • x := by
  rw [quadElt_smul]
  abel

/-- A unit that conjugates `S i` into `S j` conjugates `quadElt q S i` into `quadElt q S j`. -/
theorem mul_quadElt (q : R) {S : ℕ → Aˣ} {g : Aˣ} {i j : ℕ} (h : g * S i = S j * g) :
    (g : A) * quadElt q S i = quadElt q S j * g := by
  have h' : (g : A) * S i = S j * g := by exact_mod_cast congrArg Units.val h
  have h2 : (g : A) * (S i * S i) = S j * S j * g := by
    rw [← mul_assoc, h', mul_assoc, h', mul_assoc]
  rw [quadElt, quadElt, mul_sub, mul_sub, sub_mul, sub_mul, h2, mul_smul_comm, h', smul_mul_assoc,
    Algebra.commutes]

omit [Module R M] [IsScalarTower R A M] in
/-- The same, for the action on a vector. -/
theorem quadElt_smul_smul (q : R) {S : ℕ → Aˣ} {g : Aˣ} {i j : ℕ} (h : g * S i = S j * g)
    (x : M) : quadElt q S j • g • x = g • quadElt q S i • x := by
  rw [Units.smul_def, Units.smul_def, ← mul_smul, ← mul_smul, mul_quadElt q h]

/-- A vector `y` of a module over an `R`-algebra is a Krammer vector for a family of units `S`
of the algebra, on `K` strands and with parameters `q` and `t`, when the members of `S` of index
`i < K - 1` satisfy the braid relations and act on `y` as the generators of the braid group on
`K` strands act on the first basis vector of the Lawrence–Krammer module: `S 0` multiplies `y`
by `-t q²`, the `S i` with `i ≥ 2` fix `y`, and the images of `S 1 • y` under `S 0 * S 0` and of
`y` under `S 1 * S 1` are given by the second and the fourth of the six formulas. -/
structure KrammerVector (q t : R) (S : ℕ → Aˣ) (y : M) (K : ℕ) : Prop where
  /-- The braid relations between the `S i`. -/
  rel : Rel S (K - 1)
  /-- The vector `y` is an eigenvector of `S 0`. -/
  eigen : 1 < K → S 0 • y = (-(t * q ^ 2)) • y
  /-- The vector `y` is fixed by the `S i` with `i ≥ 2`. -/
  fix : ∀ i, 2 ≤ i → i + 1 < K → S i • y = y
  /-- The second formula for `w_{1,2} = S 0 • S 1 • y`. -/
  two : 2 < K → S 0 • S 0 • S 1 • y = q • S 1 • y + (q ^ 2 - q) • y + (1 - q) • S 0 • S 1 • y
  /-- The fourth formula for `w_{0,2} = S 1 • y`. -/
  four : 2 < K →
    S 1 • S 1 • y = q • y + (1 - q) • S 1 • y - ((q ^ 2 - q) * t) • S 0 • S 1 • y

namespace KrammerVector

variable {q t : R} {S : ℕ → Aˣ} {y : M} {K : ℕ}

omit [Algebra R A] [IsScalarTower R A M] in
/-- The product `S_{k+1} ⋯ S_2` fixes `y`. -/
theorem descProd_shift_two_smul (h : KrammerVector q t S y K) {k : ℕ} (hk : k + 2 < K) :
    descProd (shift 2 S) k • y = y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descProd_succ, mul_smul, ih (by omega), shift_apply, h.fix _ (by omega) (by omega)]

/-- The vector `w_{0,k+2}` is the image of `S_1 y` under `S_{k+1} ⋯ S_2`. -/
theorem vec_zero_eq (S : ℕ → Aˣ) (y : M) (k : ℕ) :
    vec S y 0 (k + 2) = descProd (shift 2 S) k • S 1 • y := by
  rw [vec, descProd_zero, one_mul, show k + 2 - 1 = k + 1 by omega, descProd_succ_eq, shift_shift,
    shift_apply, mul_smul]

omit [Algebra R A] [IsScalarTower R A M] in
/-- The product `S_{k+1} ⋯ S_2` commutes with `S_0`. -/
theorem descProd_shift_two_mul (h : KrammerVector q t S y K) {k : ℕ} (hk : k + 2 < K) :
    descProd (shift 2 S) k * S 0 = S 0 * descProd (shift 2 S) k :=
  ((descProd_commute fun i hi => by
    simpa using h.rel.commute (i := 0) (j := 2 + i) (by omega) (by omega)
      (Or.inl (by omega))) : Commute (S 0) (descProd (shift 2 S) k)).eq.symm

/-- The element `(S_0 - 1)(S_0 + q)` sends `w_{0,k}` to `(q² - q) y`. -/
theorem quadElt_smul_vec_zero_left (h : KrammerVector q t S y K) {k : ℕ} (h2 : 2 ≤ k)
    (hk : k < K) : quadElt q S 0 • vec S y 0 k = (q ^ 2 - q) • y := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have e : quadElt q S 0 • S 1 • y = (q ^ 2 - q) • y := by
    rw [quadElt_smul, h.two (by omega)]
    abel
  rw [vec_zero_eq, quadElt_smul_smul q (h.descProd_shift_two_mul (by omega)), e, smul_comm,
    h.descProd_shift_two_smul (by omega)]

/-- The vector `w_{i,i+1}` is the image of `y` under `(S_{i-1} ⋯ S_0)(S_i ⋯ S_1)`. -/
theorem vec_adj_eq (S : ℕ → Aˣ) (y : M) (i : ℕ) :
    vec S y i (i + 1) = (descProd S i * descProd (shift 1 S) i) • y := by
  rw [vec, Nat.add_sub_cancel]

omit [Algebra R A] [IsScalarTower R A M] in
/-- The product `S_i ⋯ S_1` fixes `w_{0,k}` for `i + 1 < k`. -/
theorem descProd_shift_smul_vec_zero (h : KrammerVector q t S y K) {i k : ℕ} (hik : i + 1 < k)
    (hk : k < K) : descProd (shift 1 S) i • vec S y 0 k = vec S y 0 k := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [descProd_succ, mul_smul, ih (by omega), shift_apply,
      gen_smul_vec_fix h.rel h.fix (by omega) hk (by omega) (Or.inr (Or.inr ⟨by omega, by omega⟩))]

omit [Algebra R A] [IsScalarTower R A M] in
/-- The element `(S_{i-1} ⋯ S_0)(S_i ⋯ S_1)` sends `w_{0,k}` to `w_{i,k}` for `i + 1 < k`. -/
theorem descProd_mul_descProd_shift_smul_vec_zero (h : KrammerVector q t S y K) {i k : ℕ}
    (hik : i + 1 < k) (hk : k < K) :
    (descProd S i * descProd (shift 1 S) i) • vec S y 0 k = vec S y i k := by
  rw [mul_smul, h.descProd_shift_smul_vec_zero hik hk, descProd_smul_vec_zero]

/-- The element `(S_i - 1)(S_i + q)` sends `w_{i,k}` to `(q² - q) w_{i,i+1}`. -/
theorem quadElt_smul_vec_left (h : KrammerVector q t S y K) {i k : ℕ} (hik : i + 1 < k)
    (hk : k < K) : quadElt q S i • vec S y i k = (q ^ 2 - q) • vec S y i (i + 1) := by
  rw [← h.descProd_mul_descProd_shift_smul_vec_zero hik hk,
    quadElt_smul_smul q (descProd_mul_descProd_shift_mul h.rel (by omega)),
    h.quadElt_smul_vec_zero_left (by omega) hk, vec_adj_eq, smul_comm]

/-- The second of the six formulas:
`S_i w_{i+1,k} = q w_{i,k} + (q² - q) w_{i,i+1} + (1 - q) w_{i+1,k}`. -/
theorem gen_smul_vec_two (h : KrammerVector q t S y K) {i k : ℕ} (hik : i + 1 < k)
    (hk : k < K) :
    S i • vec S y (i + 1) k =
      q • vec S y i k + (q ^ 2 - q) • vec S y i (i + 1) + (1 - q) • vec S y (i + 1) k := by
  rw [← gen_smul_vec_left, gen_smul_gen_smul q, h.quadElt_smul_vec_left hik hk, gen_smul_vec_left]
  abel

/-- The sixth of the six formulas: `S_j w_{j,j+1} = -t q² w_{j,j+1}`. -/
theorem gen_smul_vec_self (h : KrammerVector q t S y K) {j : ℕ} (hj : j + 1 < K) :
    S j • vec S y j (j + 1) = (-(t * q ^ 2)) • vec S y j (j + 1) := by
  rw [vec_adj_eq, ← mul_smul, ← descProd_mul_descProd_shift_mul h.rel hj, mul_smul,
    h.eigen (by omega), smul_comm]

omit [Algebra R A] [IsScalarTower R A M] in
/-- The element `(S_m ⋯ S_1)(S_{m+1} ⋯ S_2)` conjugates `S_1` into `S_{m+1}`. -/
theorem descProd_shift_mul_descProd_shift_mul (h : KrammerVector q t S y K) {m : ℕ}
    (hm : m + 2 < K) :
    descProd (shift 1 S) m * descProd (shift 2 S) m * S 1 =
      S (m + 1) * (descProd (shift 1 S) m * descProd (shift 2 S) m) := by
  have e := descProd_mul_descProd_shift_mul (K := K - 1) (h.rel.shifted 1) (i := m) (by omega)
  rwa [shift_shift, shift_apply, shift_apply, add_zero, add_comm 1 m] at e

omit [Algebra R A] [IsScalarTower R A M] in
/-- The element `(S_m ⋯ S_1)(S_{m+1} ⋯ S_2)` sends `y` to `w_{0,m+1}`. -/
theorem descProd_shift_mul_descProd_shift_smul (h : KrammerVector q t S y K) {m : ℕ}
    (hm : m + 2 < K) :
    (descProd (shift 1 S) m * descProd (shift 2 S) m) • y = vec S y 0 (m + 1) := by
  rw [mul_smul, h.descProd_shift_two_smul hm, descProd_shift_smul]

omit [Algebra R A] [IsScalarTower R A M] in
/-- The element `(S_m ⋯ S_1)(S_{m+1} ⋯ S_2)` sends `w_{1,2} = S_0 S_1 y` to `w_{m+1,m+2}`. -/
theorem descProd_shift_mul_descProd_shift_smul_smul (h : KrammerVector q t S y K) {m : ℕ}
    (hm : m + 2 < K) :
    (descProd (shift 1 S) m * descProd (shift 2 S) m) • S 0 • S 1 • y =
      vec S y (m + 1) (m + 2) := by
  have e : descProd (shift 1 S) m * descProd (shift 2 S) m * S 0 * S 1 =
      descProd S (m + 1) * descProd (shift 1 S) (m + 1) := by
    rw [descProd_succ_eq m, descProd_succ_eq (s := shift 1 S) m, shift_shift, shift_apply,
      mul_assoc (descProd (shift 1 S) m), h.descProd_shift_two_mul hm]
    simp only [mul_assoc, add_zero]
  rw [vec, show m + 2 - 1 = m + 1 by omega, ← e]
  simp only [mul_smul]

/-- The element `(S_i - 1)(S_i + q)` sends `w_{0,i}` to `-(q² - q) t w_{i,i+1}`. -/
theorem quadElt_smul_vec_zero_right (h : KrammerVector q t S y K) {i : ℕ} (hi0 : 0 < i)
    (hi : i + 1 < K) :
    quadElt q S i • vec S y 0 i = (-((q ^ 2 - q) * t)) • vec S y i (i + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  have e : quadElt q S 1 • y = (-((q ^ 2 - q) * t)) • S 0 • S 1 • y := by
    rw [quadElt_smul, h.four (by omega), neg_smul]
    abel
  rw [← h.descProd_shift_mul_descProd_shift_smul (by omega),
    quadElt_smul_smul q (h.descProd_shift_mul_descProd_shift_mul (by omega)), e, smul_comm,
    h.descProd_shift_mul_descProd_shift_smul_smul (by omega)]

omit [Algebra R A] [IsScalarTower R A M] in
/-- The product `S_{j-1} ⋯ S_0` fixes `w_{i,i+1}` for `j < i`. -/
theorem descProd_smul_vec_adj (h : KrammerVector q t S y K) {i j : ℕ} (hji : j < i)
    (hi : i + 1 < K) : descProd S j • vec S y i (i + 1) = vec S y i (i + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [descProd_succ, mul_smul, ih (by omega),
      gen_smul_vec_fix h.rel h.fix (by omega) hi (by omega) (Or.inl (by omega))]

/-- The element `(S_i - 1)(S_i + q)` sends `w_{j,i}` to `-(q² - q) t w_{i,i+1}`. -/
theorem quadElt_smul_vec_right (h : KrammerVector q t S y K) {i j : ℕ} (hji : j < i)
    (hi : i + 1 < K) :
    quadElt q S i • vec S y j i = (-((q ^ 2 - q) * t)) • vec S y i (i + 1) := by
  have hc : descProd S j * S i = S i * descProd S j :=
    ((descProd_commute fun m hm => h.rel.commute (by omega) (by omega) (Or.inr (by omega))) :
      Commute (S i) (descProd S j)).eq.symm
  rw [← descProd_smul_vec_zero, quadElt_smul_smul q hc,
    h.quadElt_smul_vec_zero_right (by omega) hi, smul_comm, h.descProd_smul_vec_adj hji hi]

/-- The fourth of the six formulas:
`S_i w_{j,i+1} = q w_{j,i} + (1 - q) w_{j,i+1} - (q² - q) t w_{i,i+1}`. -/
theorem gen_smul_vec_four (h : KrammerVector q t S y K) {i j : ℕ} (hji : j < i)
    (hi : i + 1 < K) :
    S i • vec S y j (i + 1) =
      q • vec S y j i + (1 - q) • vec S y j (i + 1) - ((q ^ 2 - q) * t) • vec S y i (i + 1) := by
  rw [← gen_smul_vec_right h.rel y hji hi, gen_smul_gen_smul q, h.quadElt_smul_vec_right hji hi,
    gen_smul_vec_right h.rel y hji hi]
  module

/-- The map `vecMap` intertwines the Lawrence–Krammer generator `act q t i` with the action of
`S i`, on the basis vectors `(j, k)` with `j < k < K`. -/
theorem vecMap_act_single (h : KrammerVector q t S y K) {i j k : ℕ} (hi : i + 1 < K)
    (hjk : j < k) (hk : k < K) :
    vecMap R S y (act q t i (single (j, k) 1)) = S i • vec S y j k := by
  have hj : j < i ∨ j = i ∨ j = i + 1 ∨ i + 1 < j := by omega
  have hk' : k < i ∨ k = i ∨ k = i + 1 ∨ i + 1 < k := by omega
  rcases hj with hj | rfl | rfl | hj
  · rcases hk' with hk' | rfl | rfl | hk'
    · rw [act_fix q t (Or.inr (Or.inl hk')), vecMap_single,
        gen_smul_vec_fix h.rel h.fix hjk hk hi (Or.inr (Or.inl hk'))]
    · rw [act_five q t rfl hjk, vecMap_single, gen_smul_vec_right h.rel _ hjk hi]
    · rw [act_four q t rfl hj, h.gen_smul_vec_four hj hi]
      simp only [map_add, map_sub, map_smul, vecMap_single]
    · rw [act_fix q t (Or.inr (Or.inr ⟨hj, hk'⟩)), vecMap_single,
        gen_smul_vec_fix h.rel h.fix hjk hk hi (Or.inr (Or.inr ⟨hj, hk'⟩))]
  · rcases hk' with hk' | rfl | rfl | hk'
    · omega
    · omega
    · rw [act_six q t rfl rfl, h.gen_smul_vec_self hi, map_smul, vecMap_single]
    · rw [act_three q t rfl hk', vecMap_single, gen_smul_vec_left]
  · rw [act_two q t rfl hjk, h.gen_smul_vec_two hjk hk]
    simp only [map_add, map_smul, vecMap_single]
  · rw [act_fix q t (Or.inl hj), vecMap_single,
      gen_smul_vec_fix h.rel h.fix hjk hk hi (Or.inl hj)]

/-- **The universal property of the Lawrence–Krammer module.** For a family `S` of units of an
algebra acting on a module and a Krammer vector `y` of the module, the linear map
`v_{j,k} ↦ w_{j,k}` intertwines the Lawrence–Krammer matrix of the generator with index `i` and
the action of `S i`. -/
theorem krammerMap_mulVec (h : KrammerVector q t S y K) (i : Fin (K - 1)) (c : Pair K → R) :
    krammerMap R S y K (genMatrix q t K i *ᵥ c) = S i • krammerMap R S y K c := by
  rw [krammerMap, LinearMap.comp_apply, LinearMap.comp_apply, ← act_emb, emb_apply, map_sum,
    map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_smul, map_smul, h.vecMap_act_single (by omega) β.2 β.1.2.isLt, map_smul,
    vecMap_single, smul_comm]

/-- A Krammer vector from three cells. Let `c₀₀`, `c₀₁`, `c₁₁` be vectors on which `S 0` and
`S 1` act by
`S_0 c₀₀ = -t q² c₀₀`, `S_0 c₀₁ = q² (t - 1) c₀₀ - q c₀₁`, `S_0 c₁₁ = q² c₀₀ + q c₀₁ + c₁₁`,
`S_1 c₀₀ = c₀₀ + c₀₁ + c₁₁`, `S_1 c₀₁ = q (t - 1) c₁₁ - q c₀₁`, `S_1 c₁₁ = -t q² c₁₁`,
as the half twists about the first two edges between neighbouring punctures act on the classes
of the cells of pairs of points on these edges. If `c₀₀` is fixed by the `S i` with `i ≥ 2`, it
is a Krammer vector. -/
theorem of_cells {c₀₀ c₀₁ c₁₁ : M} (hrel : Rel S (K - 1))
    (h₀₀₀ : 1 < K → S 0 • c₀₀ = (-(t * q ^ 2)) • c₀₀)
    (hfix : ∀ i, 2 ≤ i → i + 1 < K → S i • c₀₀ = c₀₀)
    (h₀₀₁ : 2 < K → S 0 • c₀₁ = (q ^ 2 * (t - 1)) • c₀₀ - q • c₀₁)
    (h₀₁₁ : 2 < K → S 0 • c₁₁ = q ^ 2 • c₀₀ + q • c₀₁ + c₁₁)
    (h₁₀₀ : 2 < K → S 1 • c₀₀ = c₀₀ + c₀₁ + c₁₁)
    (h₁₀₁ : 2 < K → S 1 • c₀₁ = (q * (t - 1)) • c₁₁ - q • c₀₁)
    (h₁₁₁ : 2 < K → S 1 • c₁₁ = (-(t * q ^ 2)) • c₁₁) : KrammerVector q t S c₀₀ K where
  rel := hrel
  eigen := h₀₀₀
  fix := hfix
  two hK := by
    simp only [h₁₀₀ hK, smul_add, smul_sub, smul_comm (S 0) _ c₀₀, smul_comm (S 0) _ c₀₁,
      h₀₀₀ (by omega), h₀₀₁ hK, h₀₁₁ hK]
    module
  four hK := by
    simp only [h₁₀₀ hK, smul_add, h₀₀₀ (by omega), h₀₀₁ hK, h₀₁₁ hK, h₁₀₁ hK, h₁₁₁ hK]
    module

/-- A Krammer vector from three cells and the half turn of three punctures. Let `c₀₀`, `c₀₁`,
`c₁₁` be vectors such that `S_0 c₀₀ = -t q² c₀₀` and `S_1 c₀₀ = c₀₀ + c₀₁ + c₁₁`, as for the
classes of the cells of pairs of points on the first two edges between neighbouring punctures,
and on which `Δ = S_0 S_1 S_0` acts by
`Δ c₀₀ = -t q² c₁₁`, `Δ c₀₁ = -t q³ c₀₁`, `Δ c₁₁ = -t q⁴ c₀₀`,
as the rigid half turn of the first three punctures, which exchanges the two edges. If the `S i`
with `i ≥ 2` fix `c₀₀` and multiplication by `t q²` is injective on the module, then `c₀₀` is a
Krammer vector: the braid relation `Δ = S_1 S_0 S_1` gives the action of `S 0` and `S 1` on the
three vectors. -/
theorem of_halfTurn {c₀₀ c₀₁ c₁₁ : M} (hrel : Rel S (K - 1))
    (h₀₀₀ : 1 < K → S 0 • c₀₀ = (-(t * q ^ 2)) • c₀₀)
    (hfix : ∀ i, 2 ≤ i → i + 1 < K → S i • c₀₀ = c₀₀)
    (h₁₀₀ : 2 < K → S 1 • c₀₀ = c₀₀ + c₀₁ + c₁₁)
    (hΔ₀₀ : 2 < K → (S 0 * S 1 * S 0) • c₀₀ = (-(t * q ^ 2)) • c₁₁)
    (hΔ₀₁ : 2 < K → (S 0 * S 1 * S 0) • c₀₁ = (-(t * q ^ 3)) • c₀₁)
    (hΔ₁₁ : 2 < K → (S 0 * S 1 * S 0) • c₁₁ = (-(t * q ^ 4)) • c₀₀)
    (hreg : IsSMulRegular M (t * q ^ 2)) : KrammerVector q t S c₀₀ K := by
  have hregq : IsSMulRegular M q :=
    (IsSMulRegular.pow_iff (n := 2) (by norm_num)).1 (IsSMulRegular.mul_iff.1 hreg).2
  have hb : 2 < K → S 0 * S 1 * S 0 = S 1 * S 0 * S 1 := fun hK => hrel.braid 0 (by omega)
  have h0D : 2 < K → S 0 * (S 0 * S 1 * S 0) = S 0 * S 1 * S 0 * S 1 := fun hK => by
    conv_lhs => rw [hb hK]
    simp only [mul_assoc]
  have h1D : 2 < K → S 1 * (S 0 * S 1 * S 0) = S 0 * S 1 * S 0 * S 0 := fun hK => by
    conv_rhs => rw [hb hK]
    simp only [mul_assoc]
  -- `S_0 S_1 c₀₀ = c₁₁`
  have hc : 2 < K → S 0 • S 1 • c₀₀ = c₁₁ := fun hK => by
    apply hreg
    have h := hΔ₀₀ hK
    rw [mul_smul, mul_smul, h₀₀₀ (by omega), smul_comm (S 1), smul_comm (S 0), neg_smul,
      neg_smul, neg_inj] at h
    exact h
  -- `S_1 c₁₁ = -t q² c₁₁`
  have h111 : 2 < K → S 1 • c₁₁ = (-(t * q ^ 2)) • c₁₁ := fun hK => by
    apply hreg
    have h := congrArg (fun g : Aˣ => g • c₀₀) (h1D hK)
    simp only [mul_smul (S 1) (S 0 * S 1 * S 0), mul_smul (S 0 * S 1 * S 0) (S 0), hΔ₀₀ hK,
      h₀₀₀ (by omega), smul_comm (S 1) _ c₁₁, smul_comm (S 0 * S 1 * S 0) _ c₀₀] at h
    show (t * q ^ 2) • S 1 • c₁₁ = (t * q ^ 2) • (-(t * q ^ 2)) • c₁₁
    generalize S 1 • c₁₁ = Z at h ⊢
    linear_combination (norm := module) (-1 : R) • h
  -- `S_0 c₁₁ = q² c₀₀ + q c₀₁ + c₁₁`
  have h011 : 2 < K → S 0 • c₁₁ = q ^ 2 • c₀₀ + q • c₀₁ + c₁₁ := fun hK => by
    apply hreg
    have h := congrArg (fun g : Aˣ => g • c₀₀) (h0D hK)
    simp only [mul_smul (S 0) (S 0 * S 1 * S 0), mul_smul (S 0 * S 1 * S 0) (S 1), hΔ₀₀ hK,
      h₁₀₀ hK, smul_add, hΔ₀₁ hK, hΔ₁₁ hK, smul_comm (S 0) _ c₁₁] at h
    show (t * q ^ 2) • S 0 • c₁₁ = (t * q ^ 2) • (q ^ 2 • c₀₀ + q • c₀₁ + c₁₁)
    generalize S 0 • c₁₁ = Y at h ⊢
    linear_combination (norm := module) (-1 : R) • h
  -- `S_0 c₀₁ = q² (t - 1) c₀₀ - q c₀₁`
  have h001 : 2 < K → S 0 • c₀₁ = (q ^ 2 * (t - 1)) • c₀₀ - q • c₀₁ := fun hK => by
    have h := hc hK
    rw [h₁₀₀ hK, smul_add, smul_add, h₀₀₀ (by omega), h011 hK] at h
    generalize S 0 • c₀₁ = X at h ⊢
    linear_combination (norm := module) h
  -- `S_1 c₀₁ = q (t - 1) c₁₁ - q c₀₁`
  have h101 : 2 < K → S 1 • c₀₁ = (q * (t - 1)) • c₁₁ - q • c₀₁ := fun hK => by
    apply hreg.mul hregq
    have h := congrArg (fun g : Aˣ => g • c₀₁) (h1D hK)
    simp only [mul_smul (S 1) (S 0 * S 1 * S 0), mul_smul (S 0 * S 1 * S 0) (S 0), hΔ₀₁ hK,
      h001 hK, smul_sub, smul_comm (S 1) _ c₀₁, smul_comm (S 0 * S 1 * S 0) _ c₀₀,
      smul_comm (S 0 * S 1 * S 0) _ c₀₁, hΔ₀₀ hK] at h
    show (t * q ^ 2 * q) • S 1 • c₀₁ = (t * q ^ 2 * q) • ((q * (t - 1)) • c₁₁ - q • c₀₁)
    generalize S 1 • c₀₁ = Z at h ⊢
    linear_combination (norm := module) (-1 : R) • h
  exact of_cells hrel h₀₀₀ hfix h001 h011 h₁₀₀ h101 h111

end KrammerVector

end LawrenceKrammer
