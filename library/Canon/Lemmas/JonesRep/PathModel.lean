import Canon.JonesRep.PathModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The path model: Temperley–Lieb and braid relations

The matrices `JonesRep.tl` on walks satisfy the Temperley–Lieb relations with loop value
`d = 2 cos(π/r)`, they are symmetric, and the matrices `JonesRep.braidMatrix` are unitary and
satisfy the braid relations.

The proofs work with matrices on all sequences of vertices (`JonesRep.bigTL`), where a generator
changes a single site, and then restrict to walks (`JonesRep.restr`).

The numbers of walks satisfy the recursion `|P_{n+1,ℓ}| = |P_{n,ℓ-1}| + |P_{n,ℓ+1}|`, and the
renormalisation of the path model is `N = d^n sin(π/r)` with `d = 2 cos(π/r)`, because the
weights form an eigenvector of the line graph.

The last section treats the smallest interesting case `r = 4` (the Ising anyon), where the line
graph has the vertices `1, 2, 3` with weights `√2/2, 1, √2/2` and `d = √2`: the braid matrices
for two strands, two braid matrices on three strands that do not commute, and the sixteenth
power of the braid matrix on two strands.
-/

namespace JonesRep

open Matrix

variable {r n ℓ : ℕ}

/-! ### Walks -/

/-- Inside the range, `Path.vertex` is the value of the underlying sequence. -/
theorem Path.vertex_eq (p : Path r n ℓ) {j : ℕ} (h : j < n + 1) :
    p.vertex j = (p.1 ⟨j, h⟩ : ℕ) := by
  simp [Path.vertex, h]

/-- A walk never visits the vertex `0`. -/
theorem Path.val_ne_zero (p : Path r n ℓ) (j : Fin (n + 1)) : (p.1 j : ℕ) ≠ 0 :=
  p.2.2.2.1 j

/-- A walk stays below `r`. -/
theorem Path.val_lt (p : Path r n ℓ) (j : Fin (n + 1)) : (p.1 j : ℕ) < r :=
  (p.1 j).isLt

/-- Consecutive vertices of a walk differ by exactly one. -/
theorem Path.step (p : Path r n ℓ) {k : ℕ} (h : k < n) :
    (p.1 ⟨k, by omega⟩ : ℕ) + 1 = p.1 ⟨k + 1, by omega⟩ ∨
      (p.1 ⟨k + 1, by omega⟩ : ℕ) + 1 = p.1 ⟨k, by omega⟩ :=
  p.2.2.2.2 ⟨k, h⟩

/-- Two vertices are neighbours on the line graph, and the first is not `0`. -/
def Adj (b a : ℕ) : Prop :=
  b ≠ 0 ∧ (b + 1 = a ∨ a + 1 = b)

/-- Adjacency on the line graph is decidable. -/
instance Adj.instDecidable (b a : ℕ) : Decidable (Adj b a) :=
  inferInstanceAs (Decidable (b ≠ 0 ∧ (b + 1 = a ∨ a + 1 = b)))

/-- In a walk, the vertex at time `k + 1` is a neighbour of the vertex at time `k`. -/
theorem Path.adj_succ (p : Path r n ℓ) {k : ℕ} (h : k < n) :
    Adj (p.1 ⟨k + 1, by omega⟩) (p.1 ⟨k, by omega⟩) :=
  ⟨p.val_ne_zero _, (p.step h).symm⟩

/-- In a walk, the vertex at time `k` is a neighbour of the vertex at time `k + 1`. -/
theorem Path.adj_pred (p : Path r n ℓ) {k : ℕ} (h : k < n) :
    Adj (p.1 ⟨k, by omega⟩) (p.1 ⟨k + 1, by omega⟩) :=
  ⟨p.val_ne_zero _, p.step h⟩

/-! ### Operators that change one site -/

section SiteOp

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

/-- The matrix on configurations `ι → α` that changes the value at the site `m` only, with
amplitude `κ q v` from `q` to the configuration `Function.update q m v`. -/
def siteOp (m : ι) (κ : (ι → α) → α → ℝ) : Matrix (ι → α) (ι → α) ℝ :=
  fun p q => if ∀ j, j ≠ m → p j = q j then κ q (p m) else 0

/-- The entry of a site operator from `q` to `q` with the value at `m` replaced by `v`. -/
theorem siteOp_update (m : ι) (κ : (ι → α) → α → ℝ) (q : ι → α) (v : α) :
    siteOp m κ (Function.update q m v) q = κ q v := by
  unfold siteOp
  rw [if_pos]
  · simp
  · intro j hj
    simp [Function.update_of_ne hj]

/-- A sum over configurations of a function that vanishes unless the configuration agrees with
`q` away from `m` is a sum over the values at `m`. -/
theorem sum_eq_sum_update [Fintype α] {M : Type*} [AddCommMonoid M] (q : ι → α) (m : ι)
    (F : (ι → α) → M)
    (hF : ∀ x, ¬ (∀ j, j ≠ m → x j = q j) → F x = 0) :
    ∑ x, F x = ∑ v, F (Function.update q m v) := by
  rw [← Finset.sum_image (s := Finset.univ) (g := fun v => Function.update q m v) (f := F)]
  · symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    apply hF
    intro hagree
    apply hx
    rw [Finset.mem_image]
    refine ⟨x m, Finset.mem_univ _, ?_⟩
    funext j
    by_cases hj : j = m
    · subst hj; simp
    · rw [Function.update_of_ne hj, hagree j hj]
  · intro v _ w _ hvw
    have := congrFun hvw m
    simpa using this

/-- Multiplying on the right by a site operator sums over the values at that site. -/
theorem mul_siteOp_apply [Fintype α] (A : Matrix (ι → α) (ι → α) ℝ) (m : ι)
    (κ : (ι → α) → α → ℝ) (p q : ι → α) :
    (A * siteOp m κ) p q = ∑ v, A p (Function.update q m v) * κ q v := by
  rw [Matrix.mul_apply, sum_eq_sum_update q m]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [siteOp_update]
  · intro x hx
    simp [siteOp, hx]

end SiteOp

/-! ### The weights -/

/-- The weight vanishes at `0`: `sin 0 = 0`. -/
theorem weight_zero (r : ℕ) : weight r 0 = 0 := by
  simp [weight]

/-- The weight vanishes at `r`: `sin π = 0`. -/
theorem weight_self (r : ℕ) : weight r r = 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | h
  · simp [weight]
  · have : (r : ℝ) ≠ 0 := by positivity
    simp [weight, mul_div_assoc, div_self this]

/-- The weights of the vertices `0, …, r` are nonnegative. -/
theorem weight_nonneg {j : ℕ} (h : j ≤ r) : 0 ≤ weight r j := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [weight]
  · have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · rw [mul_div_assoc]
      have : (j : ℝ) / r ≤ 1 := by
        rw [div_le_one hr']; exact_mod_cast h
      nlinarith [Real.pi_pos]

/-- The weights of the vertices `1, …, r - 1` are positive. -/
theorem weight_pos {j : ℕ} (h0 : j ≠ 0) (h : j < r) : 0 < weight r j := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hj : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero h0
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [mul_div_assoc]
    have : (j : ℝ) / r < 1 := by
      rw [div_lt_one hr']; exact_mod_cast h
    nlinarith [Real.pi_pos]

/-- The weights form an eigenvector of the line graph: `λ_j + λ_{j+2} = 2 cos(π/r) λ_{j+1}`. -/
theorem weight_add (r j : ℕ) :
    weight r j + weight r (j + 2) = 2 * Real.cos (Real.pi / r) * weight r (j + 1) := by
  unfold weight
  have h1 : Real.pi * (j : ℝ) / r = Real.pi * ((j + 1 : ℕ) : ℝ) / r - Real.pi / r := by
    push_cast; ring
  have h2 : Real.pi * ((j + 2 : ℕ) : ℝ) / r = Real.pi * ((j + 1 : ℕ) : ℝ) / r + Real.pi / r := by
    push_cast; ring
  rw [h1, h2, Real.sin_sub, Real.sin_add]
  ring

/-! ### The generators on all sequences -/

/-- The local amplitude of the Temperley–Lieb generator: `√(λ_b λ_b') / λ_a` when the outer
vertices `a`, `c` agree and `b`, `b'` are neighbours of `a`, and `0` otherwise. -/
noncomputable def kern (r a b b' c : ℕ) : ℝ :=
  if a = c ∧ Adj b a ∧ Adj b' a then Real.sqrt (weight r b * weight r b') / weight r a else 0

/-- The amplitude with which the generator at the sites `k, k + 1, k + 2` changes the middle
vertex of the sequence `q` to `v`. -/
noncomputable def amp (r n k : ℕ) (hk : k + 2 ≤ n) (q : Fin (n + 1) → Fin r) (v : Fin r) : ℝ :=
  kern r (q ⟨k, by omega⟩) v (q ⟨k + 1, by omega⟩) (q ⟨k + 2, by omega⟩)

/-- The Temperley–Lieb generator at the sites `k, k + 1, k + 2` as a matrix on all sequences
of `n + 1` vertices. -/
noncomputable def bigTL (r n k : ℕ) (hk : k + 2 ≤ n) :
    Matrix (Fin (n + 1) → Fin r) (Fin (n + 1) → Fin r) ℝ :=
  siteOp ⟨k + 1, by omega⟩ (amp r n k hk)

/-- Evaluating an updated sequence, with the positions given as natural numbers. -/
theorem update_mk_apply (q : Fin (n + 1) → Fin r) {a b : ℕ} (ha : a < n + 1) (hb : b < n + 1)
    (v : Fin r) :
    Function.update q ⟨a, ha⟩ v ⟨b, hb⟩ = if b = a then v else q ⟨b, hb⟩ := by
  by_cases h : b = a
  · subst h; simp
  · rw [if_neg h, Function.update_of_ne]
    simpa [Fin.ext_iff] using h

/-- The entries of `bigTL`, with the agreement condition stated on natural numbers. -/
theorem bigTL_apply (k : ℕ) (hk : k + 2 ≤ n) (p q : Fin (n + 1) → Fin r) :
    bigTL r n k hk p q = if ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → p j = q j then
      kern r (q ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩) (q ⟨k + 1, by omega⟩) (q ⟨k + 2, by omega⟩)
    else 0 := by
  unfold bigTL siteOp amp
  congr 1
  apply propext
  constructor
  · intro h j hj
    exact h j (by simpa [Fin.ext_iff] using hj)
  · intro h j hj
    exact h j (by simpa [Fin.ext_iff] using hj)

/-- The matrix of `tl` is the restriction of `bigTL` to walks. -/
theorem tl_apply_eq (i : Fin (n - 1)) (p q : Path r n ℓ) :
    tl r n ℓ i p q = bigTL r n i (by omega) p.1 q.1 := by
  have hi : (i : ℕ) + 2 ≤ n := by omega
  rw [bigTL_apply]
  unfold tl
  by_cases h : ∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j
  · rw [if_pos h]
    rw [q.vertex_eq (by omega : (i : ℕ) < n + 1), q.vertex_eq (by omega : (i : ℕ) + 2 < n + 1),
      q.vertex_eq (by omega : (i : ℕ) + 1 < n + 1), p.vertex_eq (by omega : (i : ℕ) + 1 < n + 1)]
    unfold kern
    have hpi : p.1 ⟨i, by omega⟩ = q.1 ⟨i, by omega⟩ := h _ (by simp)
    have h1 : Adj (p.1 ⟨i + 1, by omega⟩) (q.1 ⟨i, by omega⟩) := by
      rw [← hpi]; exact p.adj_succ (by omega)
    have h2 : Adj (q.1 ⟨i + 1, by omega⟩) (q.1 ⟨i, by omega⟩) := q.adj_succ (by omega)
    by_cases h3 : (q.1 ⟨i, by omega⟩ : ℕ) = q.1 ⟨i + 2, by omega⟩
    · rw [if_pos ⟨h, h3⟩, if_pos ⟨h3, h1, h2⟩]
    · rw [if_neg (fun hh => h3 hh.2), if_neg (fun hh => h3 hh.1)]
  · rw [if_neg h, if_neg (fun hh => h hh.1)]

/-! ### Restriction to walks -/

/-- A matrix has no entry from an index satisfying `P` to one that does not. -/
def IsBlock {X : Type*} (P : X → Prop) (A : Matrix X X ℝ) : Prop :=
  ∀ x y, P x → ¬ P y → A x y = 0

/-- A product of block matrices is a block matrix. -/
theorem IsBlock.mul {X : Type*} [Fintype X] {P : X → Prop} {A B : Matrix X X ℝ}
    (hA : IsBlock P A) (hB : IsBlock P B) : IsBlock P (A * B) := by
  intro x y hx hy
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : P z
  · rw [hB z y hz hy, mul_zero]
  · rw [hA x z hx hz, zero_mul]

/-- The restriction of a matrix on all sequences to the walks from `1` to `ℓ`. -/
def restr (ℓ : ℕ) (A : Matrix (Fin (n + 1) → Fin r) (Fin (n + 1) → Fin r) ℝ) :
    Matrix (Path r n ℓ) (Path r n ℓ) ℝ :=
  fun p q => A p.1 q.1

/-- Restriction to walks is multiplicative on matrices that do not leave the walks. -/
theorem restr_mul {A : Matrix (Fin (n + 1) → Fin r) (Fin (n + 1) → Fin r) ℝ}
    (hA : IsBlock (IsPath r n ℓ) A) (B : Matrix (Fin (n + 1) → Fin r) (Fin (n + 1) → Fin r) ℝ) :
    restr ℓ A * restr ℓ B = restr ℓ (A * B) := by
  ext p q
  change ∑ s : {x // IsPath r n ℓ x}, A p.1 s.1 * B s.1 q.1 = ∑ x, A p.1 x * B x q.1
  rw [← Fintype.sum_subtype_add_sum_subtype (IsPath r n ℓ) (fun x => A p.1 x * B x q.1)]
  have : ∑ x : {x // ¬ IsPath r n ℓ x}, A p.1 x.1 * B x.1 q.1 = 0 := by
    apply Finset.sum_eq_zero
    intro z _
    rw [hA p.1 z.1 p.2 z.2, zero_mul]
  rw [this, add_zero]

/-- The generator `bigTL` has no entry from a walk to a sequence that is not a walk. -/
theorem bigTL_isBlock (k : ℕ) (hk : k + 2 ≤ n) (ℓ : ℕ) :
    IsBlock (IsPath r n ℓ) (bigTL r n k hk) := by
  intro p s hp hs
  rw [bigTL_apply]
  by_cases h : ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → p j = s j
  · rw [if_pos h]
    unfold kern
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    apply hs
    obtain ⟨hp0, hpl, hpn, hpstep⟩ := hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← h 0 (by simp)]; exact hp0
    · rw [← h (Fin.last n) (by simp; omega)]; exact hpl
    · intro j
      by_cases hj : (j : ℕ) = k + 1
      · have : j = ⟨k + 1, by omega⟩ := Fin.ext hj
        rw [this]; exact h3.1
      · rw [← h j hj]; exact hpn j
    · intro j
      have e1 : (j.castSucc : ℕ) = j := rfl
      have e2 : (j.succ : ℕ) = j + 1 := rfl
      by_cases hj1 : (j : ℕ) = k
      · -- step from `k` to `k + 1`
        have c1 : j.castSucc = ⟨k, by omega⟩ := Fin.ext (by simp [hj1])
        have c2 : j.succ = ⟨k + 1, by omega⟩ := Fin.ext (by simp [hj1])
        rw [c1, c2]
        rcases h3.2 with h4 | h4
        · right; exact h4
        · left; exact h4
      · by_cases hj2 : (j : ℕ) = k + 1
        · -- step from `k + 1` to `k + 2`
          have c1 : j.castSucc = ⟨k + 1, by omega⟩ := Fin.ext (by simp [hj2])
          have c2 : j.succ = ⟨k + 2, by omega⟩ := Fin.ext (by simp [hj2])
          rw [c1, c2, ← h1]
          exact h3.2
        · rw [← h j.castSucc (by rw [e1]; exact hj2), ← h j.succ (by rw [e2]; omega)]
          exact hpstep j
  · rw [if_neg h]

/-- The matrix `tl` is the restriction of `bigTL` to the walks from `1` to `ℓ`. -/
theorem tl_eq_restr (i : Fin (n - 1)) :
    tl r n ℓ i = restr ℓ (bigTL r n i (by omega)) := by
  ext p q
  exact tl_apply_eq i p q

/-! ### The Temperley–Lieb relations -/

/-- The sum of the weights of the neighbours of a vertex `a` with `0 < a < r` is
`2 cos(π/r)` times the weight of `a`. -/
theorem sum_adj_weight {a : ℕ} (h0 : a ≠ 0) (ha : a < r) :
    ∑ v : Fin r, (if Adj v a then weight r v else 0) = 2 * Real.cos (Real.pi / r) * weight r a := by
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
  rw [Fin.sum_univ_eq_sum_range (fun v => if Adj v (j + 1) then weight r v else 0) r]
  have key : ∀ v ∈ Finset.range r, (if Adj v (j + 1) then weight r v else 0) =
      (if v = j then weight r v else 0) + (if v = j + 2 then weight r v else 0) := by
    intro v _
    by_cases h1 : v = j
    · subst h1
      rw [if_pos rfl, if_neg (show ¬ v = v + 2 by omega), add_zero]
      by_cases hv : v = 0
      · subst hv; simp [weight_zero]
      · rw [if_pos ⟨hv, Or.inl rfl⟩]
    · by_cases h2 : v = j + 2
      · subst h2
        rw [if_neg h1, if_pos rfl, zero_add, if_pos ⟨by omega, Or.inr rfl⟩]
      · rw [if_neg h1, if_neg h2, if_neg, add_zero]
        rintro ⟨_, h3 | h3⟩ <;> omega
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (Finset.mem_range.2 (by omega)), ← weight_add]
  congr 1
  by_cases h : j + 2 < r
  · rw [if_pos (Finset.mem_range.2 h)]
  · rw [if_neg (by simpa using h)]
    have : j + 2 = r := by omega
    rw [this, weight_self]

/-- `√(x y) √(y z) = y √(x z)` for nonnegative `x`, `y`. -/
theorem sqrt_mul_sqrt_mid {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x * y) * Real.sqrt (y * z) = y * Real.sqrt (x * z) := by
  rw [← Real.sqrt_mul (mul_nonneg hx hy)]
  have : x * y * (y * z) = y ^ 2 * (x * z) := by ring
  rw [this, Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy]

/-- The weight of a vertex in `Fin r` is nonnegative. -/
theorem fin_weight_nonneg (v : Fin r) : 0 ≤ weight r v :=
  weight_nonneg v.isLt.le

/-- Evaluating an updated sequence at a position, as natural numbers. -/
theorem update_apply_val (q : Fin (n + 1) → Fin r) {m : ℕ} (hm : m < n + 1) (v : Fin r)
    (j : Fin (n + 1)) :
    Function.update q ⟨m, hm⟩ v j = if (j : ℕ) = m then v else q j := by
  rw [Function.update_apply]
  congr 1
  exact propext Fin.ext_iff

/-- The entry of `bigTL` at a sequence changed in one place. -/
theorem bigTL_apply_update (k : ℕ) (hk : k + 2 ≤ n) {m : ℕ} (hm : m < n + 1)
    (p q : Fin (n + 1) → Fin r) (v : Fin r) :
    bigTL r n k hk p (Function.update q ⟨m, hm⟩ v) =
      if ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → p j = if (j : ℕ) = m then v else q j then
        kern r (if k = m then v else q ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩)
          (if k + 1 = m then v else q ⟨k + 1, by omega⟩)
          (if k + 2 = m then v else q ⟨k + 2, by omega⟩)
      else 0 := by
  rw [bigTL_apply]
  simp only [update_apply_val]
  simp only [apply_ite (fun x : Fin r => (x : ℕ))]

/-- `E² = d E` at sequences whose vertex at the site `k` is not `0`. -/
theorem bigTL_sq_apply (k : ℕ) (hk : k + 2 ≤ n) (p q : Fin (n + 1) → Fin r)
    (hq : (q ⟨k, by omega⟩ : ℕ) ≠ 0) :
    (bigTL r n k hk * bigTL r n k hk) p q =
      2 * Real.cos (Real.pi / r) * bigTL r n k hk p q := by
  have e : (bigTL r n k hk * bigTL r n k hk) p q =
      ∑ v, bigTL r n k hk p (Function.update q ⟨k + 1, by omega⟩ v) * amp r n k hk q v :=
    mul_siteOp_apply _ _ _ _ _
  rw [e]
  simp only [bigTL_apply_update]
  simp only [amp, bigTL_apply]
  simp only [show ¬ k = k + 1 by omega, show ¬ k + 2 = k + 1 by omega, if_false, if_true]
  set a : ℕ := (q ⟨k, by omega⟩ : ℕ) with ha
  set c : ℕ := (q ⟨k + 2, by omega⟩ : ℕ) with hc
  set bp : Fin r := p ⟨k + 1, by omega⟩ with hbp
  set bq : Fin r := q ⟨k + 1, by omega⟩ with hbq
  have ha_lt : a < r := (q ⟨k, by omega⟩).isLt
  have hagree : ∀ v : Fin r, (∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 →
      p j = if (j : ℕ) = k + 1 then v else q j) ↔
        ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → p j = q j := by
    intro v
    constructor
    · intro h j hj; rw [h j hj, if_neg hj]
    · intro h j hj; rw [h j hj, if_neg hj]
  simp only [hagree]
  by_cases h : ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → p j = q j
  · simp only [if_pos h]
    unfold kern
    by_cases hcond : a = c ∧ Adj bp a ∧ Adj bq a
    · rw [if_pos hcond]
      have hterm : ∀ v : Fin r,
          (if a = c ∧ Adj (bp : ℕ) a ∧ Adj (v : ℕ) a then
              Real.sqrt (weight r bp * weight r v) / weight r a else 0) *
            (if a = c ∧ Adj (v : ℕ) a ∧ Adj (bq : ℕ) a then
              Real.sqrt (weight r v * weight r bq) / weight r a else 0) =
          (if Adj (v : ℕ) a then weight r v else 0) *
            (Real.sqrt (weight r bp * weight r bq) / (weight r a * weight r a)) := by
        intro v
        by_cases hv : Adj (v : ℕ) a
        · rw [if_pos ⟨hcond.1, hcond.2.1, hv⟩, if_pos ⟨hcond.1, hv, hcond.2.2⟩, if_pos hv,
            div_mul_div_comm, sqrt_mul_sqrt_mid (fin_weight_nonneg _) (fin_weight_nonneg _)]
          ring
        · rw [if_neg (fun hh => hv hh.2.2), if_neg hv, zero_mul, zero_mul]
      rw [Finset.sum_congr rfl (fun v _ => hterm v), ← Finset.sum_mul, sum_adj_weight hq ha_lt]
      have hpos : weight r a ≠ 0 := (weight_pos hq ha_lt).ne'
      field_simp
    · rw [if_neg hcond, mul_zero]
      apply Finset.sum_eq_zero
      intro v _
      by_cases h1 : a = c ∧ Adj (bp : ℕ) a ∧ Adj (v : ℕ) a
      · rw [if_neg (show ¬ (a = c ∧ Adj (v : ℕ) a ∧ Adj (bq : ℕ) a) from
          fun h3 => hcond ⟨h1.1, h1.2.1, h3.2.2⟩), mul_zero]
      · rw [if_neg h1, zero_mul]
  · simp only [if_neg h, zero_mul, mul_zero, Finset.sum_const_zero]

/-- A sum with a point condition and a further condition collapses to one term. -/
theorem sum_ite_and_mul {β : Type*} [Fintype β] [DecidableEq β] (b : β) (P : Prop) [Decidable P]
    (f g : β → ℝ) :
    ∑ v, (if b = v ∧ P then f v else 0) * g v = if P then f b * g b else 0 := by
  rw [Finset.sum_eq_single b]
  · by_cases hP : P
    · rw [if_pos ⟨rfl, hP⟩, if_pos hP]
    · rw [if_neg (fun h => hP h.2), if_neg hP, zero_mul]
  · intro v _ hv
    rw [if_neg (fun h => hv h.1.symm), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ b) h

/-- Generators at sites that are at least two apart commute, on all sequences. -/
theorem bigTL_comm (k k' : ℕ) (hk : k + 2 ≤ n) (hk' : k' + 2 ≤ n) (h : k + 2 ≤ k') :
    bigTL r n k hk * bigTL r n k' hk' = bigTL r n k' hk' * bigTL r n k hk := by
  ext p q
  have e1 : (bigTL r n k hk * bigTL r n k' hk') p q =
      ∑ v, bigTL r n k hk p (Function.update q ⟨k' + 1, by omega⟩ v) * amp r n k' hk' q v :=
    mul_siteOp_apply _ _ _ _ _
  have e2 : (bigTL r n k' hk' * bigTL r n k hk) p q =
      ∑ v, bigTL r n k' hk' p (Function.update q ⟨k + 1, by omega⟩ v) * amp r n k hk q v :=
    mul_siteOp_apply _ _ _ _ _
  rw [e1, e2]
  simp only [bigTL_apply_update]
  simp only [show ¬ k = k' + 1 by omega, show ¬ k + 1 = k' + 1 by omega,
    show ¬ k + 2 = k' + 1 by omega, show ¬ k' = k + 1 by omega, show ¬ k' + 1 = k + 1 by omega,
    show ¬ k' + 2 = k + 1 by omega, if_false]
  have c1 : ∀ v : Fin r, (∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 →
      p j = if (j : ℕ) = k' + 1 then v else q j) ↔
      (p ⟨k' + 1, by omega⟩ = v ∧
        ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → (j : ℕ) ≠ k' + 1 → p j = q j) := by
    intro v
    constructor
    · intro hh
      refine ⟨?_, fun j hj hj' => ?_⟩
      · have := hh ⟨k' + 1, by omega⟩ (by simp; omega)
        simpa using this
      · rw [hh j hj, if_neg hj']
    · rintro ⟨h1, h2⟩ j hj
      by_cases hj' : (j : ℕ) = k' + 1
      · rw [if_pos hj', ← h1]
        congr 1
        exact Fin.ext hj'
      · rw [if_neg hj']; exact h2 j hj hj'
  have c2 : ∀ v : Fin r, (∀ j : Fin (n + 1), (j : ℕ) ≠ k' + 1 →
      p j = if (j : ℕ) = k + 1 then v else q j) ↔
      (p ⟨k + 1, by omega⟩ = v ∧
        ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → (j : ℕ) ≠ k' + 1 → p j = q j) := by
    intro v
    constructor
    · intro hh
      refine ⟨?_, fun j hj hj' => ?_⟩
      · have := hh ⟨k + 1, by omega⟩ (by simp; omega)
        simpa using this
      · rw [hh j hj', if_neg hj]
    · rintro ⟨h1, h2⟩ j hj
      by_cases hj' : (j : ℕ) = k + 1
      · rw [if_pos hj', ← h1]
        congr 1
        exact Fin.ext hj'
      · rw [if_neg hj']; exact h2 j hj' hj
  simp only [c1, c2, amp]
  rw [sum_ite_and_mul (p ⟨k' + 1, by omega⟩) _ (fun _ => _) (fun v => kern r _ v _ _),
    sum_ite_and_mul (p ⟨k + 1, by omega⟩) _ (fun _ => _) (fun v => kern r _ v _ _)]
  by_cases hP : ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → (j : ℕ) ≠ k' + 1 → p j = q j
  · rw [if_pos hP, if_pos hP, mul_comm]
  · rw [if_neg hP, if_neg hP]

/-- The local amplitude vanishes when the outer vertices differ. -/
theorem kern_eq_zero_of_ne {a b b' c : ℕ} (h : a ≠ c) : kern r a b b' c = 0 := by
  unfold kern
  rw [if_neg (fun hh => h hh.1)]

/-- The local identity behind `E_k E_{k+1} E_k = E_k`. -/
theorem kern_triple {a pm qm c e pm' : ℕ} (hec : Adj e c) (hce : Adj c e)
    (ha0 : a ≠ 0) (har : a < r) (he0 : e ≠ 0) (her : e < r)
    (hpm : pm ≤ r) :
    kern r a pm e pm' * kern r e pm' c e * kern r a e qm c =
      if pm' = c then kern r a pm qm c else 0 := by
  have wa : weight r a ≠ 0 := (weight_pos ha0 har).ne'
  have we : weight r e ≠ 0 := (weight_pos he0 her).ne'
  by_cases h1 : pm' = c
  · subst h1
    rw [if_pos rfl]
    by_cases h2 : a = pm' ∧ Adj pm a ∧ Adj qm a
    · obtain ⟨rfl, h3, h4⟩ := h2
      unfold kern
      rw [if_pos ⟨rfl, h3, hec⟩, if_pos ⟨rfl, hce, hce⟩, if_pos ⟨rfl, hec, h4⟩,
        if_pos ⟨rfl, h3, h4⟩, Real.sqrt_mul_self (weight_nonneg har.le)]
      have := sqrt_mul_sqrt_mid (z := weight r qm) (weight_nonneg hpm) (weight_nonneg her.le)
      field_simp
      rw [mul_comm] at this
      linear_combination this
    · unfold kern
      by_cases h3 : a = pm' ∧ Adj pm a ∧ Adj e a
      · rw [if_neg (show ¬ (a = pm' ∧ Adj e a ∧ Adj qm a) from
          fun h4 => h2 ⟨h3.1, h3.2.1, h4.2.2⟩), mul_zero, if_neg h2]
      · rw [if_neg h3, zero_mul, zero_mul, if_neg h2]
  · rw [if_neg h1]
    by_cases h3 : a = pm'
    · rw [kern_eq_zero_of_ne (a := a) (c := c) (by omega), mul_zero]
    · rw [kern_eq_zero_of_ne (a := a) (c := pm') h3, zero_mul, zero_mul]

/-- The local identity behind `E_{k+1} E_k E_{k+1} = E_{k+1}`. -/
theorem kern_triple' {a pm qm e pm' qm' : ℕ} (haq : Adj a qm) (hqa : Adj qm a)
    (ha0 : a ≠ 0) (har : a < r) (hq0 : qm ≠ 0) (hqr : qm < r)
    (hpm' : pm' ≤ r) :
    kern r pm pm' a e * kern r a pm qm a * kern r qm a qm' e =
      if pm = qm then kern r qm pm' qm' e else 0 := by
  have wa : weight r a ≠ 0 := (weight_pos ha0 har).ne'
  have wq : weight r qm ≠ 0 := (weight_pos hq0 hqr).ne'
  by_cases h1 : pm = qm
  · subst h1
    rw [if_pos rfl]
    by_cases h2 : pm = e ∧ Adj pm' pm ∧ Adj qm' pm
    · obtain ⟨rfl, h3, h4⟩ := h2
      unfold kern
      rw [if_pos ⟨rfl, h3, haq⟩, if_pos ⟨rfl, hqa, hqa⟩, if_pos ⟨rfl, haq, h4⟩,
        if_pos ⟨rfl, h3, h4⟩, Real.sqrt_mul_self (weight_nonneg hqr.le)]
      have := sqrt_mul_sqrt_mid (z := weight r qm') (weight_nonneg hpm') (weight_nonneg har.le)
      field_simp
      rw [mul_comm] at this
      linear_combination this
    · unfold kern
      by_cases h3 : pm = e ∧ Adj pm' pm ∧ Adj a pm
      · rw [if_neg (show ¬ (pm = e ∧ Adj a pm ∧ Adj qm' pm) from
          fun h4 => h2 ⟨h3.1, h3.2.1, h4.2.2⟩), mul_zero, if_neg h2]
      · rw [if_neg h3, zero_mul, zero_mul, if_neg h2]
  · rw [if_neg h1]
    by_cases h3 : pm = e
    · rw [kern_eq_zero_of_ne (a := qm) (c := e) (by omega), mul_zero]
    · rw [kern_eq_zero_of_ne (a := pm) (c := e) h3, zero_mul, zero_mul]

/-- The amplitude at `k + 1` after the site `k + 1` has been updated. -/
theorem amp_succ_update (k : ℕ) (hk : k + 3 ≤ n) (q : Fin (n + 1) → Fin r) (v w : Fin r) :
    amp r n (k + 1) (by omega) (Function.update q ⟨k + 1, by omega⟩ v) w =
      kern r v w (q ⟨k + 2, by omega⟩) (q ⟨k + 3, by omega⟩) := by
  unfold amp
  rw [update_mk_apply, update_mk_apply, update_mk_apply]
  rw [if_pos rfl, if_neg (by omega), if_neg (by omega)]

/-- The amplitude at `k` after the site `k + 2` has been updated. -/
theorem amp_update_succ (k : ℕ) (hk : k + 3 ≤ n) (q : Fin (n + 1) → Fin r) (v w : Fin r) :
    amp r n k (by omega) (Function.update q ⟨k + 2, by omega⟩ v) w =
      kern r (q ⟨k, by omega⟩) w (q ⟨k + 1, by omega⟩) v := by
  unfold amp
  rw [update_mk_apply, update_mk_apply, update_mk_apply]
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl]

/-- The entry of `bigTL` at `k` into a sequence updated at the sites `k + 1` and `k + 2`. -/
theorem bigTL_apply_update₂ (k : ℕ) (hk : k + 3 ≤ n) (p q : Fin (n + 1) → Fin r) (v w : Fin r) :
    bigTL r n k (by omega) p
        (Function.update (Function.update q ⟨k + 1, by omega⟩ v) ⟨k + 2, by omega⟩ w) =
      if p ⟨k + 2, by omega⟩ = w ∧
          ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → (j : ℕ) ≠ k + 2 → p j = q j then
        kern r (q ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩) v w
      else 0 := by
  rw [bigTL_apply_update]
  simp only [update_apply_val, show ¬ k + 2 = k + 1 by omega, show ¬ k = k + 2 by omega,
    show ¬ k = k + 1 by omega, show ¬ k + 1 = k + 2 by omega, if_true, if_false]
  congr 1
  apply propext
  constructor
  · intro hh
    refine ⟨?_, fun j hj hj' => ?_⟩
    · have := hh ⟨k + 2, by omega⟩ (by simp)
      simpa using this
    · rw [hh j hj, if_neg hj', if_neg hj]
  · rintro ⟨h1, h2⟩ j hj
    by_cases hj' : (j : ℕ) = k + 2
    · rw [if_pos hj', ← h1]
      congr 1
      exact Fin.ext hj'
    · rw [if_neg hj', if_neg hj]; exact h2 j hj hj'

/-- The entry of `bigTL` at `k + 1` into a sequence updated at the sites `k + 2` and `k + 1`. -/
theorem bigTL_succ_apply_update₂ (k : ℕ) (hk : k + 3 ≤ n) (p q : Fin (n + 1) → Fin r)
    (v w : Fin r) :
    bigTL r n (k + 1) (by omega) p
        (Function.update (Function.update q ⟨k + 2, by omega⟩ v) ⟨k + 1, by omega⟩ w) =
      if p ⟨k + 1, by omega⟩ = w ∧
          ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → (j : ℕ) ≠ k + 2 → p j = q j then
        kern r w (p ⟨k + 2, by omega⟩) v (q ⟨k + 3, by omega⟩)
      else 0 := by
  rw [bigTL_apply_update]
  simp only [update_apply_val, show ¬ k + 1 + 1 = k + 1 by omega,
    show ¬ k + 1 + 2 = k + 1 by omega, show ¬ k + 1 + 2 = k + 2 by omega,
    show ¬ k + 1 = k + 2 by omega, if_true, if_false]
  congr 1
  apply propext
  constructor
  · intro hh
    refine ⟨?_, fun j hj hj' => ?_⟩
    · have := hh ⟨k + 1, by omega⟩ (by simp)
      simpa using this
    · rw [hh j hj', if_neg hj, if_neg hj']
  · rintro ⟨h1, h2⟩ j hj
    by_cases hj' : (j : ℕ) = k + 1
    · rw [if_pos hj', ← h1]
      congr 1
      exact Fin.ext hj'
    · rw [if_neg hj', if_neg hj]; exact h2 j hj' hj

/-- A walk never visits the vertex `0`, for the predicate `IsPath`. -/
theorem IsPath.val_ne_zero {q : Fin (n + 1) → Fin r} (hq : IsPath r n ℓ q) (j : Fin (n + 1)) :
    (q j : ℕ) ≠ 0 :=
  hq.2.2.1 j

/-- In a walk, the vertex at time `k + 1` is a neighbour of the vertex at time `k`, for
`IsPath`. -/
theorem IsPath.adj_succ {q : Fin (n + 1) → Fin r} (hq : IsPath r n ℓ q) {k : ℕ} (h : k < n) :
    Adj (q ⟨k + 1, by omega⟩) (q ⟨k, by omega⟩) :=
  Path.adj_succ (⟨q, hq⟩ : Path r n ℓ) h

/-- In a walk, the vertex at time `k` is a neighbour of the vertex at time `k + 1`, for
`IsPath`. -/
theorem IsPath.adj_pred {q : Fin (n + 1) → Fin r} (hq : IsPath r n ℓ q) {k : ℕ} (h : k < n) :
    Adj (q ⟨k, by omega⟩) (q ⟨k + 1, by omega⟩) :=
  Path.adj_pred (⟨q, hq⟩ : Path r n ℓ) h

/-- `E_k E_{k+1} E_k = E_k` at columns that are walks. -/
theorem bigTL_triple_apply (k : ℕ) (hk : k + 3 ≤ n) (p q : Fin (n + 1) → Fin r)
    (hq : IsPath r n ℓ q) :
    (bigTL r n k (by omega) * bigTL r n (k + 1) (by omega) * bigTL r n k (by omega)) p q =
      bigTL r n k (by omega) p q := by
  have e1 : (bigTL r n k (by omega) * bigTL r n (k + 1) (by omega) * bigTL r n k (by omega)) p q =
      ∑ v, (bigTL r n k (by omega) * bigTL r n (k + 1) (by omega)) p
        (Function.update q ⟨k + 1, by omega⟩ v) * amp r n k (by omega) q v :=
    mul_siteOp_apply _ _ _ _ _
  have e2 : ∀ x, (bigTL r n k (by omega) * bigTL r n (k + 1) (by omega)) p x =
      ∑ w, bigTL r n k (by omega) p (Function.update x ⟨k + 2, by omega⟩ w) *
        amp r n (k + 1) (by omega) x w :=
    fun x => mul_siteOp_apply _ _ _ _ _
  rw [e1]
  simp only [e2, bigTL_apply_update₂ k hk, amp_succ_update k hk]
  simp only [sum_ite_and_mul (p ⟨k + 2, by omega⟩) _ (fun w : Fin r => kern r _ _ _ w)
    (fun w : Fin r => kern r _ w _ _)]
  -- the sum over `v` has one term, at `v = q (k + 3)`
  rw [Finset.sum_eq_single (q ⟨k + 3, by omega⟩)]
  · rw [bigTL_apply]
    unfold amp
    by_cases hP : ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → (j : ℕ) ≠ k + 2 → p j = q j
    · rw [if_pos hP, kern_triple (hq.adj_succ (by omega : k + 2 < n))
        (hq.adj_pred (by omega : k + 2 < n)) (hq.val_ne_zero _) (q _).isLt (hq.val_ne_zero _)
        (q _).isLt (p _).isLt.le]
      by_cases h1 : (p ⟨k + 2, by omega⟩ : ℕ) = q ⟨k + 2, by omega⟩
      · rw [if_pos h1, if_pos]
        intro j hj
        by_cases hj' : (j : ℕ) = k + 2
        · have : j = ⟨k + 2, by omega⟩ := Fin.ext hj'
          rw [this]; exact Fin.ext h1
        · exact hP j hj hj'
      · rw [if_neg h1, if_neg]
        intro hh
        exact h1 (congrArg Fin.val (hh ⟨k + 2, by omega⟩ (by simp)))
    · rw [if_neg hP, zero_mul, if_neg]
      intro hh
      exact hP fun j hj _ => hh j hj
  · intro v _ hv
    have : kern r v (p ⟨k + 2, by omega⟩) (q ⟨k + 2, by omega⟩) (q ⟨k + 3, by omega⟩) = 0 :=
      kern_eq_zero_of_ne fun h => hv (Fin.ext h)
    rw [this]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `E_{k+1} E_k E_{k+1} = E_{k+1}` at columns that are walks. -/
theorem bigTL_triple_apply' (k : ℕ) (hk : k + 3 ≤ n) (p q : Fin (n + 1) → Fin r)
    (hq : IsPath r n ℓ q) :
    (bigTL r n (k + 1) (by omega) * bigTL r n k (by omega) * bigTL r n (k + 1) (by omega)) p q =
      bigTL r n (k + 1) (by omega) p q := by
  have e1 : (bigTL r n (k + 1) (by omega) * bigTL r n k (by omega) *
        bigTL r n (k + 1) (by omega)) p q =
      ∑ v, (bigTL r n (k + 1) (by omega) * bigTL r n k (by omega)) p
        (Function.update q ⟨k + 2, by omega⟩ v) * amp r n (k + 1) (by omega) q v :=
    mul_siteOp_apply _ _ _ _ _
  have e2 : ∀ x, (bigTL r n (k + 1) (by omega) * bigTL r n k (by omega)) p x =
      ∑ w, bigTL r n (k + 1) (by omega) p (Function.update x ⟨k + 1, by omega⟩ w) *
        amp r n k (by omega) x w :=
    fun x => mul_siteOp_apply _ _ _ _ _
  rw [e1]
  simp only [e2, bigTL_succ_apply_update₂ k hk, amp_update_succ k hk]
  simp only [sum_ite_and_mul (p ⟨k + 1, by omega⟩) _ (fun w : Fin r => kern r w _ _ _)
    (fun w : Fin r => kern r _ w _ _)]
  -- the sum over `v` has one term, at `v = q k`
  rw [Finset.sum_eq_single (q ⟨k, by omega⟩)]
  · rw [bigTL_apply]
    unfold amp
    by_cases hP : ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → (j : ℕ) ≠ k + 2 → p j = q j
    · rw [if_pos hP, kern_triple' (hq.adj_pred (by omega : k < n))
        (hq.adj_succ (by omega : k < n)) (hq.val_ne_zero _) (q _).isLt (hq.val_ne_zero _)
        (q _).isLt (p _).isLt.le]
      by_cases h1 : (p ⟨k + 1, by omega⟩ : ℕ) = q ⟨k + 1, by omega⟩
      · rw [if_pos h1, if_pos]
        intro j hj
        by_cases hj' : (j : ℕ) = k + 1
        · have : j = ⟨k + 1, by omega⟩ := Fin.ext hj'
          rw [this]; exact Fin.ext h1
        · exact hP j hj' hj
      · rw [if_neg h1, if_neg]
        intro hh
        exact h1 (congrArg Fin.val (hh ⟨k + 1, by omega⟩ (by simp)))
    · rw [if_neg hP, zero_mul, if_neg]
      intro hh
      exact hP fun j hj hj' => hh j hj'
  · intro v _ hv
    have : kern r (q ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩) (q ⟨k + 1, by omega⟩) v = 0 :=
      kern_eq_zero_of_ne fun h => hv (Fin.ext h.symm)
    rw [this]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### The relations between the matrices `tl` -/

/-- The kernel of the Temperley–Lieb generators is symmetric in its two middle vertices. -/
theorem kern_symm (a b b' c : ℕ) : kern r a b b' c = kern r a b' b c := by
  unfold kern
  by_cases h : a = c ∧ Adj b a ∧ Adj b' a
  · rw [if_pos h, if_pos ⟨h.1, h.2.2, h.2.1⟩, mul_comm]
  · rw [if_neg h, if_neg (fun hh => h ⟨hh.1, hh.2.2, hh.2.1⟩)]

/-- The matrix `bigTL` is symmetric. -/
theorem bigTL_symm (k : ℕ) (hk : k + 2 ≤ n) (p q : Fin (n + 1) → Fin r) :
    bigTL r n k hk p q = bigTL r n k hk q p := by
  rw [bigTL_apply, bigTL_apply]
  by_cases h : ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → p j = q j
  · rw [if_pos h, if_pos (fun j hj => (h j hj).symm), kern_symm,
      h ⟨k, by omega⟩ (by simp), h ⟨k + 2, by omega⟩ (by simp)]
  · rw [if_neg h, if_neg (fun hh => h fun j hj => (hh j hj).symm)]

/-- The matrices `tl` are symmetric. -/
theorem tl_transpose (i : Fin (n - 1)) : (tl r n ℓ i)ᵀ = tl r n ℓ i := by
  ext p q
  rw [Matrix.transpose_apply, tl_apply_eq, tl_apply_eq, bigTL_symm]

/-- `E_i² = d E_i` with `d = 2 cos(π/r)`. -/
theorem tl_mul_self (i : Fin (n - 1)) :
    tl r n ℓ i * tl r n ℓ i = (2 * Real.cos (Real.pi / r)) • tl r n ℓ i := by
  have hi : (i : ℕ) + 2 ≤ n := by omega
  rw [tl_eq_restr, restr_mul (bigTL_isBlock i hi ℓ)]
  ext p q
  exact bigTL_sq_apply i hi p.1 q.1 (IsPath.val_ne_zero q.2 _)

/-- `E_i E_j = E_j E_i` when `i + 2 ≤ j`. -/
theorem tl_comm_of_add_two_le {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
    tl r n ℓ i * tl r n ℓ j = tl r n ℓ j * tl r n ℓ i := by
  have hi : (i : ℕ) + 2 ≤ n := by omega
  have hj : (j : ℕ) + 2 ≤ n := by omega
  rw [tl_eq_restr, tl_eq_restr, restr_mul (bigTL_isBlock i hi ℓ),
    restr_mul (bigTL_isBlock j hj ℓ), bigTL_comm i j hi hj h]

/-- The matrix `tl` at the position after `i` is the restriction of `bigTL` at `i + 1`. -/
theorem tl_eq_restr_succ {i j : Fin (n - 1)} (h : (j : ℕ) = i + 1) :
    tl r n ℓ j = restr ℓ (bigTL r n (i + 1) (by omega)) := by
  rw [tl_eq_restr]
  have key : ∀ (k : ℕ) (hk : k + 2 ≤ n) (hk' : (i : ℕ) + 1 + 2 ≤ n), k = i + 1 →
      bigTL r n k hk = bigTL r n (i + 1) hk' := by
    intro k hk hk' e
    subst e
    rfl
  rw [key j (by omega) (by omega) h]

/-- `E_i E_j E_i = E_i` when `j = i + 1`. -/
theorem tl_mul_mul_self {i j : Fin (n - 1)} (h : (j : ℕ) = i + 1) :
    tl r n ℓ i * tl r n ℓ j * tl r n ℓ i = tl r n ℓ i := by
  have hi : (i : ℕ) + 3 ≤ n := by omega
  rw [tl_eq_restr_succ h, tl_eq_restr, restr_mul (bigTL_isBlock i (by omega) ℓ),
    restr_mul ((bigTL_isBlock i (by omega) ℓ).mul (bigTL_isBlock (i + 1) (by omega) ℓ))]
  ext p q
  exact bigTL_triple_apply i hi p.1 q.1 q.2

/-- `E_j E_i E_j = E_j` when `j = i + 1`. -/
theorem tl_mul_mul_self' {i j : Fin (n - 1)} (h : (j : ℕ) = i + 1) :
    tl r n ℓ j * tl r n ℓ i * tl r n ℓ j = tl r n ℓ j := by
  have hi : (i : ℕ) + 3 ≤ n := by omega
  rw [tl_eq_restr_succ h, tl_eq_restr, restr_mul (bigTL_isBlock (i + 1) (by omega) ℓ),
    restr_mul ((bigTL_isBlock (i + 1) (by omega) ℓ).mul (bigTL_isBlock i (by omega) ℓ))]
  ext p q
  exact bigTL_triple_apply' i hi p.1 q.1 q.2

/-! ### The number `A` -/

/-- The number `A` is not zero. -/
theorem kauffmanA_ne_zero (r : ℕ) : kauffmanA r ≠ 0 := by
  unfold kauffmanA
  exact mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)

/-- The number `A` has modulus one: its conjugate is its inverse. -/
theorem star_kauffmanA (r : ℕ) : star (kauffmanA r) = (kauffmanA r)⁻¹ := by
  unfold kauffmanA
  rw [mul_inv, Complex.inv_I, ← Complex.exp_neg, Complex.star_def, map_mul, Complex.conj_I,
    ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  congr 2
  ring

/-- `A² + A⁻² = -2 cos(π/r)`. -/
theorem kauffmanA_sq_add_inv_sq (r : ℕ) :
    kauffmanA r ^ 2 + (kauffmanA r)⁻¹ ^ 2 = -((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) := by
  have h1 : kauffmanA r ^ 2 = -Complex.exp (-((Real.pi / r : ℝ) : ℂ) * Complex.I) := by
    unfold kauffmanA
    rw [mul_pow, Complex.I_sq, ← Complex.exp_nat_mul, neg_one_mul]
    congr 2
    push_cast
    ring
  have h2 : (kauffmanA r)⁻¹ ^ 2 = -Complex.exp (((Real.pi / r : ℝ) : ℂ) * Complex.I) := by
    rw [inv_pow, h1, inv_neg, ← Complex.exp_neg]
    congr 2
    ring
  rw [h1, h2]
  push_cast
  rw [Complex.two_cos]
  ring

/-! ### From the Temperley–Lieb relations to the braid relations -/

section Algebra

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- In an algebra, `A E + A⁻¹` and `A F + A⁻¹` satisfy the braid relation as soon as `E`, `F`
satisfy the Temperley–Lieb relations with `d = -A² - A⁻²`. -/
theorem braid_of_temperleyLieb {E F : R} {A d : ℂ} (hA : A ≠ 0) (hd : A ^ 2 + A⁻¹ ^ 2 = -d)
    (hE : E * E = d • E) (hF : F * F = d • F) (h1 : E * F * E = E) (h2 : F * E * F = F) :
    (A • E + A⁻¹ • (1 : R)) * (A • F + A⁻¹ • (1 : R)) * (A • E + A⁻¹ • (1 : R)) =
      (A • F + A⁻¹ • (1 : R)) * (A • E + A⁻¹ • (1 : R)) * (A • F + A⁻¹ • (1 : R)) := by
  have key : ∀ X Y : R, X * X = d • X → X * Y * X = X →
      (A • X + A⁻¹ • (1 : R)) * (A • Y + A⁻¹ • (1 : R)) * (A • X + A⁻¹ • (1 : R)) =
        A⁻¹ • X + A⁻¹ • Y + A • (X * Y + Y * X) + A⁻¹ ^ 3 • (1 : R) := by
    intro X Y hX hXYX
    have hd' : d = -(A ^ 2 + A⁻¹ ^ 2) := by rw [hd, neg_neg]
    have e : (A • X + A⁻¹ • (1 : R)) * (A • Y + A⁻¹ • (1 : R)) * (A • X + A⁻¹ • (1 : R)) =
        A ^ 3 • (X * Y * X) + A • (X * X) + (A * A * A⁻¹) • (X * Y + Y * X) +
          (A * A⁻¹ * A⁻¹ + A * A⁻¹ * A⁻¹) • X + (A * A⁻¹ * A⁻¹) • Y + A⁻¹ ^ 3 • (1 : R) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_add,
        smul_smul, add_smul, mul_assoc]
      match_scalars <;> field_simp
    rw [e, hXYX, hX, hd']
    match_scalars <;> field_simp
    ring
  rw [key E F hE h1, key F E hF h2, add_comm (A⁻¹ • E) (A⁻¹ • F), add_comm (E * F) (F * E)]

/-- `A E + A⁻¹` has inverse `A⁻¹ E + A` when `E² = d E` with `d = -A² - A⁻²`. -/
theorem mul_inv_of_temperleyLieb {E : R} {A d : ℂ} (hA : A ≠ 0) (hd : A ^ 2 + A⁻¹ ^ 2 = -d)
    (hE : E * E = d • E) :
    (A • E + A⁻¹ • (1 : R)) * (A⁻¹ • E + A • (1 : R)) = 1 := by
  have hd' : d = -(A ^ 2 + A⁻¹ ^ 2) := by rw [hd, neg_neg]
  have e : (A • E + A⁻¹ • (1 : R)) * (A⁻¹ • E + A • (1 : R)) =
      (A * A⁻¹) • (E * E) + (A * A + A⁻¹ * A⁻¹) • E + (A⁻¹ * A) • (1 : R) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_add,
      smul_smul, add_smul]
    match_scalars <;> ring
  rw [e, hE, hd']
  match_scalars <;> field_simp
  ring

end Algebra


/-! ### The braid matrices -/

/-- The complexification of a real matrix product. -/
theorem map_ofReal_mul {X : Type*} [Fintype X] (M N : Matrix X X ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- The complexification of a real multiple of a real matrix. -/
theorem map_ofReal_smul {X : Type*} (c : ℝ) (M : Matrix X X ℝ) :
    (c • M).map Complex.ofReal = (c : ℂ) • M.map Complex.ofReal := by
  ext p q
  simp

/-- The complexified `E_i` satisfy `E_i² = d E_i`. -/
theorem tl_map_mul_self (i : Fin (n - 1)) :
    (tl r n ℓ i).map Complex.ofReal * (tl r n ℓ i).map Complex.ofReal =
      ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) • (tl r n ℓ i).map Complex.ofReal := by
  rw [← map_ofReal_mul, tl_mul_self, map_ofReal_smul]

/-- The complexified `E_i` and `E_j` commute when `i + 2 ≤ j`. -/
theorem tl_map_comm_of_add_two_le {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
    (tl r n ℓ i).map Complex.ofReal * (tl r n ℓ j).map Complex.ofReal =
      (tl r n ℓ j).map Complex.ofReal * (tl r n ℓ i).map Complex.ofReal := by
  rw [← map_ofReal_mul, ← map_ofReal_mul, tl_comm_of_add_two_le h]

/-- The complexified matrices satisfy `E_i E_j E_i = E_i` when `j = i + 1`. -/
theorem tl_map_mul_mul_self {i j : Fin (n - 1)} (h : (j : ℕ) = i + 1) :
    (tl r n ℓ i).map Complex.ofReal * (tl r n ℓ j).map Complex.ofReal *
      (tl r n ℓ i).map Complex.ofReal = (tl r n ℓ i).map Complex.ofReal := by
  rw [← map_ofReal_mul, ← map_ofReal_mul, tl_mul_mul_self h]

/-- The complexified matrices satisfy `E_j E_i E_j = E_j` when `j = i + 1`. -/
theorem tl_map_mul_mul_self' {i j : Fin (n - 1)} (h : (j : ℕ) = i + 1) :
    (tl r n ℓ j).map Complex.ofReal * (tl r n ℓ i).map Complex.ofReal *
      (tl r n ℓ j).map Complex.ofReal = (tl r n ℓ j).map Complex.ofReal := by
  rw [← map_ofReal_mul, ← map_ofReal_mul, tl_mul_mul_self' h]

/-- The complexified `E_i` are Hermitian. -/
theorem star_tl_map (i : Fin (n - 1)) :
    star ((tl r n ℓ i).map Complex.ofReal) = (tl r n ℓ i).map Complex.ofReal := by
  ext p q
  rw [Matrix.star_apply, Matrix.map_apply, Matrix.map_apply, Complex.star_def,
    Complex.conj_ofReal, ← Matrix.transpose_apply (tl r n ℓ i) p q, tl_transpose]

/-- Braid matrices at distance at least two commute. -/
theorem braidMatrix_comm_of_add_two_le {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
    braidMatrix r n ℓ i * braidMatrix r n ℓ j = braidMatrix r n ℓ j * braidMatrix r n ℓ i := by
  unfold braidMatrix
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    tl_map_comm_of_add_two_le h]
  module

/-- Adjacent braid matrices satisfy the braid relation. -/
theorem braidMatrix_braid {i j : Fin (n - 1)} (h : (j : ℕ) = i + 1) :
    braidMatrix r n ℓ i * braidMatrix r n ℓ j * braidMatrix r n ℓ i =
      braidMatrix r n ℓ j * braidMatrix r n ℓ i * braidMatrix r n ℓ j :=
  braid_of_temperleyLieb (kauffmanA_ne_zero r) (kauffmanA_sq_add_inv_sq r) (tl_map_mul_self i)
    (tl_map_mul_self j) (tl_map_mul_mul_self h) (tl_map_mul_mul_self' h)

/-- The conjugate transpose of a braid matrix is `A⁻¹ E_i + A`. -/
theorem star_braidMatrix (i : Fin (n - 1)) :
    star (braidMatrix r n ℓ i) =
      (kauffmanA r)⁻¹ • (tl r n ℓ i).map Complex.ofReal + kauffmanA r • 1 := by
  unfold braidMatrix
  rw [star_add, star_smul, star_smul, star_one, star_tl_map, star_kauffmanA, star_inv₀,
    star_kauffmanA, inv_inv]

/-- The braid matrices are unitary. -/
theorem braidMatrix_mul_star (i : Fin (n - 1)) :
    braidMatrix r n ℓ i * star (braidMatrix r n ℓ i) = 1 := by
  rw [star_braidMatrix]
  exact mul_inv_of_temperleyLieb (kauffmanA_ne_zero r) (kauffmanA_sq_add_inv_sq r)
    (tl_map_mul_self i)

/-- The braid matrices lie in the unitary group. -/
theorem braidMatrix_mem_unitaryGroup (i : Fin (n - 1)) :
    braidMatrix r n ℓ i ∈ Matrix.unitaryGroup (Path r n ℓ) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (braidMatrix_mul_star i)

/-! ### Counting walks -/

/-- Removing the last step of a walk gives a walk to the vertex before the last. -/
theorem isPath_init {p : Fin (n + 2) → Fin r} (hp : IsPath r (n + 1) ℓ p) :
    IsPath r n (p (Fin.last n).castSucc) (Fin.init p) := by
  obtain ⟨h0, -, hne, hstep⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h0
  · rfl
  · intro j
    exact hne j.castSucc
  · intro j
    exact hstep j.castSucc

/-- Adding to a walk a step to a neighbour of its endpoint gives a walk. -/
theorem isPath_snoc {q : Fin (n + 1) → Fin r} {m : ℕ} (hq : IsPath r n m q) (x : Fin r)
    (hx : (x : ℕ) ≠ 0) (hstep : m + 1 = x ∨ (x : ℕ) + 1 = m) :
    IsPath r (n + 1) x (Fin.snoc (α := fun _ => Fin r) q x) := by
  obtain ⟨h0, hlast, hne, hst⟩ := hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    rw [this, Fin.snoc_castSucc]
    exact h0
  · rw [Fin.snoc_last]
  · intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [Fin.snoc_last]; exact hx
    · rw [Fin.snoc_castSucc]; exact hne j'
  · intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · have e : (Fin.last n).succ = Fin.last (n + 1) := rfl
      rw [e, Fin.snoc_last, Fin.snoc_castSucc, hlast]
      exact hstep
    · have e : (j'.castSucc).succ = (j'.succ).castSucc := rfl
      rw [e, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hst j'

/-- A walk of `n + 1` steps to `ℓ` is a walk of `n` steps to a neighbour of `ℓ` followed by one
more step: the recursion `|P_{n+1,ℓ}| = |P_{n,ℓ-1}| + |P_{n,ℓ+1}|` as a bijection. -/
def pathSuccEquiv (r n ℓ : ℕ) (h0 : 0 < ℓ) (hr : ℓ < r) :
    Path r (n + 1) ℓ ≃ Path r n (ℓ - 1) ⊕ Path r n (ℓ + 1) where
  toFun p :=
    if h : (p.1 (Fin.last n).castSucc : ℕ) + 1 = ℓ then
      Sum.inl ⟨Fin.init p.1, by
        have := isPath_init p.2
        rwa [show (p.1 (Fin.last n).castSucc : ℕ) = ℓ - 1 by omega] at this⟩
    else
      Sum.inr ⟨Fin.init p.1, by
        have := isPath_init p.2
        have hs := p.2.2.2.2 (Fin.last n)
        have hl : (p.1 (Fin.last n).succ : ℕ) = ℓ := p.2.2.1
        rwa [show (p.1 (Fin.last n).castSucc : ℕ) = ℓ + 1 by omega] at this⟩
  invFun := Sum.elim
    (fun q => ⟨Fin.snoc (α := fun _ => Fin r) q.1 ⟨ℓ, hr⟩,
      isPath_snoc q.2 ⟨ℓ, hr⟩ (by simp; omega) (Or.inl (by simp; omega))⟩)
    (fun q => ⟨Fin.snoc (α := fun _ => Fin r) q.1 ⟨ℓ, hr⟩,
      isPath_snoc q.2 ⟨ℓ, hr⟩ (by simp; omega) (Or.inr (by simp))⟩)
  left_inv p := by
    have hl : p.1 (Fin.last (n + 1)) = ⟨ℓ, hr⟩ := Fin.ext p.2.2.1
    have key : Fin.snoc (α := fun _ => Fin r) (Fin.init p.1) ⟨ℓ, hr⟩ = p.1 := by
      rw [← hl, Fin.snoc_init_self]
    dsimp only
    split
    · exact Subtype.ext key
    · exact Subtype.ext key
  right_inv s := by
    rcases s with q | q
    · have hq : (q.1 (Fin.last n) : ℕ) = ℓ - 1 := q.2.2.1
      have h : ((Fin.snoc (α := fun _ => Fin r) q.1 ⟨ℓ, hr⟩ : Fin (n + 2) → Fin r)
          (Fin.last n).castSucc : ℕ) + 1 = ℓ := by
        rw [Fin.snoc_castSucc, hq]; omega
      dsimp only [Sum.elim_inl]
      split
      · exact congrArg Sum.inl (Subtype.ext (Fin.init_snoc (α := fun _ => Fin r) ⟨ℓ, hr⟩ q.1))
      · rename_i h'
        exact absurd h h'
    · have hq : (q.1 (Fin.last n) : ℕ) = ℓ + 1 := q.2.2.1
      have h : ¬ ((Fin.snoc (α := fun _ => Fin r) q.1 ⟨ℓ, hr⟩ : Fin (n + 2) → Fin r)
          (Fin.last n).castSucc : ℕ) + 1 = ℓ := by
        rw [Fin.snoc_castSucc, hq]; omega
      dsimp only [Sum.elim_inr]
      split
      · rename_i h'
        exact absurd h' h
      · exact congrArg Sum.inr (Subtype.ext (Fin.init_snoc (α := fun _ => Fin r) ⟨ℓ, hr⟩ q.1))

/-- The recursion `|P_{n+1,ℓ}| = |P_{n,ℓ-1}| + |P_{n,ℓ+1}|` for the numbers of walks. -/
theorem card_path_succ (r n ℓ : ℕ) (h0 : 0 < ℓ) (hr : ℓ < r) :
    Fintype.card (Path r (n + 1) ℓ) =
      Fintype.card (Path r n (ℓ - 1)) + Fintype.card (Path r n (ℓ + 1)) := by
  rw [Fintype.card_congr (pathSuccEquiv r n ℓ h0 hr), Fintype.card_sum]


/-! ### The renormalisation -/

/-- With no step there is exactly one walk, the one that stays at the vertex `1`. -/
theorem card_path_zero (r ℓ : ℕ) :
    Fintype.card (Path r 0 ℓ) = if ℓ = 1 ∧ 1 < r then 1 else 0 := by
  by_cases h : ℓ = 1 ∧ 1 < r
  · rw [if_pos h]
    obtain ⟨rfl, hr⟩ := h
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨fun _ => ⟨1, hr⟩, rfl, rfl, fun _ => by simp, fun j => j.elim0⟩, fun y => ?_⟩
    apply Subtype.ext
    funext j
    apply Fin.ext
    have : j = 0 := Fin.ext (by have := j.isLt; omega)
    rw [this]
    exact y.2.1
  · rw [if_neg h, Fintype.card_eq_zero_iff]
    refine ⟨fun p => h ?_⟩
    have h1 : (p.1 0 : ℕ) = 1 := p.2.1
    have h2 : (p.1 (Fin.last 0) : ℕ) = ℓ := p.2.2.1
    have h3 := (p.1 0).isLt
    have e : Fin.last 0 = 0 := rfl
    rw [e] at h2
    omega

/-- No walk ends at the vertex `0`. -/
theorem card_path_end_zero (r n : ℕ) : Fintype.card (Path r n 0) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun p => p.2.2.2.1 (Fin.last n) p.2.2.1⟩

/-- No walk ends at a vertex `ℓ ≥ r`. -/
theorem card_path_of_le {r ℓ : ℕ} (n : ℕ) (h : r ≤ ℓ) : Fintype.card (Path r n ℓ) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun p => ?_⟩
  have h2 : (p.1 (Fin.last n) : ℕ) = ℓ := p.2.2.1
  have h3 := (p.1 (Fin.last n)).isLt
  omega

/-- From three steps on there are at least two walks to the vertex `1` or to the vertex `2`,
as soon as the graph has the vertices `1`, `2`, `3`. -/
theorem two_le_card_path_one_or_two {r : ℕ} (hr : 4 ≤ r) (n : ℕ) (hn : 3 ≤ n) :
    2 ≤ Fintype.card (Path r n 1) ∨ 2 ≤ Fintype.card (Path r n 2) := by
  induction n, hn using Nat.le_induction with
  | base =>
    right
    have h01 := card_path_zero r 1
    rw [if_pos ⟨rfl, by omega⟩] at h01
    have h12 := card_path_succ r 0 2 (by omega) (by omega)
    have h21 := card_path_succ r 1 1 (by omega) (by omega)
    have h23 := card_path_succ r 1 3 (by omega) (by omega)
    have h32 := card_path_succ r 2 2 (by omega) (by omega)
    simp only [Nat.reduceAdd, Nat.reduceSub] at h12 h21 h23 h32
    omega
  | succ n _ ih =>
    rcases ih with h | h
    · right
      have := card_path_succ r n 2 (by omega) (by omega)
      simp only [Nat.reduceAdd, Nat.reduceSub] at this
      omega
    · left
      have := card_path_succ r n 1 (by omega) (by omega)
      simp only [Nat.reduceAdd, Nat.reduceSub] at this
      omega

/-- One step of the recursion for weighted counts of walks: if `c'` is obtained from `c` by
summing over the two neighbours, then the sum of `c'` against the weights is `2 cos(π/r)` times
that of `c`. -/
theorem sum_weight_step (r : ℕ) (c c' : ℕ → ℝ) (hc0 : c 0 = 0) (hcr : ∀ m, r ≤ m → c m = 0)
    (hc' : ∀ ℓ, 0 < ℓ → ℓ < r → c' ℓ = c (ℓ - 1) + c (ℓ + 1)) :
    ∑ ℓ ∈ Finset.range r, weight r ℓ * c' ℓ =
      2 * Real.cos (Real.pi / r) * ∑ ℓ ∈ Finset.range r, weight r ℓ * c ℓ := by
  have hA : ∑ ℓ ∈ Finset.range r, (if ℓ = 0 then 0 else weight r ℓ * c (ℓ - 1)) =
      ∑ m ∈ Finset.range r, weight r (m + 1) * c m := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [Finset.sum_range_succ', Finset.sum_range_succ (fun m => weight (r' + 1) (m + 1) * c m),
        weight_self]
      simp
  have hB : ∑ ℓ ∈ Finset.range r, weight r ℓ * c (ℓ + 1) =
      ∑ m ∈ Finset.range r, (if m = 0 then 0 else weight r (m - 1) * c m) := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [Finset.sum_range_succ' (fun m => if m = 0 then 0 else weight (r' + 1) (m - 1) * c m),
        Finset.sum_range_succ (fun m => weight (r' + 1) m * c (m + 1)), hcr (r' + 1) le_rfl]
      simp
  have hsplit : ∑ ℓ ∈ Finset.range r, weight r ℓ * c' ℓ =
      ∑ ℓ ∈ Finset.range r, (if ℓ = 0 then 0 else weight r ℓ * c (ℓ - 1)) +
        ∑ ℓ ∈ Finset.range r, weight r ℓ * c (ℓ + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    rw [Finset.mem_range] at hℓ
    rcases Nat.eq_zero_or_pos ℓ with rfl | h0
    · simp [weight_zero]
    · rw [if_neg (by omega), hc' ℓ h0 hℓ]
      ring
  rw [hsplit, hA, hB, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · simp [hc0]
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [if_neg (by omega), Nat.add_sub_cancel]
    have := weight_add r m'
    linear_combination c (m' + 1) * this

/-- The renormalisation of the path model is `N = d^n sin(π/r)` with `d = 2 cos(π/r)`. -/
theorem normFactor_eq (r n : ℕ) :
    normFactor r n = (2 * Real.cos (Real.pi / r)) ^ n * Real.sin (Real.pi / r) := by
  induction n with
  | zero =>
    unfold normFactor
    simp only [card_path_zero, pow_zero, one_mul]
    rcases Nat.lt_or_ge 1 r with hr | hr
    · rw [Finset.sum_eq_single 1]
      · simp [hr, weight]
      · intro ℓ _ hℓ
        simp [hℓ]
      · intro h
        exact absurd (Finset.mem_range.mpr hr) h
    · rw [Finset.sum_eq_zero]
      · obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
        · simp
        · simp
      · intro ℓ _
        simp [not_lt.mpr hr]
  | succ n ih =>
    unfold normFactor at ih ⊢
    rw [sum_weight_step r (fun ℓ => (Fintype.card (Path r n ℓ) : ℝ))
      (fun ℓ => (Fintype.card (Path r (n + 1) ℓ) : ℝ))]
    · rw [ih]; ring
    · simp [card_path_end_zero]
    · intro m hm
      simp [card_path_of_le n hm]
    · intro ℓ h0 hr
      rw [card_path_succ r n ℓ h0 hr]
      push_cast
      ring

/-! ### The case `r = 4` -/

/-- For `r = 4` the weights of the vertices `1, 2, 3` are `√2/2, 1, √2/2`. -/
theorem weight_four_eq :
    weight 4 1 = Real.sqrt 2 / 2 ∧ weight 4 2 = 1 ∧ weight 4 3 = Real.sqrt 2 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold weight
    rw [show Real.pi * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 4 by push_cast; ring]
    exact Real.sin_pi_div_four
  · unfold weight
    rw [show Real.pi * ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring]
    exact Real.sin_pi_div_two
  · unfold weight
    rw [show Real.pi * ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi - Real.pi / 4 by push_cast; ring,
      Real.sin_pi_sub]
    exact Real.sin_pi_div_four

/-- For `r = 4` the loop value is `d = √2`, as a complex number. -/
theorem two_cos_pi_div_four :
    ((2 * Real.cos (Real.pi / ((4 : ℕ) : ℝ)) : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
  congr 1
  rw [show Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 4 by push_cast; ring, Real.cos_pi_div_four]
  ring

/-- The diagonal entry of `tl` at a walk `q` that is at the same vertex `z` after `i` and after
`i + 2` steps and at `b` in between is `λ_b / λ_z`. -/
theorem tl_diag {r n ℓ : ℕ} (i : Fin (n - 1)) (q : Path r n ℓ)
    (h : q.vertex i = q.vertex (i + 2)) :
    tl r n ℓ i q q = weight r (q.vertex (i + 1)) / weight r (q.vertex i) := by
  have hi : (i : ℕ) + 1 < n + 1 := by omega
  unfold tl
  rw [if_pos ⟨fun _ _ => rfl, h⟩, Real.sqrt_mul_self]
  rw [q.vertex_eq hi]
  exact weight_nonneg (q.val_lt _).le

/-- The column of `tl` at a walk that is at different vertices after `i` and after `i + 2` steps
is zero. -/
theorem tl_eq_zero_of_vertex_ne {r n ℓ : ℕ} (i : Fin (n - 1)) (p q : Path r n ℓ)
    (h : q.vertex i ≠ q.vertex (i + 2)) : tl r n ℓ i p q = 0 := by
  unfold tl
  rw [if_neg fun hh => h hh.2]

/-- For `r = 4` there is one walk of two steps from `1` to `1`. -/
theorem subsingleton_path_four_two_one : Subsingleton (Path 4 2 1) :=
  Fintype.card_le_one_iff_subsingleton.mp (by decide)

/-- For `r = 4` the walk of two steps from `1` to `1` is `1, 2, 1`. -/
theorem vertex_path_four_two_one (q : Path 4 2 1) :
    q.vertex 0 = 1 ∧ q.vertex 1 = 2 ∧ q.vertex 2 = 1 := by
  have h0 : q.vertex 0 = (q.1 ⟨0, by norm_num⟩ : ℕ) := q.vertex_eq _
  have h1 : q.vertex 1 = (q.1 ⟨1, by norm_num⟩ : ℕ) := q.vertex_eq _
  have h2 : q.vertex 2 = (q.1 ⟨2, by norm_num⟩ : ℕ) := q.vertex_eq _
  have e0 : (q.1 ⟨0, by norm_num⟩ : ℕ) = 1 := q.2.1
  have e2 : (q.1 ⟨2, by norm_num⟩ : ℕ) = 1 := q.2.2.1
  have s := q.step (k := 0) (by norm_num)
  have ne := q.val_ne_zero ⟨1, by norm_num⟩
  rw [h0, h1, h2]
  refine ⟨e0, ?_, e2⟩
  change (q.1 ⟨0, _⟩ : ℕ) + 1 = (q.1 ⟨1, _⟩ : ℕ) ∨ (q.1 ⟨1, _⟩ : ℕ) + 1 = (q.1 ⟨0, _⟩ : ℕ) at s
  omega

/-- For `r = 4` the generator `tl` on the walks of two steps from `1` to `1` is `√2`. -/
theorem tl_four_two_one_apply (p q : Path 4 2 1) : tl 4 2 1 0 p q = Real.sqrt 2 := by
  have hs := subsingleton_path_four_two_one
  obtain rfl : p = q := Subsingleton.elim _ _
  have hv := vertex_path_four_two_one p
  have e0 : ((0 : Fin (2 - 1)) : ℕ) = 0 := rfl
  rw [tl_diag _ _ (by rw [e0, hv.1, hv.2.2]), e0, hv.1, hv.2.1, weight_four_eq.1,
    weight_four_eq.2.1]
  have : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num)]

/-- For `r = 4` the braid matrix on the walks of two steps from `1` to `1` is `-A³`. -/
theorem braidMatrix_four_two_one_eq :
    braidMatrix 4 2 1 0 = (-kauffmanA 4 ^ 3) • (1 : Matrix (Path 4 2 1) (Path 4 2 1) ℂ) := by
  have hs := subsingleton_path_four_two_one
  ext p q
  obtain rfl : p = q := Subsingleton.elim _ _
  have hd := kauffmanA_sq_add_inv_sq 4
  rw [two_cos_pi_div_four] at hd
  have hA := kauffmanA_ne_zero 4
  unfold braidMatrix
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
    tl_four_two_one_apply, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) = -(kauffmanA 4 ^ 2 + (kauffmanA 4)⁻¹ ^ 2) := by
    rw [hd, neg_neg]
  rw [h2]
  field_simp
  ring

/-- For `r = 4` the generator `tl` vanishes on the walks of two steps from `1` to `3`. -/
theorem tl_four_two_three_eq : tl 4 2 3 0 = 0 := by
  ext p q
  have h0 : q.vertex 0 = (q.1 ⟨0, by norm_num⟩ : ℕ) := q.vertex_eq _
  have h2 : q.vertex 2 = (q.1 ⟨2, by norm_num⟩ : ℕ) := q.vertex_eq _
  have e0 : (q.1 ⟨0, by norm_num⟩ : ℕ) = 1 := q.2.1
  have e2 : (q.1 ⟨2, by norm_num⟩ : ℕ) = 3 := q.2.2.1
  have e : ((0 : Fin (2 - 1)) : ℕ) = 0 := rfl
  apply tl_eq_zero_of_vertex_ne
  rw [e, h0, h2, e0, e2]
  omega

/-- For `r = 4` the braid matrix on the walks of two steps from `1` to `3` is `A⁻¹`. -/
theorem braidMatrix_four_two_three_eq :
    braidMatrix 4 2 3 0 = (kauffmanA 4)⁻¹ • (1 : Matrix (Path 4 2 3) (Path 4 2 3) ℂ) := by
  unfold braidMatrix
  rw [tl_four_two_three_eq]
  simp


/-! ### Three strands: the image is not abelian -/

/-- For `r = 4` a walk of three steps from `1` to `2` is `1, 2, 1, 2` or `1, 2, 3, 2`. -/
theorem vertex_path_four_three_two (s : Path 4 3 2) :
    s.vertex 0 = 1 ∧ s.vertex 1 = 2 ∧ (s.vertex 2 = 1 ∨ s.vertex 2 = 3) ∧ s.vertex 3 = 2 := by
  have h0 : s.vertex 0 = (s.1 ⟨0, by norm_num⟩ : ℕ) := s.vertex_eq _
  have h1 : s.vertex 1 = (s.1 ⟨1, by norm_num⟩ : ℕ) := s.vertex_eq _
  have h2 : s.vertex 2 = (s.1 ⟨2, by norm_num⟩ : ℕ) := s.vertex_eq _
  have h3 : s.vertex 3 = (s.1 ⟨3, by norm_num⟩ : ℕ) := s.vertex_eq _
  have e0 : (s.1 ⟨0, by norm_num⟩ : ℕ) = 1 := s.2.1
  have e3 : (s.1 ⟨3, by norm_num⟩ : ℕ) = 2 := s.2.2.1
  have s0 := s.step (k := 0) (by norm_num)
  have s1 := s.step (k := 1) (by norm_num)
  have n1 := s.val_ne_zero ⟨1, by norm_num⟩
  have n2 := s.val_ne_zero ⟨2, by norm_num⟩
  have l2 := s.val_lt ⟨2, by norm_num⟩
  rw [h0, h1, h2, h3]
  change (s.1 ⟨0, _⟩ : ℕ) + 1 = (s.1 ⟨1, _⟩ : ℕ) ∨ (s.1 ⟨1, _⟩ : ℕ) + 1 = (s.1 ⟨0, _⟩ : ℕ) at s0
  change (s.1 ⟨1, _⟩ : ℕ) + 1 = (s.1 ⟨2, _⟩ : ℕ) ∨ (s.1 ⟨2, _⟩ : ℕ) + 1 = (s.1 ⟨1, _⟩ : ℕ) at s1
  omega

/-- For `r = 4` and three strands the two generators `tl` on the walks from `1` to `2` are
different: on the walk `1, 2, 3, 2` the first has the diagonal entry `0` and the second
`√2 / 2`. -/
theorem tl_four_three_two_ne : tl 4 3 2 0 ≠ tl 4 3 2 1 := by
  intro h
  obtain ⟨q, hq⟩ : ∃ q : Path 4 3 2, q.1 = ![1, 2, 3, 2] := ⟨⟨![1, 2, 3, 2], by decide⟩, rfl⟩
  have hv := vertex_path_four_three_two q
  have h2 : q.vertex 2 = 3 := by
    rw [q.vertex_eq (by norm_num : 2 < 3 + 1), hq]
    rfl
  have e0 : ((0 : Fin (3 - 1)) : ℕ) = 0 := rfl
  have e1 : ((1 : Fin (3 - 1)) : ℕ) = 1 := rfl
  have z : tl 4 3 2 0 q q = 0 := by
    apply tl_eq_zero_of_vertex_ne
    rw [e0, hv.1, h2]
    omega
  have w : tl 4 3 2 1 q q = Real.sqrt 2 / 2 := by
    rw [tl_diag _ _ (by rw [e1, hv.2.1, hv.2.2.2]), e1, hv.2.1, h2, weight_four_eq.2.1,
      weight_four_eq.2.2, div_one]
  rw [h, w] at z
  have : Real.sqrt 2 / 2 ≠ 0 := by positivity
  exact this z

/-- Two idempotent-like elements `E`, `F` with `E² = d E`, `F² = d F`, `E F E = E` and
`F E F = F` that commute are equal. -/
theorem eq_of_commute_of_temperleyLieb {R : Type*} [Ring R] [Algebra ℂ R] {E F : R} {d : ℂ}
    (hE : E * E = d • E) (hF : F * F = d • F) (h1 : E * F * E = E) (h2 : F * E * F = F)
    (hc : E * F = F * E) : E = F := by
  have e1 : E = d • (F * E) := by
    calc E = E * F * E := h1.symm
      _ = F * (E * E) := by rw [hc, mul_assoc]
      _ = d • (F * E) := by rw [hE, mul_smul_comm]
  have e2 : F = d • (F * E) := by
    calc F = F * E * F := h2.symm
      _ = F * F * E := by rw [mul_assoc, hc, ← mul_assoc]
      _ = d • (F * E) := by rw [hF, smul_mul_assoc]
  rw [e1, ← e2]

/-- For `r = 4` the two braid matrices on the walks of three steps from `1` to `2` do not
commute. -/
theorem braidMatrix_four_three_two_not_commute :
    braidMatrix 4 3 2 0 * braidMatrix 4 3 2 1 ≠ braidMatrix 4 3 2 1 * braidMatrix 4 3 2 0 := by
  intro h
  have hA := kauffmanA_ne_zero 4
  have h01 : ((1 : Fin (3 - 1)) : ℕ) = ((0 : Fin (3 - 1)) : ℕ) + 1 := rfl
  have hc : (tl 4 3 2 0).map Complex.ofReal * (tl 4 3 2 1).map Complex.ofReal =
      (tl 4 3 2 1).map Complex.ofReal * (tl 4 3 2 0).map Complex.ofReal := by
    unfold braidMatrix at h
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul] at h
    have h' : (kauffmanA 4 * kauffmanA 4) •
        ((tl 4 3 2 0).map Complex.ofReal * (tl 4 3 2 1).map Complex.ofReal -
          (tl 4 3 2 1).map Complex.ofReal * (tl 4 3 2 0).map Complex.ofReal) = 0 := by
      rw [smul_sub, sub_eq_zero, ← smul_smul, ← smul_smul]
      linear_combination (norm := module) h
    rcases smul_eq_zero.mp h' with h0 | h0
    · exact absurd h0 (mul_ne_zero hA hA)
    · exact sub_eq_zero.mp h0
  have heq := eq_of_commute_of_temperleyLieb (tl_map_mul_self (r := 4) (n := 3) (ℓ := 2) 0)
    (tl_map_mul_self (r := 4) (n := 3) (ℓ := 2) 1) (tl_map_mul_mul_self h01)
    (tl_map_mul_mul_self' h01) hc
  apply tl_four_three_two_ne
  ext p q
  have := congrFun (congrFun heq p) q
  rw [Matrix.map_apply, Matrix.map_apply] at this
  exact Complex.ofReal_injective this

/-! ### Two strands: a braid in the kernel -/

/-- For `r = 4` the number `A` is a sixteenth root of unity. -/
theorem kauffmanA_four_pow_sixteen : kauffmanA 4 ^ 16 = 1 := by
  unfold kauffmanA
  rw [mul_pow, ← Complex.exp_nat_mul,
    show ((16 : ℕ) : ℂ) * (-((Real.pi / (2 * ((4 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) =
      -(2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one,
    show (16 : ℕ) = 4 * 4 from rfl, pow_mul, Complex.I_pow_four, one_pow]

/-- For `r = 4` and two strands the sixteenth power of the braid matrix is the identity, on
every sector. -/
theorem braidMatrix_four_two_pow_sixteen (ℓ : ℕ) : braidMatrix 4 2 ℓ 0 ^ 16 = 1 := by
  have hA := kauffmanA_ne_zero 4
  have h16 := kauffmanA_four_pow_sixteen
  by_cases h1 : ℓ = 1
  · subst h1
    rw [braidMatrix_four_two_one_eq, smul_pow, one_pow,
      show (-kauffmanA 4 ^ 3) ^ 16 = (kauffmanA 4 ^ 16) ^ 3 by ring, h16, one_pow, one_smul]
  by_cases h3 : ℓ = 3
  · subst h3
    rw [braidMatrix_four_two_three_eq, smul_pow, one_pow, inv_pow, h16, inv_one, one_smul]
  have hempty : IsEmpty (Path 4 2 ℓ) := by
    rw [← Fintype.card_eq_zero_iff]
    rcases Nat.lt_or_ge ℓ 4 with hl | hl
    · obtain rfl | rfl : ℓ = 0 ∨ ℓ = 2 := by omega
      · exact card_path_end_zero 4 2
      · decide
    · exact card_path_of_le 2 hl
  exact Subsingleton.elim _ _

end JonesRep
