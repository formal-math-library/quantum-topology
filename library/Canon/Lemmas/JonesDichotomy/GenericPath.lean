import Canon.Lemmas.JonesRep.PathModel

/-!
# The path model at a generic loop value: the Temperley–Lieb relations

The path model of Aharonov, Jones and Landau lives on the walks on a line graph, with weights
`sin(π j / r)` that are tied to the root of unity `e^{2πi/r}`. The same walks carry a
representation of the Temperley–Lieb algebra for every loop value `δ` of a field, as long as the
weights `λ_0 = 0`, `λ_1 = 1`, `λ_{j+2} = δ λ_{j+1} - λ_j` do not vanish at the vertices that the
walks visit. This file defines the matrices of the generators in the basis of walks, without
square roots, and proves the relations.

* `JonesRep.Generic.weight δ j`: the weight `λ_j` of the vertex `j`.
* `JonesRep.Generic.tl δ r n ℓ i`: the matrix of the generator `e_i` on the walks of `n` steps
  from the vertex `1` to the vertex `ℓ` (`JonesRep.Path r n ℓ`): from a walk `q` with equal
  vertices `z` before and after the place `i + 1` to the walk `p` that agrees with `q` away from
  that place, the entry is `λ_a / λ_z`, where `a` is the vertex of `p` at the place.
* `JonesRep.Generic.tl_mul_self`, `JonesRep.Generic.tl_mul_mul_self`,
  `JonesRep.Generic.tl_mul_mul_self'`, `JonesRep.Generic.tl_comm_of_add_two_le`: the relations
  `e_i e_i = δ e_i`, `e_i e_j e_i = e_i` for neighbours and `e_i e_j = e_j e_i` otherwise, when
  the walks have fewer than `r` steps and the weights of the vertices `1, …, r - 1` do not
  vanish.

As for the model at a root of unity, the proofs work with matrices on all sequences of vertices
(`JonesRep.Generic.bigTL`), where a generator changes a single site, and then restrict to walks
(`JonesRep.Generic.restr`).
-/

namespace JonesRep.Generic

open Matrix

variable {K : Type*} [Field K] {r n ℓ : ℕ}

/-! ### The weights -/

/-- The weight `λ_j` of the vertex `j` at the loop value `δ`: `λ_0 = 0`, `λ_1 = 1` and
`λ_{j+2} = δ λ_{j+1} - λ_j`. For `δ = -A² - A⁻²` it is `(-1) ^ (j + 1)` times the quantum integer
`(A ^ (2j) - A ^ (-2j)) / (A² - A⁻²)`. -/
def weight (δ : K) : ℕ → K
  | 0 => 0
  | 1 => 1
  | j + 2 => δ * weight δ (j + 1) - weight δ j

/-- The weight of the vertex `0` vanishes. -/
theorem weight_zero (δ : K) : weight δ 0 = 0 := by
  unfold weight
  rfl

/-- The weight of the vertex `1` is one. -/
theorem weight_one (δ : K) : weight δ 1 = 1 := by
  unfold weight
  rfl

/-- The recursion of the weights: `λ_j + λ_{j+2} = δ λ_{j+1}`, so the weights form an
eigenvector of the half line with eigenvalue `δ`. -/
theorem weight_add (δ : K) (j : ℕ) : weight δ j + weight δ (j + 2) = δ * weight δ (j + 1) := by
  have h : weight δ (j + 2) = δ * weight δ (j + 1) - weight δ j := by
    conv_lhs => unfold weight
  rw [h]
  ring

/-- The weight of the vertex `2` is the loop value. -/
theorem weight_two (δ : K) : weight δ 2 = δ := by
  have h := weight_add δ 0
  rwa [weight_zero, zero_add, weight_one, mul_one] at h

/-! ### Walks -/

/-- A walk from the vertex `1` has not climbed above the vertex `j + 1` after `j` steps. -/
theorem isPath_val_le {q : Fin (n + 1) → Fin r} (hq : IsPath r n ℓ q) :
    ∀ (j : ℕ) (hj : j < n + 1), (q ⟨j, hj⟩ : ℕ) ≤ j + 1 := by
  intro j
  induction j with
  | zero =>
    intro hj
    have h0 : (q 0 : ℕ) = 1 := hq.1
    have e : (⟨0, hj⟩ : Fin (n + 1)) = 0 := rfl
    rw [e, h0]
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hq.2.2.2 ⟨j, by omega⟩
    have c1 : (⟨j, by omega⟩ : Fin n).castSucc = (⟨j, by omega⟩ : Fin (n + 1)) := rfl
    have c2 : (⟨j, by omega⟩ : Fin n).succ = (⟨j + 1, hj⟩ : Fin (n + 1)) := rfl
    rw [c1, c2] at h2
    omega

/-! ### Operators that change one site -/

section SiteOp

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

/-- The matrix on configurations `ι → α` that changes the value at the site `m` only, with
amplitude `κ q v` from `q` to the configuration `Function.update q m v`. -/
def siteOp (m : ι) (κ : (ι → α) → α → K) : Matrix (ι → α) (ι → α) K :=
  fun p q => if ∀ j, j ≠ m → p j = q j then κ q (p m) else 0

/-- The entry of a site operator from `q` to `q` with the value at `m` replaced by `v`. -/
theorem siteOp_update (m : ι) (κ : (ι → α) → α → K) (q : ι → α) (v : α) :
    siteOp m κ (Function.update q m v) q = κ q v := by
  unfold siteOp
  rw [if_pos]
  · simp
  · intro j hj
    simp [Function.update_of_ne hj]

/-- Multiplying on the right by a site operator sums over the values at that site. -/
theorem mul_siteOp_apply [Fintype α] (A : Matrix (ι → α) (ι → α) K) (m : ι)
    (κ : (ι → α) → α → K) (p q : ι → α) :
    (A * siteOp m κ) p q = ∑ v, A p (Function.update q m v) * κ q v := by
  rw [Matrix.mul_apply, sum_eq_sum_update q m]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [siteOp_update]
  · intro x hx
    simp [siteOp, hx]

end SiteOp

/-! ### The generators on all sequences -/

/-- The local amplitude of the Temperley–Lieb generator: `λ_b / λ_a` when the outer vertices
`a`, `c` agree and the new middle vertex `b` and the old one `b'` are neighbours of `a`, and `0`
otherwise. -/
def kern (δ : K) (a b b' c : ℕ) : K :=
  if a = c ∧ Adj b a ∧ Adj b' a then weight δ b / weight δ a else 0

/-- The amplitude with which the generator at the sites `k, k + 1, k + 2` changes the middle
vertex of the sequence `q` to `v`. -/
def amp (δ : K) (r n k : ℕ) (hk : k + 2 ≤ n) (q : Fin (n + 1) → Fin r) (v : Fin r) : K :=
  kern δ (q ⟨k, by omega⟩) v (q ⟨k + 1, by omega⟩) (q ⟨k + 2, by omega⟩)

/-- The Temperley–Lieb generator at the sites `k, k + 1, k + 2` as a matrix on all sequences
of `n + 1` vertices. -/
def bigTL (δ : K) (r n k : ℕ) (hk : k + 2 ≤ n) :
    Matrix (Fin (n + 1) → Fin r) (Fin (n + 1) → Fin r) K :=
  siteOp ⟨k + 1, by omega⟩ (amp δ r n k hk)

/-- The matrix of the Temperley–Lieb generator `e_i` of the generic path model, in the basis of
the walks of `n` steps from the vertex `1` to the vertex `ℓ` on the line graph with vertices
`1, …, r - 1`. Its entry at two walks `p`, `q` vanishes unless they agree away from the position
`i + 1` and `q` visits the same vertex `z` at the positions `i` and `i + 2`; in that case the
entry is `λ_a / λ_z`, where `a` is the vertex of `p` at the position `i + 1`. -/
def tl (δ : K) (r n ℓ : ℕ) (i : Fin (n - 1)) : Matrix (Path r n ℓ) (Path r n ℓ) K :=
  fun p q =>
    if (∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j) ∧ q.vertex i = q.vertex (i + 2) then
      weight δ (p.vertex (i + 1)) / weight δ (q.vertex i)
    else 0

variable {δ : K}

/-- The entries of `bigTL`, with the agreement condition stated on natural numbers. -/
theorem bigTL_apply (k : ℕ) (hk : k + 2 ≤ n) (p q : Fin (n + 1) → Fin r) :
    bigTL δ r n k hk p q = if ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → p j = q j then
      kern δ (q ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩) (q ⟨k + 1, by omega⟩) (q ⟨k + 2, by omega⟩)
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
    tl δ r n ℓ i p q = bigTL δ r n i (by omega) p.1 q.1 := by
  have hi : (i : ℕ) + 2 ≤ n := by omega
  rw [bigTL_apply]
  unfold tl
  by_cases h : ∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j
  · rw [if_pos h]
    rw [q.vertex_eq (by omega : (i : ℕ) < n + 1), q.vertex_eq (by omega : (i : ℕ) + 2 < n + 1),
      p.vertex_eq (by omega : (i : ℕ) + 1 < n + 1)]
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
def IsBlock {X : Type*} (P : X → Prop) (A : Matrix X X K) : Prop :=
  ∀ x y, P x → ¬ P y → A x y = 0

/-- A product of block matrices is a block matrix. -/
theorem IsBlock.mul {X : Type*} [Fintype X] {P : X → Prop} {A B : Matrix X X K}
    (hA : IsBlock P A) (hB : IsBlock P B) : IsBlock P (A * B) := by
  intro x y hx hy
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : P z
  · rw [hB z y hz hy, mul_zero]
  · rw [hA x z hx hz, zero_mul]

/-- The restriction of a matrix on all sequences to the walks from `1` to `ℓ`. -/
def restr (ℓ : ℕ) (A : Matrix (Fin (n + 1) → Fin r) (Fin (n + 1) → Fin r) K) :
    Matrix (Path r n ℓ) (Path r n ℓ) K :=
  fun p q => A p.1 q.1

/-- Restriction to walks is multiplicative on matrices that do not leave the walks. -/
theorem restr_mul {A : Matrix (Fin (n + 1) → Fin r) (Fin (n + 1) → Fin r) K}
    (hA : IsBlock (IsPath r n ℓ) A) (B : Matrix (Fin (n + 1) → Fin r) (Fin (n + 1) → Fin r) K) :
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
    IsBlock (IsPath r n ℓ) (bigTL δ r n k hk) := by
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
    tl δ r n ℓ i = restr ℓ (bigTL δ r n i (by omega)) := by
  ext p q
  exact tl_apply_eq i p q

/-! ### The Temperley–Lieb relations -/

/-- The sum of the weights of the neighbours of a vertex `a` with `0 < a` and `a + 1 < r` is
`δ` times the weight of `a`. -/
theorem sum_adj_weight (δ : K) {a : ℕ} (h0 : a ≠ 0) (ha : a + 1 < r) :
    ∑ v : Fin r, (if Adj v a then weight δ v else 0) = δ * weight δ a := by
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
  rw [Fin.sum_univ_eq_sum_range (fun v => if Adj v (j + 1) then weight δ v else 0) r]
  have key : ∀ v ∈ Finset.range r, (if Adj v (j + 1) then weight δ v else 0) =
      (if v = j then weight δ v else 0) + (if v = j + 2 then weight δ v else 0) := by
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
    if_pos (Finset.mem_range.2 (by omega)), if_pos (Finset.mem_range.2 (by omega)), weight_add]

/-- The entry of `bigTL` at a sequence changed in one place. -/
theorem bigTL_apply_update (k : ℕ) (hk : k + 2 ≤ n) {m : ℕ} (hm : m < n + 1)
    (p q : Fin (n + 1) → Fin r) (v : Fin r) :
    bigTL δ r n k hk p (Function.update q ⟨m, hm⟩ v) =
      if ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → p j = if (j : ℕ) = m then v else q j then
        kern δ (if k = m then v else q ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩)
          (if k + 1 = m then v else q ⟨k + 1, by omega⟩)
          (if k + 2 = m then v else q ⟨k + 2, by omega⟩)
      else 0 := by
  rw [bigTL_apply]
  simp only [update_apply_val]
  simp only [apply_ite (fun x : Fin r => (x : ℕ))]

/-- `E² = δ E` at sequences whose vertex `a` at the site `k` has `0 < a`, `a + 1 < r` and a
weight that does not vanish. -/
theorem bigTL_sq_apply (k : ℕ) (hk : k + 2 ≤ n) (p q : Fin (n + 1) → Fin r)
    (hq : (q ⟨k, by omega⟩ : ℕ) ≠ 0) (hq' : (q ⟨k, by omega⟩ : ℕ) + 1 < r)
    (hw : weight δ (q ⟨k, by omega⟩ : ℕ) ≠ 0) :
    (bigTL δ r n k hk * bigTL δ r n k hk) p q = δ * bigTL δ r n k hk p q := by
  have e : (bigTL δ r n k hk * bigTL δ r n k hk) p q =
      ∑ v, bigTL δ r n k hk p (Function.update q ⟨k + 1, by omega⟩ v) * amp δ r n k hk q v :=
    mul_siteOp_apply _ _ _ _ _
  rw [e]
  simp only [bigTL_apply_update]
  simp only [amp, bigTL_apply]
  simp only [show ¬ k = k + 1 by omega, show ¬ k + 2 = k + 1 by omega, if_false, if_true]
  set a : ℕ := (q ⟨k, by omega⟩ : ℕ) with ha
  set c : ℕ := (q ⟨k + 2, by omega⟩ : ℕ) with hc
  set bp : Fin r := p ⟨k + 1, by omega⟩ with hbp
  set bq : Fin r := q ⟨k + 1, by omega⟩ with hbq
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
          (if a = c ∧ Adj (bp : ℕ) a ∧ Adj (v : ℕ) a then weight δ bp / weight δ a else 0) *
            (if a = c ∧ Adj (v : ℕ) a ∧ Adj (bq : ℕ) a then weight δ v / weight δ a else 0) =
          (if Adj (v : ℕ) a then weight δ v else 0) *
            (weight δ bp / (weight δ a * weight δ a)) := by
        intro v
        by_cases hv : Adj (v : ℕ) a
        · rw [if_pos ⟨hcond.1, hcond.2.1, hv⟩, if_pos ⟨hcond.1, hv, hcond.2.2⟩, if_pos hv,
            div_mul_div_comm]
          ring
        · rw [if_neg (fun hh => hv hh.2.2), if_neg hv, zero_mul, zero_mul]
      rw [Finset.sum_congr rfl (fun v _ => hterm v), ← Finset.sum_mul, sum_adj_weight δ hq hq']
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
    (f g : β → K) :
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
    bigTL δ r n k hk * bigTL δ r n k' hk' = bigTL δ r n k' hk' * bigTL δ r n k hk := by
  ext p q
  have e1 : (bigTL δ r n k hk * bigTL δ r n k' hk') p q =
      ∑ v, bigTL δ r n k hk p (Function.update q ⟨k' + 1, by omega⟩ v) * amp δ r n k' hk' q v :=
    mul_siteOp_apply _ _ _ _ _
  have e2 : (bigTL δ r n k' hk' * bigTL δ r n k hk) p q =
      ∑ v, bigTL δ r n k' hk' p (Function.update q ⟨k + 1, by omega⟩ v) * amp δ r n k hk q v :=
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
  rw [sum_ite_and_mul (p ⟨k' + 1, by omega⟩) _ (fun _ => _) (fun v => kern δ _ v _ _),
    sum_ite_and_mul (p ⟨k + 1, by omega⟩) _ (fun _ => _) (fun v => kern δ _ v _ _)]
  by_cases hP : ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → (j : ℕ) ≠ k' + 1 → p j = q j
  · rw [if_pos hP, if_pos hP, mul_comm]
  · rw [if_neg hP, if_neg hP]

/-- The local amplitude vanishes when the outer vertices differ. -/
theorem kern_eq_zero_of_ne {a b b' c : ℕ} (h : a ≠ c) : kern δ a b b' c = 0 := by
  unfold kern
  rw [if_neg (fun hh => h hh.1)]

/-- The local identity behind `E_k E_{k+1} E_k = E_k`. -/
theorem kern_triple {a pm qm c e pm' : ℕ} (hec : Adj e c) (hce : Adj c e)
    (hwa : weight δ a ≠ 0) (hwe : weight δ e ≠ 0) :
    kern δ a pm e pm' * kern δ e pm' c e * kern δ a e qm c =
      if pm' = c then kern δ a pm qm c else 0 := by
  by_cases h1 : pm' = c
  · subst h1
    rw [if_pos rfl]
    by_cases h2 : a = pm' ∧ Adj pm a ∧ Adj qm a
    · obtain ⟨rfl, h3, h4⟩ := h2
      unfold kern
      rw [if_pos ⟨rfl, h3, hec⟩, if_pos ⟨rfl, hce, hce⟩, if_pos ⟨rfl, hec, h4⟩,
        if_pos ⟨rfl, h3, h4⟩]
      field_simp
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
    (hwa : weight δ a ≠ 0) (hwq : weight δ qm ≠ 0) :
    kern δ pm pm' a e * kern δ a pm qm a * kern δ qm a qm' e =
      if pm = qm then kern δ qm pm' qm' e else 0 := by
  by_cases h1 : pm = qm
  · subst h1
    rw [if_pos rfl]
    by_cases h2 : pm = e ∧ Adj pm' pm ∧ Adj qm' pm
    · obtain ⟨rfl, h3, h4⟩ := h2
      unfold kern
      rw [if_pos ⟨rfl, h3, haq⟩, if_pos ⟨rfl, hqa, hqa⟩, if_pos ⟨rfl, haq, h4⟩,
        if_pos ⟨rfl, h3, h4⟩]
      field_simp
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
    amp δ r n (k + 1) (by omega) (Function.update q ⟨k + 1, by omega⟩ v) w =
      kern δ v w (q ⟨k + 2, by omega⟩) (q ⟨k + 3, by omega⟩) := by
  unfold amp
  rw [update_mk_apply, update_mk_apply, update_mk_apply]
  rw [if_pos rfl, if_neg (by omega), if_neg (by omega)]

/-- The amplitude at `k` after the site `k + 2` has been updated. -/
theorem amp_update_succ (k : ℕ) (hk : k + 3 ≤ n) (q : Fin (n + 1) → Fin r) (v w : Fin r) :
    amp δ r n k (by omega) (Function.update q ⟨k + 2, by omega⟩ v) w =
      kern δ (q ⟨k, by omega⟩) w (q ⟨k + 1, by omega⟩) v := by
  unfold amp
  rw [update_mk_apply, update_mk_apply, update_mk_apply]
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl]

/-- The entry of `bigTL` at `k` into a sequence updated at the sites `k + 1` and `k + 2`. -/
theorem bigTL_apply_update₂ (k : ℕ) (hk : k + 3 ≤ n) (p q : Fin (n + 1) → Fin r) (v w : Fin r) :
    bigTL δ r n k (by omega) p
        (Function.update (Function.update q ⟨k + 1, by omega⟩ v) ⟨k + 2, by omega⟩ w) =
      if p ⟨k + 2, by omega⟩ = w ∧
          ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → (j : ℕ) ≠ k + 2 → p j = q j then
        kern δ (q ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩) v w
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
    bigTL δ r n (k + 1) (by omega) p
        (Function.update (Function.update q ⟨k + 2, by omega⟩ v) ⟨k + 1, by omega⟩ w) =
      if p ⟨k + 1, by omega⟩ = w ∧
          ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → (j : ℕ) ≠ k + 2 → p j = q j then
        kern δ w (p ⟨k + 2, by omega⟩) v (q ⟨k + 3, by omega⟩)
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

/-- `E_k E_{k+1} E_k = E_k` at columns that are walks whose vertices have weights that do not
vanish. -/
theorem bigTL_triple_apply (k : ℕ) (hk : k + 3 ≤ n) (p q : Fin (n + 1) → Fin r)
    (hq : IsPath r n ℓ q) (hw : ∀ j, weight δ (q j : ℕ) ≠ 0) :
    (bigTL δ r n k (by omega) * bigTL δ r n (k + 1) (by omega) * bigTL δ r n k (by omega)) p q =
      bigTL δ r n k (by omega) p q := by
  have e1 : (bigTL δ r n k (by omega) * bigTL δ r n (k + 1) (by omega) *
        bigTL δ r n k (by omega)) p q =
      ∑ v, (bigTL δ r n k (by omega) * bigTL δ r n (k + 1) (by omega)) p
        (Function.update q ⟨k + 1, by omega⟩ v) * amp δ r n k (by omega) q v :=
    mul_siteOp_apply _ _ _ _ _
  have e2 : ∀ x, (bigTL δ r n k (by omega) * bigTL δ r n (k + 1) (by omega)) p x =
      ∑ w, bigTL δ r n k (by omega) p (Function.update x ⟨k + 2, by omega⟩ w) *
        amp δ r n (k + 1) (by omega) x w :=
    fun x => mul_siteOp_apply _ _ _ _ _
  rw [e1]
  simp only [e2, bigTL_apply_update₂ k hk, amp_succ_update k hk]
  simp only [sum_ite_and_mul (p ⟨k + 2, by omega⟩) _ (fun w : Fin r => kern δ _ _ _ w)
    (fun w : Fin r => kern δ _ w _ _)]
  -- the sum over `v` has one term, at `v = q (k + 3)`
  rw [Finset.sum_eq_single (q ⟨k + 3, by omega⟩)]
  · rw [bigTL_apply]
    unfold amp
    by_cases hP : ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → (j : ℕ) ≠ k + 2 → p j = q j
    · rw [if_pos hP, kern_triple (hq.adj_succ (by omega : k + 2 < n))
        (hq.adj_pred (by omega : k + 2 < n)) (hw _) (hw _)]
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
    have : kern δ v (p ⟨k + 2, by omega⟩) (q ⟨k + 2, by omega⟩) (q ⟨k + 3, by omega⟩) = 0 :=
      kern_eq_zero_of_ne fun h => hv (Fin.ext h)
    rw [this]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `E_{k+1} E_k E_{k+1} = E_{k+1}` at columns that are walks whose vertices have weights that
do not vanish. -/
theorem bigTL_triple_apply' (k : ℕ) (hk : k + 3 ≤ n) (p q : Fin (n + 1) → Fin r)
    (hq : IsPath r n ℓ q) (hw : ∀ j, weight δ (q j : ℕ) ≠ 0) :
    (bigTL δ r n (k + 1) (by omega) * bigTL δ r n k (by omega) *
        bigTL δ r n (k + 1) (by omega)) p q =
      bigTL δ r n (k + 1) (by omega) p q := by
  have e1 : (bigTL δ r n (k + 1) (by omega) * bigTL δ r n k (by omega) *
        bigTL δ r n (k + 1) (by omega)) p q =
      ∑ v, (bigTL δ r n (k + 1) (by omega) * bigTL δ r n k (by omega)) p
        (Function.update q ⟨k + 2, by omega⟩ v) * amp δ r n (k + 1) (by omega) q v :=
    mul_siteOp_apply _ _ _ _ _
  have e2 : ∀ x, (bigTL δ r n (k + 1) (by omega) * bigTL δ r n k (by omega)) p x =
      ∑ w, bigTL δ r n (k + 1) (by omega) p (Function.update x ⟨k + 1, by omega⟩ w) *
        amp δ r n k (by omega) x w :=
    fun x => mul_siteOp_apply _ _ _ _ _
  rw [e1]
  simp only [e2, bigTL_succ_apply_update₂ k hk, amp_update_succ k hk]
  simp only [sum_ite_and_mul (p ⟨k + 1, by omega⟩) _ (fun w : Fin r => kern δ w _ _ _)
    (fun w : Fin r => kern δ _ w _ _)]
  -- the sum over `v` has one term, at `v = q k`
  rw [Finset.sum_eq_single (q ⟨k, by omega⟩)]
  · rw [bigTL_apply]
    unfold amp
    by_cases hP : ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → (j : ℕ) ≠ k + 2 → p j = q j
    · rw [if_pos hP, kern_triple' (hq.adj_pred (by omega : k < n))
        (hq.adj_succ (by omega : k < n)) (hw _) (hw _)]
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
    have : kern δ (q ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩) (q ⟨k + 1, by omega⟩) v = 0 :=
      kern_eq_zero_of_ne fun h => hv (Fin.ext h.symm)
    rw [this]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### The relations between the matrices `tl` -/

/-- The weights of the vertices of a walk do not vanish, when the weights of the vertices
`1, …, r - 1` do not. -/
theorem weight_isPath_ne_zero (hw : ∀ j, 0 < j → j < r → weight δ j ≠ 0)
    {q : Fin (n + 1) → Fin r} (hq : IsPath r n ℓ q) (j : Fin (n + 1)) :
    weight δ (q j : ℕ) ≠ 0 :=
  hw _ (Nat.pos_of_ne_zero (hq.val_ne_zero j)) (q j).isLt

/-- `e_i e_i = δ e_i` in the generic path model, for walks of fewer than `r` steps. -/
theorem tl_mul_self (hr : n < r) (hw : ∀ j, 0 < j → j < r → weight δ j ≠ 0) (i : Fin (n - 1)) :
    tl δ r n ℓ i * tl δ r n ℓ i = δ • tl δ r n ℓ i := by
  have hi : (i : ℕ) + 2 ≤ n := by omega
  rw [tl_eq_restr, restr_mul (bigTL_isBlock i hi ℓ)]
  ext p q
  have hle := isPath_val_le q.2 i (by omega)
  exact bigTL_sq_apply i hi p.1 q.1 (IsPath.val_ne_zero q.2 _) (by omega)
    (weight_isPath_ne_zero hw q.2 _)

/-- `e_i e_j = e_j e_i` when `i + 2 ≤ j`, in the generic path model. -/
theorem tl_comm_of_add_two_le {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
    tl δ r n ℓ i * tl δ r n ℓ j = tl δ r n ℓ j * tl δ r n ℓ i := by
  have hi : (i : ℕ) + 2 ≤ n := by omega
  have hj : (j : ℕ) + 2 ≤ n := by omega
  rw [tl_eq_restr, tl_eq_restr, restr_mul (bigTL_isBlock i hi ℓ),
    restr_mul (bigTL_isBlock j hj ℓ), bigTL_comm i j hi hj h]

/-- The matrix `tl` at the position after `i` is the restriction of `bigTL` at `i + 1`. -/
theorem tl_eq_restr_succ {i j : Fin (n - 1)} (h : (j : ℕ) = i + 1) :
    tl δ r n ℓ j = restr ℓ (bigTL δ r n (i + 1) (by omega)) := by
  rw [tl_eq_restr]
  have key : ∀ (k : ℕ) (hk : k + 2 ≤ n) (hk' : (i : ℕ) + 1 + 2 ≤ n), k = i + 1 →
      bigTL δ r n k hk = bigTL δ r n (i + 1) hk' := by
    intro k hk hk' e
    subst e
    rfl
  rw [key j (by omega) (by omega) h]

/-- `e_i e_j e_i = e_i` when `j = i + 1`, in the generic path model. -/
theorem tl_mul_mul_self (hw : ∀ j, 0 < j → j < r → weight δ j ≠ 0) {i j : Fin (n - 1)}
    (h : (j : ℕ) = i + 1) :
    tl δ r n ℓ i * tl δ r n ℓ j * tl δ r n ℓ i = tl δ r n ℓ i := by
  have hi : (i : ℕ) + 3 ≤ n := by omega
  rw [tl_eq_restr_succ h, tl_eq_restr, restr_mul (bigTL_isBlock i (by omega) ℓ),
    restr_mul ((bigTL_isBlock i (by omega) ℓ).mul (bigTL_isBlock (i + 1) (by omega) ℓ))]
  ext p q
  exact bigTL_triple_apply i hi p.1 q.1 q.2 (weight_isPath_ne_zero hw q.2)

/-- `e_j e_i e_j = e_j` when `j = i + 1`, in the generic path model. -/
theorem tl_mul_mul_self' (hw : ∀ j, 0 < j → j < r → weight δ j ≠ 0) {i j : Fin (n - 1)}
    (h : (j : ℕ) = i + 1) :
    tl δ r n ℓ j * tl δ r n ℓ i * tl δ r n ℓ j = tl δ r n ℓ j := by
  have hi : (i : ℕ) + 3 ≤ n := by omega
  rw [tl_eq_restr_succ h, tl_eq_restr, restr_mul (bigTL_isBlock (i + 1) (by omega) ℓ),
    restr_mul ((bigTL_isBlock (i + 1) (by omega) ℓ).mul (bigTL_isBlock i (by omega) ℓ))]
  ext p q
  exact bigTL_triple_apply' i hi p.1 q.1 q.2 (weight_isPath_ne_zero hw q.2)

end JonesRep.Generic
