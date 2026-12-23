import Canon.Lemmas.JonesRep.Cable.Basic
import Canon.Lemmas.JonesRep.Cable.Segment
import Canon.Lemmas.JonesRep.Cable.TopVector

/-!
# Spectral facts of the crossings of cables

The crossing of the first two cables acts on the first `2 m` steps of a walk only. So on the
cable space of `n` cables it is diagonal in the vertex that the walk visits after these steps,
with the scalars by which it acts on the cable spaces of two cables. Every other crossing is
conjugate to the first by a product of crossings that carries the Temperley–Lieb matrices of
the cables `k`, `k + 1` to those of the cables `k + 1`, `k + 2`. Hence, on the cable space,

* `JonesRep.Cable.aeval_cableBraid_mulVec_eq_zero`: every crossing is annihilated by the
  product of the factors `X - μ j` over the scalars `μ j` of two cables;
* `JonesRep.Cable.cableBraid_mulVec_eq_smul_iff`: the eigenvectors of a crossing for the scalar
  `A^{-m²}` of the top channel are the vectors killed by the Temperley–Lieb matrix at the
  common boundary of the two cables, if no other channel has this scalar;
* `JonesRep.Cable.aeval_eq_zero_of_intertwining`,
  `JonesRep.Cable.mulVec_eq_smul_iff_of_intertwining`: the same two facts for the matrix of a
  crossing in coordinates on the cable space, such as the coarse basis.
-/

namespace ArtinFamily

variable {G G' : Type*} [Group G] [Group G']

/-- A relation between two groups that holds for the units, for products of related elements
and for the first `K` members of two families holds for their descending products. -/
theorem descProd_shift_rel (R : G → G' → Prop) (h1 : R 1 1)
    (hmul : ∀ x x' y y', R x x' → R y y' → R (x * y) (x' * y')) {s : ℕ → G} {s' : ℕ → G'}
    {K : ℕ} (hs : ∀ i, i < K → R (s i) (s' i)) (j : ℕ) :
    ∀ k, j + k ≤ K → R (descProd (shift j s) k) (descProd (shift j s') k)
  | 0, _ => h1
  | k + 1, hk =>
    hmul _ _ _ _ (hs (j + k) (by omega)) (descProd_shift_rel R h1 hmul hs j k (by omega))

/-- A relation between two groups that holds for the units, for products of related elements
and for the first `K` members of two families holds for the crossings of two blocks of `a` and
`b` strands with `a + b ≤ K + 1`. -/
theorem blockProd_rel (R : G → G' → Prop) (h1 : R 1 1)
    (hmul : ∀ x x' y y', R x x' → R y y' → R (x * y) (x' * y')) {s : ℕ → G} {s' : ℕ → G'}
    {K : ℕ} (hs : ∀ i, i < K → R (s i) (s' i)) (b : ℕ) :
    ∀ a, a + b ≤ K + 1 → R (blockProd s a b) (blockProd s' a b)
  | 0, _ => h1
  | a + 1, ha => by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [blockProd_zero_right, blockProd_zero_right]
      exact h1
    · rw [blockProd_succ_left, blockProd_succ_left]
      exact hmul _ _ _ _ (blockProd_rel R h1 hmul hs b a (by omega))
        (descProd_shift_rel R h1 hmul hs a b (by omega))

end ArtinFamily

namespace JonesRep.Cable

open Braid ArtinFamily Matrix Polynomial

variable {r : ℕ}

/-! ### Locality in the first steps of a walk -/

section Local

variable {N K M c ℓ : ℕ}

/-- The entry of a Temperley–Lieb matrix among the first `N` steps at two walks with the same
last `K` steps is its entry at the walks of the first `N` steps. -/
theorem tl_glue_glue (h : N + K = M) {i : ℕ} (hi : i + 1 < N) (π π' : Path r N c)
    (t : Seg r c K ℓ) :
    tl r M ℓ ⟨i, by omega⟩ (π.glue t h) (π'.glue t h) = tl r N c ⟨i, by omega⟩ π π' := by
  have hv : ∀ (ρ : Path r N c) (j : ℕ), j ≤ N → (ρ.glue t h).vertex j = ρ.vertex j :=
    fun ρ j hj => Path.vertex_glue_of_le ρ t h hj
  have hcond : (∀ j : Fin (M + 1), (j : ℕ) ≠ i + 1 → (π.glue t h).1 j = (π'.glue t h).1 j) ↔
      ∀ j : Fin (N + 1), (j : ℕ) ≠ i + 1 → π.1 j = π'.1 j := by
    constructor
    · intro hag j hj
      apply Fin.ext
      have e := Path.vertex_eq_of_agree hag hj
      rw [hv π j (by omega), hv π' j (by omega), π.vertex_eq j.isLt, π'.vertex_eq j.isLt] at e
      exact e
    · intro hag j hj
      apply Fin.ext
      rw [← (π.glue t h).vertex_eq j.isLt, ← (π'.glue t h).vertex_eq j.isLt]
      rcases Nat.lt_or_ge (j : ℕ) (N + 1) with hjN | hjN
      · rw [hv π j (by omega), hv π' j (by omega)]
        exact Path.vertex_eq_of_agree hag hj
      · rw [Path.vertex_glue_of_ge π t h (by omega) (by omega),
          Path.vertex_glue_of_ge π' t h (by omega) (by omega)]
  unfold tl
  simp only [hcond, hv π (i + 1) (by omega), hv π' (i + 1) (by omega), hv π' i (by omega),
    hv π' (i + 2) (by omega)]

/-- **Locality.** A Temperley–Lieb matrix among the first `N` steps acts on the walks with a
given tail of `K` steps as the Temperley–Lieb matrix of the walks of `N` steps. -/
theorem fineTL_mulVec_glue (h : N + K = M) {i : ℕ} (hi : i + 1 < N) (v : Path r M ℓ → ℂ)
    (π : Path r N c) (t : Seg r c K ℓ) :
    (fineTL r M ℓ i *ᵥ v) (π.glue t h) = (fineTL r N c i *ᵥ fun π' => v (π'.glue t h)) π := by
  rw [fineTL_of_lt (by omega : i < M - 1), fineTL_of_lt (by omega : i < N - 1)]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [Path.sum_eq_sum_glue_of_forall h c]
  · refine Finset.sum_congr rfl fun π' _ => ?_
    rw [Finset.sum_eq_single t]
    · rw [tl_glue_glue h hi]
    · intro t' _ ht'
      rw [tl_eq_zero_of_not_agree]
      · simp
      · intro hag
        refine ht' (Seg.ext_vertex fun j hj => ?_)
        have e := Path.vertex_eq_of_agree hag (t := N + j) (by show N + j ≠ i + 1; omega)
        rw [Path.vertex_glue_add π t h hj, Path.vertex_glue_add π' t' h hj] at e
        exact e.symm
    · intro ht
      exact absurd (Finset.mem_univ t) ht
  · intro p hp
    rw [tl_eq_zero_of_not_agree]
    · simp
    · intro hag
      have e := Path.vertex_eq_of_agree hag (t := N) (by show N ≠ i + 1; omega)
      rw [Path.vertex_glue_mid] at e
      exact hp e.symm

/-- A braid matrix among the first `N` steps acts on the walks with a given tail of `K` steps
as the braid matrix of the walks of `N` steps. -/
theorem fineGen_mulVec_glue (h : N + K = M) {i : ℕ} (hi : i + 1 < N) (v : Path r M ℓ → ℂ)
    (π : Path r N c) (t : Seg r c K ℓ) :
    ((fineGen r M ℓ i : Matrix (Path r M ℓ) (Path r M ℓ) ℂ) *ᵥ v) (π.glue t h) =
      ((fineGen r N c i : Matrix (Path r N c) (Path r N c) ℂ) *ᵥ
        fun π' => v (π'.glue t h)) π := by
  rw [coe_fineGen (by omega : i < M - 1), coe_fineGen (by omega : i < N - 1)]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
    Pi.smul_apply]
  rw [fineTL_mulVec_glue h hi]

end Local

/-! ### The crossing of the first two cables -/

section First

variable {m n ℓ c K : ℕ}

/-- The crossing of the first two cables acts on the walks with a given tail after the first
`2 m` steps as the crossing of two cables. -/
theorem cableBraid_zero_mulVec_glue (h : m * 2 + K = m * n) (v : Path r (m * n) ℓ → ℂ)
    (π : Path r (m * 2) c) (t : Seg r c K ℓ) :
    (cableBraid r m n ℓ 0 *ᵥ v) (π.glue t h) =
      (cableBraid r m 2 c 0 *ᵥ fun π' => v (π'.glue t h)) π := by
  have key : ∀ (v : Path r (m * n) ℓ → ℂ) (π : Path r (m * 2) c),
      ((cableUnitary r m n ℓ 0 : Matrix (Path r (m * n) ℓ) (Path r (m * n) ℓ) ℂ) *ᵥ v)
          (π.glue t h) =
        ((cableUnitary r m 2 c 0 : Matrix (Path r (m * 2) c) (Path r (m * 2) c) ℂ) *ᵥ
          fun π' => v (π'.glue t h)) π := by
    unfold cableUnitary
    rw [cableGen_def, cableGen_def]
    refine blockProd_rel
      (fun (X : Matrix.unitaryGroup (Path r (m * n) ℓ) ℂ)
          (X' : Matrix.unitaryGroup (Path r (m * 2) c) ℂ) =>
        ∀ (v : Path r (m * n) ℓ → ℂ) (π : Path r (m * 2) c),
          ((X : Matrix (Path r (m * n) ℓ) (Path r (m * n) ℓ) ℂ) *ᵥ v) (π.glue t h) =
            ((X' : Matrix (Path r (m * 2) c) (Path r (m * 2) c) ℂ) *ᵥ
              fun π' => v (π'.glue t h)) π)
      (fun v π => by
        rw [Matrix.UnitaryGroup.one_val, Matrix.one_mulVec, Matrix.UnitaryGroup.one_val,
          Matrix.one_mulVec])
      (fun X X' Y Y' hX hY v π => by
        rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, hX]
        congr 2
        funext π'
        exact hY v π')
      (K := m * 2 - 1) (fun i hi v π => ?_) m m (by omega)
    rw [shift_apply, shift_apply, Nat.mul_zero, Nat.zero_add]
    exact fineGen_mulVec_glue h (by omega) v π t
  exact key v π

/-- The restriction of a vector of the cable space of `n` cables to the walks with a given tail
after the first `2 m` steps lies in the cable space of two cables. -/
theorem glue_mem_cableSpace (h : m * 2 + K = m * n) {v : Path r (m * n) ℓ → ℂ}
    (hv : v ∈ cableSpace r m n ℓ) (t : Seg r c K ℓ) :
    (fun π : Path r (m * 2) c => v (π.glue t h)) ∈ cableSpace r m 2 c := by
  rw [mem_cableSpace] at hv ⊢
  intro i hi
  rcases Nat.lt_or_ge (i + 1) (m * 2) with hlt | hge
  · funext π
    rw [← fineTL_mulVec_glue h hlt v π t, hv i hi]
    rfl
  · rw [fineTL_of_le (by omega), Matrix.zero_mulVec]

/-- The vertex of a walk after `2 m` steps is `2 m + 1 - 2 j` for some `j ≤ m`. -/
theorem vertex_two_mul (hn : 2 ≤ n) (p : Path r (m * n) ℓ) :
    p.vertex (m * 2) = 2 * m + 1 - 2 * ((2 * m + 1 - p.vertex (m * 2)) / 2) := by
  have h : 0 + m * 2 ≤ m * n := by
    rw [Nat.zero_add]
    exact Nat.mul_le_mul_left m hn
  have h1 := Seg.vertex_add_parity (a := 1) p h
  have h2 := (Seg.vertex_le_add (a := 1) p h).1
  rw [Nat.zero_add] at h1 h2
  rw [Seg.vertex_zero (a := 1) p] at h1 h2
  show Seg.vertex (a := 1) p (m * 2) =
    2 * m + 1 - 2 * ((2 * m + 1 - Seg.vertex (a := 1) p (m * 2)) / 2)
  omega

variable {μ : ℕ → ℂ}

/-- **The first crossing is diagonal on the cable space.** If the crossing of two cables acts
on the cable space of two cables from `1` to `2 m + 1 - 2 j` by the scalar `μ j`, for all
`j ≤ m`, then on the cable space of `n ≥ 2` cables the crossing of the first two cables
multiplies the value of a vector at a walk by `μ j`, where `2 m + 1 - 2 j` is the vertex of the
walk after `2 m` steps. -/
theorem cableBraid_zero_mulVec_apply
    (H2 : ∀ j, j ≤ m → ∀ w ∈ cableSpace r m 2 (2 * m + 1 - 2 * j),
      cableBraid r m 2 (2 * m + 1 - 2 * j) 0 *ᵥ w = μ j • w)
    (hn : 2 ≤ n) {v : Path r (m * n) ℓ → ℂ} (hv : v ∈ cableSpace r m n ℓ)
    (p : Path r (m * n) ℓ) :
    (cableBraid r m n ℓ 0 *ᵥ v) p = μ ((2 * m + 1 - p.vertex (m * 2)) / 2) * v p := by
  have h : m * 2 + m * (n - 2) = m * n := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have hc := vertex_two_mul hn p
  have hj : (2 * m + 1 - p.vertex (m * 2)) / 2 ≤ m := by omega
  have e := Path.glue_take_drop p h _ hc
  calc (cableBraid r m n ℓ 0 *ᵥ v) p
      = (cableBraid r m n ℓ 0 *ᵥ v) ((p.take h _ hc).glue (p.drop h _ hc) h) := by rw [e]
    _ = (cableBraid r m 2 _ 0 *ᵥ fun π' => v (π'.glue (p.drop h _ hc) h)) (p.take h _ hc) :=
        cableBraid_zero_mulVec_glue h v _ _
    _ = μ ((2 * m + 1 - p.vertex (m * 2)) / 2) * v p := by
        rw [H2 _ hj _ (glue_mem_cableSpace h hv _), Pi.smul_apply, smul_eq_mul, e]

/-- A polynomial in the crossing of the first two cables acts on the cable space through its
values at the scalars of two cables. -/
theorem aeval_cableBraid_zero_mulVec_apply
    (H2 : ∀ j, j ≤ m → ∀ w ∈ cableSpace r m 2 (2 * m + 1 - 2 * j),
      cableBraid r m 2 (2 * m + 1 - 2 * j) 0 *ᵥ w = μ j • w)
    (hn : 2 ≤ n) (q : ℂ[X]) {v : Path r (m * n) ℓ → ℂ} (hv : v ∈ cableSpace r m n ℓ)
    (p : Path r (m * n) ℓ) :
    (aeval (cableBraid r m n ℓ 0) q *ᵥ v) p =
      q.eval (μ ((2 * m + 1 - p.vertex (m * 2)) / 2)) * v p := by
  have hpow : ∀ (k : ℕ) (v : Path r (m * n) ℓ → ℂ), v ∈ cableSpace r m n ℓ →
      (cableBraid r m n ℓ 0 ^ k *ᵥ v) p =
        μ ((2 * m + 1 - p.vertex (m * 2)) / 2) ^ k * v p := by
    intro k
    induction k with
    | zero => intro v _; rw [pow_zero, pow_zero, Matrix.one_mulVec, one_mul]
    | succ k ih =>
      intro v hv
      rw [pow_succ, ← Matrix.mulVec_mulVec, ih _ (cableBraid_mulVec_mem (by omega) hv),
        cableBraid_zero_mulVec_apply H2 hn hv, pow_succ, mul_assoc]
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ => rw [map_add, Matrix.add_mulVec, Pi.add_apply, h₁, h₂, eval_add, add_mul]
  | monomial k a =>
    rw [aeval_monomial, ← Algebra.smul_def, Matrix.smul_mulVec, Pi.smul_apply, hpow k v hv,
      eval_monomial, smul_eq_mul, mul_assoc]

end First

/-! ### From one crossing to the next -/

section Step

variable {m n ℓ k : ℕ}

/-- If `y` carries `a` to `b`, it carries every polynomial in `a` to the polynomial in `b`. -/
theorem aeval_mul_eq_mul_aeval {A : Type*} [Ring A] [Algebra ℂ A] {a b y : A}
    (h : b * y = y * a) (q : ℂ[X]) : aeval b q * y = y * aeval a q := by
  have hpow : ∀ k : ℕ, b ^ k * y = y * a ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, one_mul, mul_one]
    | succ k ih => rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, add_mul, mul_add, h₁, h₂]
  | monomial k c =>
    rw [aeval_monomial, aeval_monomial, mul_assoc, hpow, ← mul_assoc, ← mul_assoc,
      Algebra.commutes]

/-- If `y` has the two-sided inverse `y'` and carries `g` to `g'`, then `y'` carries `g'` to
`g`. -/
theorem mul_inverse_eq_of_mul_eq {A : Type*} [Monoid A] {g g' y y' : A} (h1 : y' * y = 1)
    (h2 : y * y' = 1) (hc : g' * y = y * g) : g * y' = y' * g' :=
  calc g * y' = y' * y * (g * y') := by rw [h1, one_mul]
    _ = y' * (y * g * y') := by simp only [mul_assoc]
    _ = y' * (g' * y * y') := by rw [hc]
    _ = y' * g' * (y * y') := by simp only [mul_assoc]
    _ = y' * g' := by rw [h2, mul_one]

/-- The product of the crossings `k` and `k + 1` times the product of their adjoints in the
opposite order is the identity. -/
theorem cableBraid_mul_mul_star (r m n ℓ k : ℕ) :
    cableBraid r m n ℓ k * cableBraid r m n ℓ (k + 1) *
      (star (cableBraid r m n ℓ (k + 1)) * star (cableBraid r m n ℓ k)) = 1 := by
  rw [mul_assoc, ← mul_assoc (cableBraid r m n ℓ (k + 1)), cableBraid_mul_star, one_mul,
    cableBraid_mul_star]

/-- A vector of the cable space is the image under the product of the crossings `k` and `k + 1`
of a vector of the cable space. -/
theorem exists_mulVec_eq_of_mem_cableSpace (hk : k + 3 ≤ n) {v : Path r (m * n) ℓ → ℂ}
    (hv : v ∈ cableSpace r m n ℓ) :
    star (cableBraid r m n ℓ (k + 1)) *ᵥ (star (cableBraid r m n ℓ k) *ᵥ v) ∈
        cableSpace r m n ℓ ∧
      (cableBraid r m n ℓ k * cableBraid r m n ℓ (k + 1)) *ᵥ
        (star (cableBraid r m n ℓ (k + 1)) *ᵥ (star (cableBraid r m n ℓ k) *ᵥ v)) = v := by
  refine ⟨star_cableBraid_mulVec_mem (by omega) (star_cableBraid_mulVec_mem (by omega) hv), ?_⟩
  have e : (cableBraid r m n ℓ k * cableBraid r m n ℓ (k + 1)) *ᵥ
      (star (cableBraid r m n ℓ (k + 1)) *ᵥ (star (cableBraid r m n ℓ k) *ᵥ v)) =
      (cableBraid r m n ℓ k * cableBraid r m n ℓ (k + 1) *
        (star (cableBraid r m n ℓ (k + 1)) * star (cableBraid r m n ℓ k))) *ᵥ v := by
    simp only [Matrix.mulVec_mulVec, mul_assoc]
  rw [e, cableBraid_mul_mul_star, Matrix.one_mulVec]

/-- A polynomial that annihilates the crossing `k` on the cable space annihilates the crossing
`k + 1` on the cable space. -/
theorem aeval_cableBraid_succ_mulVec (hk : k + 3 ≤ n) (q : ℂ[X])
    (h : ∀ v ∈ cableSpace r m n ℓ, aeval (cableBraid r m n ℓ k) q *ᵥ v = 0)
    {v : Path r (m * n) ℓ → ℂ} (hv : v ∈ cableSpace r m n ℓ) :
    aeval (cableBraid r m n ℓ (k + 1)) q *ᵥ v = 0 := by
  obtain ⟨hw, hvw⟩ := exists_mulVec_eq_of_mem_cableSpace hk hv
  rw [← hvw, Matrix.mulVec_mulVec, aeval_mul_eq_mul_aeval (cableBraid_succ_mul hk) q,
    ← Matrix.mulVec_mulVec, h _ hw, Matrix.mulVec_zero]

/-- If the eigenvectors of the crossing `k` in the cable space for a scalar `c` are killed by
the Temperley–Lieb matrix at the common boundary of the cables `k` and `k + 1`, the same holds
for the crossing `k + 1`. -/
theorem fineTL_mulVec_eq_zero_succ (hm : 0 < m) (hk : k + 3 ≤ n) (c : ℂ)
    (h : ∀ v ∈ cableSpace r m n ℓ, cableBraid r m n ℓ k *ᵥ v = c • v →
      fineTL r (m * n) ℓ (m * k + (m - 1)) *ᵥ v = 0)
    {v : Path r (m * n) ℓ → ℂ} (hv : v ∈ cableSpace r m n ℓ)
    (hc : cableBraid r m n ℓ (k + 1) *ᵥ v = c • v) :
    fineTL r (m * n) ℓ (m * (k + 1) + (m - 1)) *ᵥ v = 0 := by
  obtain ⟨hw, hvw⟩ := exists_mulVec_eq_of_mem_cableSpace hk hv
  have hY : star (cableBraid r m n ℓ (k + 1)) * star (cableBraid r m n ℓ k) *
      (cableBraid r m n ℓ k * cableBraid r m n ℓ (k + 1)) = 1 := by
    rw [mul_assoc, ← mul_assoc (star (cableBraid r m n ℓ k)), star_mul_cableBraid, one_mul,
      star_mul_cableBraid]
  have e := mul_inverse_eq_of_mul_eq hY (cableBraid_mul_mul_star r m n ℓ k)
    (cableBraid_succ_mul hk)
  have hcw : cableBraid r m n ℓ k *ᵥ
      (star (cableBraid r m n ℓ (k + 1)) *ᵥ (star (cableBraid r m n ℓ k) *ᵥ v)) =
      c • (star (cableBraid r m n ℓ (k + 1)) *ᵥ (star (cableBraid r m n ℓ k) *ᵥ v)) := by
    have e2 : cableBraid r m n ℓ k *ᵥ
        (star (cableBraid r m n ℓ (k + 1)) *ᵥ (star (cableBraid r m n ℓ k) *ᵥ v)) =
        (cableBraid r m n ℓ k *
          (star (cableBraid r m n ℓ (k + 1)) * star (cableBraid r m n ℓ k))) *ᵥ v := by
      simp only [Matrix.mulVec_mulVec]
    rw [e2, e, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  rw [← hvw, Matrix.mulVec_mulVec,
    fineTL_mul_cableBraid_mul_cableBraid hk (by omega : m - 1 + 1 < m + m),
    ← Matrix.mulVec_mulVec, h _ hw hcw, Matrix.mulVec_zero]

end Step

/-! ### All crossings -/

section All

variable {m n ℓ k : ℕ} {μ : ℕ → ℂ}

/-- **The annihilating polynomial of the crossings of cables.** If the crossing of two cables
acts on the cable space of two cables from `1` to `2 m + 1 - 2 j` by the scalar `μ j`, for all
`j ≤ m`, then every crossing of two adjacent cables among `n` cables is annihilated on the
cable space by the product of the factors `X - μ j`, `j = 0, …, m`. -/
theorem aeval_cableBraid_mulVec_eq_zero
    (H2 : ∀ j, j ≤ m → ∀ w ∈ cableSpace r m 2 (2 * m + 1 - 2 * j),
      cableBraid r m 2 (2 * m + 1 - 2 * j) 0 *ᵥ w = μ j • w)
    (hk : k + 2 ≤ n) {v : Path r (m * n) ℓ → ℂ} (hv : v ∈ cableSpace r m n ℓ) :
    aeval (cableBraid r m n ℓ k) (∏ j : Fin (m + 1), (X - C (μ j))) *ᵥ v = 0 := by
  induction k generalizing v with
  | zero =>
    funext p
    rw [aeval_cableBraid_zero_mulVec_apply H2 hk _ hv p, eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ
        (⟨(2 * m + 1 - p.vertex (m * 2)) / 2, by omega⟩ : Fin (m + 1))) (by simp), zero_mul]
    rfl
  | succ k ih =>
    exact aeval_cableBraid_succ_mulVec (by omega) _ (fun w hw => ih (by omega) hw) hv

/-- A vector of the cable space of `n ≥ 2` cables that is supported on the walks which climb
during their first `2 m` steps is killed by the Temperley–Lieb matrix at the common boundary of
the first two cables. -/
theorem fineTL_mulVec_eq_zero_of_support (hm : 0 < m) (hn : 2 ≤ n) {v : Path r (m * n) ℓ → ℂ}
    (hv : ∀ p, v p ≠ 0 → p.vertex (m * 2) = 2 * m + 1) :
    fineTL r (m * n) ℓ (m - 1) *ᵥ v = 0 := by
  have h2 : m * 2 ≤ m * n := Nat.mul_le_mul_left m hn
  rw [fineTL_of_lt (by omega : m - 1 < m * n - 1)]
  funext p
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases hq : v q = 0
  · rw [hq, mul_zero]
  · have h3 := hv q hq
    have h4 := (Seg.vertex_le_add (a := 1) q (i := 0) (j := m - 1) (by omega)).1
    have h5 := (Seg.vertex_le_add (a := 1) q (i := m + 1) (j := m - 1) (by omega)).1
    rw [Nat.zero_add, Seg.vertex_zero (a := 1) q] at h4
    have e : m + 1 + (m - 1) = m * 2 := by omega
    rw [e] at h5
    have h6 : q.vertex (m - 1) ≠ q.vertex (m - 1 + 2) := by
      have e2 : m - 1 + 2 = m + 1 := by omega
      rw [e2]
      show Seg.vertex (a := 1) q (m - 1) ≠ Seg.vertex (a := 1) q (m + 1)
      have h3' : Seg.vertex (a := 1) q (m * 2) = 2 * m + 1 := h3
      omega
    rw [Matrix.map_apply, tl_eq_zero_of_vertex_ne ⟨m - 1, by omega⟩ p q h6]
    simp

/-- **The top channel of a crossing of cables.** Let the crossing of two cables act on the
cable space of two cables from `1` to `2 m + 1 - 2 j` by the scalar `μ j`, for all `j ≤ m`,
with `μ 0 = A^{-m²}` different from the other `μ j`. Then a vector of the cable space of `n`
cables is an eigenvector of the crossing of the cables `k` and `k + 1` for the scalar `μ 0`
exactly when it is killed by the Temperley–Lieb matrix at the common boundary of the two
cables. -/
theorem cableBraid_mulVec_eq_smul_iff
    (H2 : ∀ j, j ≤ m → ∀ w ∈ cableSpace r m 2 (2 * m + 1 - 2 * j),
      cableBraid r m 2 (2 * m + 1 - 2 * j) 0 *ᵥ w = μ j • w)
    (hm : 0 < m) (hμ0 : μ 0 = (kauffmanA r)⁻¹ ^ (m * m)) (hμ : ∀ j, 0 < j → j ≤ m → μ j ≠ μ 0)
    (hk : k + 2 ≤ n) {v : Path r (m * n) ℓ → ℂ} (hv : v ∈ cableSpace r m n ℓ) :
    cableBraid r m n ℓ k *ᵥ v = μ 0 • v ↔ fineTL r (m * n) ℓ (m * k + m - 1) *ᵥ v = 0 := by
  have fwd : ∀ k, k + 2 ≤ n → ∀ v ∈ cableSpace r m n ℓ, cableBraid r m n ℓ k *ᵥ v = μ 0 • v →
      fineTL r (m * n) ℓ (m * k + (m - 1)) *ᵥ v = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk v hv hc
      rw [Nat.mul_zero, Nat.zero_add]
      refine fineTL_mulVec_eq_zero_of_support hm hk fun p hp => ?_
      have h1 := cableBraid_zero_mulVec_apply H2 hk hv p
      rw [hc, Pi.smul_apply, smul_eq_mul] at h1
      have h2 := vertex_two_mul hk p
      by_contra hne
      exact hμ ((2 * m + 1 - p.vertex (m * 2)) / 2) (by omega) (by omega)
        (mul_right_cancel₀ hp h1).symm
    | succ k ih =>
      intro hk v hv hc
      exact fineTL_mulVec_eq_zero_succ hm (by omega) (μ 0)
        (fun w hw hcw => ih (by omega) w hw hcw) hv hc
  have e : m * k + m - 1 = m * k + (m - 1) := by omega
  rw [e]
  refine ⟨fwd k hk v hv, ?_⟩
  · intro h0
    rw [hμ0]
    refine cableBraid_mulVec_of_forall hk fun i hi1 hi2 => ?_
    by_cases hi : i % m = m - 1
    · have hi3 : i = m * k + (m - 1) := by
        obtain ⟨t, rfl⟩ : ∃ t, i = m * k + t := ⟨i - m * k, by omega⟩
        rw [Nat.mul_add_mod] at hi
        have ht : t < m + m - 1 := by
          have : m * (k + 2) = m * k + (m + m) := by ring
          omega
        rcases Nat.lt_or_ge t m with h3 | h3
        · rw [Nat.mod_eq_of_lt h3] at hi
          rw [hi]
        · rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)] at hi
          omega
      rw [hi3]
      exact h0
    · exact (mem_cableSpace.1 hv) i hi

end All

/-! ### Coordinates on the cable space -/

section Coordinates

variable {m n ℓ k : ℕ} {μ : ℕ → ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A linear map that carries the action of a matrix `G` to the action of a matrix `B` carries
the action of every polynomial in `G` to the action of the polynomial in `B`. -/
theorem aeval_mulVec_of_intertwining {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) {G : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hG : ∀ v, B *ᵥ c v = c (G *ᵥ v)) (q : ℂ[X]) (v : ι → ℂ) :
    aeval B q *ᵥ c v = c (aeval G q *ᵥ v) := by
  have hpow : ∀ (j : ℕ) (v : ι → ℂ), B ^ j *ᵥ c v = c (G ^ j *ᵥ v) := by
    intro j
    induction j with
    | zero => intro v; rw [pow_zero, pow_zero, Matrix.one_mulVec, Matrix.one_mulVec]
    | succ j ih =>
      intro v
      rw [pow_succ, pow_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hG, ih]
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, Matrix.add_mulVec, Matrix.add_mulVec, h₁, h₂, map_add]
  | monomial j a =>
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def,
      Matrix.smul_mulVec, Matrix.smul_mulVec, hpow, map_smul]

/-- **The annihilating polynomial in coordinates.** Let `c` be an injective linear map into the
cable space of `n` cables that carries the action of a matrix `G` to the action of the crossing
of the cables `k` and `k + 1`. If the crossing of two cables acts on the cable space of two
cables from `1` to `2 m + 1 - 2 j` by the scalar `μ j`, for all `j ≤ m`, then `G` is annihilated
by the product of the factors `X - μ j`, `j = 0, …, m`. -/
theorem aeval_eq_zero_of_intertwining
    (H2 : ∀ j, j ≤ m → ∀ w ∈ cableSpace r m 2 (2 * m + 1 - 2 * j),
      cableBraid r m 2 (2 * m + 1 - 2 * j) 0 *ᵥ w = μ j • w)
    (hk : k + 2 ≤ n) (c : (ι → ℂ) →ₗ[ℂ] (Path r (m * n) ℓ → ℂ)) (hc : Function.Injective c)
    (hmem : ∀ v, c v ∈ cableSpace r m n ℓ) {G : Matrix ι ι ℂ}
    (hG : ∀ v, cableBraid r m n ℓ k *ᵥ c v = c (G *ᵥ v)) :
    aeval G (∏ j : Fin (m + 1), (X - C (μ j))) = 0 := by
  rw [Matrix.ext_iff_mulVec]
  intro v
  apply hc
  rw [← aeval_mulVec_of_intertwining c hG, aeval_cableBraid_mulVec_eq_zero H2 hk (hmem v),
    Matrix.zero_mulVec, map_zero]

omit [DecidableEq ι] in
/-- **The top channel in coordinates.** Let `c` be an injective linear map into the cable space
of `n` cables that carries the action of a matrix `G` to the action of the crossing of the
cables `k` and `k + 1`, and let the crossing of two cables act on the cable space of two cables
from `1` to `2 m + 1 - 2 j` by the scalar `μ j`, for all `j ≤ m`, with `μ 0 = A^{-m²}` different
from the other `μ j`. Then the eigenvectors of `G` for the scalar `μ 0` are the vectors whose
images are killed by the Temperley–Lieb matrix at the common boundary of the two cables. -/
theorem mulVec_eq_smul_iff_of_intertwining
    (H2 : ∀ j, j ≤ m → ∀ w ∈ cableSpace r m 2 (2 * m + 1 - 2 * j),
      cableBraid r m 2 (2 * m + 1 - 2 * j) 0 *ᵥ w = μ j • w)
    (hm : 0 < m) (hμ0 : μ 0 = (kauffmanA r)⁻¹ ^ (m * m)) (hμ : ∀ j, 0 < j → j ≤ m → μ j ≠ μ 0)
    (hk : k + 2 ≤ n) (c : (ι → ℂ) →ₗ[ℂ] (Path r (m * n) ℓ → ℂ)) (hc : Function.Injective c)
    (hmem : ∀ v, c v ∈ cableSpace r m n ℓ) {G : Matrix ι ι ℂ}
    (hG : ∀ v, cableBraid r m n ℓ k *ᵥ c v = c (G *ᵥ v)) (v : ι → ℂ) :
    G *ᵥ v = μ 0 • v ↔ fineTL r (m * n) ℓ (m * k + m - 1) *ᵥ c v = 0 := by
  rw [← cableBraid_mulVec_eq_smul_iff H2 hm hμ0 hμ hk (hmem v), hG, ← map_smul]
  exact hc.eq_iff.symm

end Coordinates

end JonesRep.Cable
