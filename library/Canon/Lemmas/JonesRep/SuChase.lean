import Canon.Lemmas.JonesRep.SuInvariant

/-!
# Chasing a subspace that carries `su` through the blocks of a partition

Let `L` be a real subspace of complex square matrices, closed under commutators, whose indices
are partitioned into blocks such that `L` contains the root vectors of every pair of indices of
one block.  Starting from a set `T₀` of at least three pairwise linked indices, a subspace `S` of
the coordinate space that is maximal with `su(S) ⊆ L` (`JonesRep.exists_invariant_suOn`) contains
the basis vectors of `T₀`, is stable under the root vectors of the blocks and under every unitary
matrix `G` normalising `L` with a nonzero entry between two indices of `T₀`, hence under every
polynomial `T` in `G`.  The basis vectors in `S` therefore spread:

* inside a block (`JonesRep.single_mem_of_linked`);
* from `p` to an index `q` with `T q p ≠ 0` whose block has another index, because the column
  `p` of `T` lies in `S` and a root vector of the block of `q` moves its coordinate at `q`;
* from `p` to an index `q` with `T q p ≠ 0` when the basis vectors of the other nonzero
  coordinates of the column `p` of `T` are already in `S`.

## Main statements

* `JonesRep.forall_mem_of_chase`: if these moves reach every index from `T₀`, then `L` contains
  all traceless skew-Hermitian matrices.
* `JonesRep.forall_mem_of_chase_col`: the case where one column of `T`, at an index of `T₀`,
  meets every block and at most one block is a single index.
-/

namespace JonesRep

open Matrix Module Polynomial

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The action of the root vector `E_jk - E_kj` on a vector. -/
theorem suA_mulVec (j k : N) (v : N → ℂ) :
    suA j k *ᵥ v = v k • Pi.single j (1 : ℂ) - v j • Pi.single k (1 : ℂ) := by
  rw [suA, sub_mulVec, single_mulVec_eq, single_mulVec_eq, one_mul, one_mul]

/-- The action of the root vector `i (E_jk + E_kj)` on a vector. -/
theorem suS_mulVec (j k : N) (v : N → ℂ) :
    suS j k *ᵥ v = Complex.I • (v k • Pi.single j (1 : ℂ) + v j • Pi.single k (1 : ℂ)) := by
  rw [suS, smul_mulVec, add_mulVec, single_mulVec_eq, single_mulVec_eq, one_mul, one_mul]

/-- The dimension of the coordinate subspace of a set `T` of indices is the number of elements
of `T`. -/
theorem finrank_span_single (T : Finset N) :
    finrank ℂ (Submodule.span ℂ ((fun a : N => Pi.single a (1 : ℂ)) '' (T : Set N))) =
      T.card := by
  have hli : LinearIndependent ℂ fun a : T => (Pi.single (a : N) (1 : ℂ) : N → ℂ) := by
    have h := (Pi.basisFun ℂ N).linearIndependent.comp (Subtype.val : T → N)
      Subtype.val_injective
    convert h using 2
    simp
  have hr : (fun a : N => (Pi.single a (1 : ℂ) : N → ℂ)) '' (T : Set N) =
      Set.range fun a : T => (Pi.single (a : N) (1 : ℂ) : N → ℂ) := by
    ext x
    simp
  rw [hr, finrank_span_eq_card hli, Fintype.card_coe]

/-- A polynomial in a matrix preserves every subspace that the matrix preserves. -/
theorem aeval_mulVec_mem {S : Submodule ℂ (N → ℂ)} {G : Matrix N N ℂ}
    (hG : ∀ v ∈ S, G *ᵥ v ∈ S) (q : ℂ[X]) {v : N → ℂ} (hv : v ∈ S) : aeval G q *ᵥ v ∈ S := by
  have hn : ∀ n : ℕ, ∀ y ∈ S, (G ^ n) *ᵥ y ∈ S := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih => intro y hy; rw [pow_succ, ← mulVec_mulVec]; exact ih _ (hG y hy)
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mulVec]; exact S.add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial, ← Algebra.smul_def, smul_mulVec]
    exact S.smul_mem _ (hn n v hv)

/-- A vector lies in a subspace that contains the basis vectors of its nonzero coordinates. -/
theorem mem_of_forall_single_mem {S : Submodule ℂ (N → ℂ)} {w : N → ℂ}
    (h : ∀ a, w a ≠ 0 → Pi.single a (1 : ℂ) ∈ S) : w ∈ S := by
  have e : w = ∑ a, w a • (Pi.single a (1 : ℂ) : N → ℂ) := by
    ext b
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  refine S.sum_mem fun a _ => ?_
  by_cases ha : w a = 0
  · rw [ha, zero_smul]
    exact S.zero_mem
  · exact S.smul_mem _ (h a ha)

variable {L : Submodule ℝ (Matrix N N ℂ)}

/-- If a subspace is stable under the skew-Hermitian matrices of `L` and two indices are linked
in `L`, a vector of the subspace with a nonzero coordinate at one of them puts the basis vector
of the other one in the subspace. -/
theorem single_mem_of_linked {S : Submodule ℂ (N → ℂ)}
    (hW : ∀ W ∈ L, Wᴴ = -W → ∀ v ∈ S, W *ᵥ v ∈ S) {p q : N} (hpq : Linked L q p)
    {s : N → ℂ} (hs : s ∈ S) (hsp : s p ≠ 0) : Pi.single q (1 : ℂ) ∈ S := by
  have h1 := hW _ hpq.1 (suA_conjTranspose q p) s hs
  have h2 := S.smul_mem (-Complex.I) (hW _ hpq.2 (suS_conjTranspose q p) s hs)
  rw [suA_mulVec] at h1
  rw [suS_mulVec, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h2
  have h3 := S.smul_mem (2 * s p)⁻¹ (S.add_mem h1 h2)
  have e : (2 * s p)⁻¹ • (s p • Pi.single q (1 : ℂ) - s q • Pi.single p (1 : ℂ) +
      (s p • Pi.single q (1 : ℂ) + s q • Pi.single p (1 : ℂ))) = Pi.single q (1 : ℂ) := by
    have e1 : s p • Pi.single q (1 : ℂ) - s q • Pi.single p (1 : ℂ) +
        (s p • Pi.single q (1 : ℂ) + s q • Pi.single p (1 : ℂ)) =
        (2 * s p) • (Pi.single q (1 : ℂ) : N → ℂ) := by
      rw [mul_smul, two_smul]
      abel
    rw [e1, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hsp), one_smul]
  rwa [e] at h3

/-- **Chasing a subspace that carries `su`.** Let `L` be a real subspace of matrices, closed
under commutators, that contains the root vectors of every pair of indices in the same block of
a partition `blk`, and of every pair in a set `T₀` of at least three indices. Let `G` be a
unitary matrix normalising `L`, with a nonzero entry between two indices of `T₀`, and `T` a
polynomial in `G`. Suppose that every index is reached from `T₀` by the moves: to an index of
the same block; from `p` to an index `q` with `T q p ≠ 0` whose block has another index; from
`p` to an index `q` with `T q p ≠ 0` when all other indices `q'` with `T q' p ≠ 0` are reached.
Then `L` contains all traceless skew-Hermitian matrices. -/
theorem forall_mem_of_chase {ι : Type*} (hL : LieClosed L) (blk : N → ι)
    (hblk : ∀ p q, blk p = blk q → p ≠ q → Linked L p q) {G : Matrix N N ℂ}
    (hG : G ∈ unitaryGroup N ℂ) (hGL : ∀ X ∈ L, G * X * star G ∈ L) {T : Matrix N N ℂ}
    (hT : ∃ q : ℂ[X], T = aeval G q) {T₀ : Finset N} (h3 : 3 ≤ T₀.card)
    (hT₀ : ∀ p ∈ T₀, ∀ q ∈ T₀, p ≠ q → Linked L p q) (hG₀ : ∃ p ∈ T₀, ∃ q ∈ T₀, G q p ≠ 0)
    (hconn : ∀ K : Set N, (∀ p ∈ T₀, p ∈ K) → (∀ p ∈ K, ∀ q, blk q = blk p → q ∈ K) →
      (∀ p ∈ K, ∀ q, T q p ≠ 0 →
        ((∃ q', q' ≠ q ∧ blk q' = blk q) ∨ ∀ q', T q' p ≠ 0 → q' ≠ q → q' ∈ K) → q ∈ K) →
      ∀ p, p ∈ K) :
    ∀ X : Matrix N N ℂ, Xᴴ = -X → X.trace = 0 → X ∈ L := by
  have hU : 3 ≤ finrank ℂ
      (Submodule.span ℂ ((fun a : N => Pi.single a (1 : ℂ)) '' (T₀ : Set N))) := by
    rw [finrank_span_single]
    exact h3
  obtain ⟨S, hUS, hS, hW, hg⟩ := exists_invariant_suOn hL hU
    ((forall_suOn_span_single_mem_iff hL).2 hT₀)
  have hS₀ : ∀ p ∈ T₀, Pi.single p (1 : ℂ) ∈ S := fun p hp =>
    hUS (Submodule.subset_span ⟨p, hp, rfl⟩)
  -- the subspace is stable under `G`, hence under `T`
  have hGS : ∀ v ∈ S, G *ᵥ v ∈ S := by
    obtain ⟨p, hp, q, hq, hqp⟩ := hG₀
    refine hg G hG hGL ⟨_, hS₀ p hp, _, hS₀ q hq, ?_⟩
    rw [mulVec_single_one]
    simpa [dotProduct, Pi.single_apply] using hqp
  have hTS : ∀ v ∈ S, T *ᵥ v ∈ S := by
    obtain ⟨q, rfl⟩ := hT
    exact fun v hv => aeval_mulVec_mem hGS q hv
  -- the basis vectors in the subspace
  have hK : ∀ p, (Pi.single p (1 : ℂ) : N → ℂ) ∈ S :=
    hconn {p | (Pi.single p (1 : ℂ) : N → ℂ) ∈ S} hS₀ ?_ ?_
  · intro X hXs hXt
    exact hS X ⟨hXs, hXt, fun v => mem_of_forall_single_mem fun a _ => hK a⟩
  · intro p hp q hqp
    by_cases h : q = p
    · rw [h]
      exact hp
    · exact single_mem_of_linked hW (hblk q p hqp h) hp (by simp)
  · intro p hp q hqp hcase
    have hw : T *ᵥ Pi.single p (1 : ℂ) ∈ S := hTS _ hp
    rw [mulVec_single_one] at hw
    rcases hcase with ⟨q', hq', hb⟩ | hall
    · have h1 : Pi.single q' (1 : ℂ) ∈ S :=
        single_mem_of_linked hW (hblk q' q hb hq') hw (by simpa using hqp)
      exact single_mem_of_linked hW (hblk q q' hb.symm (Ne.symm hq')) h1 (by simp)
    · have h1 : Function.update (T.col p) q 0 ∈ S := by
        refine mem_of_forall_single_mem fun a ha => ?_
        have haq : a ≠ q := by
          rintro rfl
          simp at ha
        rw [Function.update_of_ne haq] at ha
        exact hall a ha haq
      have h2 := S.smul_mem (T q p)⁻¹ (S.sub_mem hw h1)
      have e : (T q p)⁻¹ • (T.col p - Function.update (T.col p) q 0) = Pi.single q (1 : ℂ) := by
        ext a
        by_cases haq : a = q
        · subst haq
          simp [hqp]
        · simp [haq]
      rwa [e] at h2

/-- **Chasing along one column.** Let `L` be a real subspace of matrices, closed under
commutators, that contains the root vectors of every pair of indices in the same block of a
partition `blk`, and of every pair in a set `T₀` of at least three indices. Let `G` be a unitary
matrix normalising `L`, with a nonzero entry between two indices of `T₀`, and `T` a polynomial
in `G`. If the column of `T` at some index of `T₀` has a nonzero entry in every block, and at
most one block consists of a single index, then `L` contains all traceless skew-Hermitian
matrices. -/
theorem forall_mem_of_chase_col {ι : Type*} (hL : LieClosed L) (blk : N → ι)
    (hblk : ∀ p q, blk p = blk q → p ≠ q → Linked L p q) {G : Matrix N N ℂ}
    (hG : G ∈ unitaryGroup N ℂ) (hGL : ∀ X ∈ L, G * X * star G ∈ L) {T : Matrix N N ℂ}
    (hT : ∃ q : ℂ[X], T = aeval G q) {T₀ : Finset N} (h3 : 3 ≤ T₀.card)
    (hT₀ : ∀ p ∈ T₀, ∀ q ∈ T₀, p ≠ q → Linked L p q) (hG₀ : ∃ p ∈ T₀, ∃ q ∈ T₀, G q p ≠ 0)
    {p₁ : N} (hp₁ : p₁ ∈ T₀) (hcol : ∀ p, ∃ q, blk q = blk p ∧ T q p₁ ≠ 0)
    (hone : ∀ p q, (∀ p', blk p' = blk p → p' = p) → (∀ q', blk q' = blk q → q' = q) → p = q) :
    ∀ X : Matrix N N ℂ, Xᴴ = -X → X.trace = 0 → X ∈ L := by
  refine forall_mem_of_chase hL blk hblk hG hGL hT h3 hT₀ hG₀ fun K h0 hb hc => ?_
  -- the indices of the column whose block has another index
  have h1 : ∀ q, T q p₁ ≠ 0 → (∃ q', q' ≠ q ∧ blk q' = blk q) → q ∈ K := fun q hq hq' =>
    hc p₁ (h0 p₁ hp₁) q hq (Or.inl hq')
  -- all indices of the column
  have h2 : ∀ q, T q p₁ ≠ 0 → q ∈ K := by
    intro q hq
    by_cases hq' : ∃ q', q' ≠ q ∧ blk q' = blk q
    · exact h1 q hq hq'
    · refine hc p₁ (h0 p₁ hp₁) q hq (Or.inr fun q₂ hq₂ hne => ?_)
      by_cases hq₂' : ∃ q', q' ≠ q₂ ∧ blk q' = blk q₂
      · exact h1 q₂ hq₂ hq₂'
      · exact absurd (hone q₂ q (fun p' hp' => by_contra fun h => hq₂' ⟨p', h, hp'⟩)
          fun p' hp' => by_contra fun h => hq' ⟨p', h, hp'⟩) hne
  intro p
  obtain ⟨q, hq, hqT⟩ := hcol p
  exact hb q (h2 q hqT) p hq.symm

end JonesRep
