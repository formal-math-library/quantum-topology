import Canon.Lemmas.JonesRep.Cable.TopKernel
import Canon.Lemmas.JonesRep.Cable.LastGen
import Canon.Lemmas.JonesRep.Cable.FaceRep

/-!
# Spectral facts of the generators of the coarse face model

The crossings of cables act in the coarse vectors of the cable space as the generators of the
face model on the graph `Adm r m` with the local matrices `lastBlock r m`
(`JonesRep.Cable.cableBraid_mulVec_coarse`). This file transports the spectral facts of the
crossings (`Canon.Lemmas.JonesRep.Cable.LastGen`) to these generators, for scalars `μ j` by which
the crossing of two cables acts on the cable spaces of two cables:

* `JonesRep.Cable.aeval_gen_eq_zero`: every generator is annihilated by the product of the
  factors `X - μ j`;
* `JonesRep.Cable.gen_mulVec_eq_smul_iff`: the eigenvectors of a generator for the scalar of the
  top channel are the vectors fixed by the projector on the top vectors
  (`JonesRep.Cable.topGen`), a symmetric idempotent matrix
  (`JonesRep.Cable.topGen_conjTranspose`, `JonesRep.Cable.topGen_mul_self`);
* `JonesRep.Cable.exists_topGen_eq_aeval`: hence this projector is a polynomial in the
  generator (`JonesRep.eq_aeval_of_mulVec_eq_smul_iff`: for a unitary matrix annihilated by a
  product of linear factors, a Hermitian projector on the eigenspace of an isolated root of
  modulus one is the normalised product of the other factors);
* `JonesRep.Cable.gen_zero_eq_diagonal_of_cableBraid`: the first generator is diagonal, with the
  scalar of the vertex after two cables;
* `JonesRep.Cable.isBraided`: the generators are unitary and satisfy the braid relations.
-/

namespace JonesRep

open Matrix Polynomial

section Abstract

variable {N : Type*} [Fintype N] [DecidableEq N] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A projector on an eigenspace is a polynomial.** Let `G` be a unitary matrix annihilated by
the product of the factors `X - μ j`, and `T` a Hermitian idempotent matrix whose fixed vectors
are the eigenvectors of `G` for the scalar `μ t`, a scalar of modulus one different from the
other `μ j`. Then `T` is the value at `G` of the product of the other factors, normalised at
`μ t`. -/
theorem eq_aeval_of_mulVec_eq_smul_iff {G T : Matrix N N ℂ} (hG : G ∈ unitaryGroup N ℂ)
    (hTh : Tᴴ = T) (hTT : T * T = T) {μ : ι → ℂ} {t : ι} (hμ : ∀ j, j ≠ t → μ j ≠ μ t)
    (hμt : star (μ t) * μ t = 1) (h1 : aeval G (∏ j, (X - C (μ j))) = 0)
    (h2 : ∀ v, G *ᵥ v = μ t • v ↔ T *ᵥ v = v) :
    T = aeval G (C (∏ j ∈ Finset.univ.erase t, (μ t - μ j))⁻¹ *
      ∏ j ∈ Finset.univ.erase t, (X - C (μ j))) := by
  set P : ℂ[X] := ∏ j ∈ Finset.univ.erase t, (X - C (μ j)) with hP
  have hPe : P.eval (μ t) = ∏ j ∈ Finset.univ.erase t, (μ t - μ j) := by
    rw [hP, eval_prod]
    exact Finset.prod_congr rfl fun j _ => by rw [eval_sub, eval_X, eval_C]
  have hPne : ∏ j ∈ Finset.univ.erase t, (μ t - μ j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 (hμ j (Finset.ne_of_mem_erase hj)).symm
  -- the columns of `T` are eigenvectors of `G`
  have hGT : G * T = μ t • T := by
    rw [Matrix.ext_iff_mulVec]
    intro v
    rw [← mulVec_mulVec, smul_mulVec]
    exact (h2 _).2 (by rw [mulVec_mulVec, hTT])
  -- and so are its rows
  have hTG : T * G = μ t • T := by
    have h := congrArg conjTranspose hGT
    rw [conjTranspose_mul, conjTranspose_smul, hTh] at h
    have h' : T * (Gᴴ * G) = (star (μ t) • T) * G := by rw [← Matrix.mul_assoc, h]
    rw [← star_eq_conjTranspose, (mem_unitaryGroup_iff'.1 hG), Matrix.mul_one,
      Matrix.smul_mul] at h'
    conv_rhs => rw [h']
    rw [smul_smul, mul_comm, hμt, one_smul]
  -- a polynomial in `G` acts on `T` from the right through its value at `μ t`
  have hTP : T * aeval G P = P.eval (μ t) • T := by
    have hpow : ∀ k : ℕ, T * G ^ k = μ t ^ k • T := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero, Matrix.mul_one, one_smul]
      | succ k ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, hTG, smul_smul,
          pow_succ]
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Matrix.mul_add, hp, hq, eval_add, add_smul]
    | monomial k c =>
      rw [aeval_monomial, ← Algebra.smul_def, Matrix.mul_smul, hpow, eval_monomial, smul_smul]
  -- the columns of the polynomial are eigenvectors of `G`, hence fixed by `T`
  have hGP : G * aeval G P = μ t • aeval G P := by
    have h := h1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t), ← hP, map_mul, map_sub,
      aeval_X, aeval_C, sub_mul, sub_eq_zero, ← Algebra.smul_def] at h
    exact h
  have hTP' : T * aeval G P = aeval G P := by
    rw [Matrix.ext_iff_mulVec]
    intro v
    rw [← mulVec_mulVec]
    exact (h2 _).1 (by rw [mulVec_mulVec, hGP, smul_mulVec])
  rw [map_mul, aeval_C, ← Algebra.smul_def, ← hTP', hTP, hPe, smul_smul,
    inv_mul_cancel₀ hPne, one_smul]

end Abstract

namespace Cable

variable {r m n ℓ k : ℕ} {μ : ℕ → ℂ}

/-- **The annihilating polynomial of the generators of the coarse model.** If the crossing of
two cables acts on the cable space of two cables from `1` to `2 m + 1 - 2 j` by the scalar
`μ j`, for all `j ≤ m`, then every generator of the coarse face model is annihilated by the
product of the factors `X - μ j`, `j = 0, …, m`. -/
theorem aeval_gen_eq_zero
    (H2 : ∀ j, j ≤ m → ∀ w ∈ cableSpace r m 2 (2 * m + 1 - 2 * j),
      cableBraid r m 2 (2 * m + 1 - 2 * j) 0 *ᵥ w = μ j • w)
    (hk : k + 2 ≤ n) :
    aeval (Face.gen r (Adm r m) (lastBlock r m) n ℓ k) (∏ j : Fin (m + 1), (X - C (μ j))) = 0 :=
  aeval_eq_zero_of_intertwining H2 hk (coarse r m n ℓ) (coarse_injective r m n ℓ)
    coarse_mem_cableSpace (cableBraid_mulVec_coarse hk)

/-- **The top eigenspace of the generators of the coarse model.** If the crossing of two cables
acts on the cable space of two cables from `1` to `2 m + 1 - 2 j` by the scalar `μ j`, for all
`j ≤ m`, with `μ 0 = A^{-m²}` different from the other `μ j`, then the eigenvectors of a
generator of the coarse face model for the scalar `μ 0` are the vectors fixed by the projector
on the top vectors. -/
theorem gen_mulVec_eq_smul_iff
    (H2 : ∀ j, j ≤ m → ∀ w ∈ cableSpace r m 2 (2 * m + 1 - 2 * j),
      cableBraid r m 2 (2 * m + 1 - 2 * j) 0 *ᵥ w = μ j • w)
    (hm : 0 < m) (hμ0 : μ 0 = (kauffmanA r)⁻¹ ^ (m * m)) (hμ : ∀ j, 0 < j → j ≤ m → μ j ≠ μ 0)
    (hk : k + 2 ≤ n) (v : CPath r m n ℓ → ℂ) :
    Face.gen r (Adm r m) (lastBlock r m) n ℓ k *ᵥ v = μ 0 • v ↔ topGen r m n ℓ k *ᵥ v = v := by
  rw [mulVec_eq_smul_iff_of_intertwining H2 hm hμ0 hμ hk (coarse r m n ℓ)
    (coarse_injective r m n ℓ) coarse_mem_cableSpace (cableBraid_mulVec_coarse hk),
    fineTL_mulVec_coarse_eq_zero_iff hm hk]

/-- The projector on the top vectors is a symmetric real matrix. -/
theorem topGen_conjTranspose (hk : k + 2 ≤ n) : (topGen r m n ℓ k)ᴴ = topGen r m n ℓ k := by
  ext c c'
  rw [conjTranspose_apply, topGen_apply, topGen_apply]
  by_cases hag : ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → c'.1 j = c.1 j
  · have hag' : ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → c.1 j = c'.1 j := fun j hj => (hag j hj).symm
    have hcc := (CPath.agree_iff c' c (k + 1)).1 hag
    rw [if_pos hag, if_pos hag', hcc k (by omega) (by omega), hcc (k + 2) (by omega) (by omega),
      mul_comm]
    simp
  · have hag' : ¬ ∀ j : Fin (n + 1), (j : ℕ) ≠ k + 1 → c.1 j = c'.1 j :=
      fun h => hag fun j hj => (h j hj).symm
    rw [if_neg hag, if_neg hag', star_zero]

/-- The projector on the top vectors is idempotent. -/
theorem topGen_mul_self (hm : 0 < m) (hk : k + 2 ≤ n) :
    topGen r m n ℓ k * topGen r m n ℓ k = topGen r m n ℓ k := by
  ext c' c
  have h := congrFun ((fineTL_mulVec_coarse_eq_zero_iff hm hk _).1
    (fineTL_mulVec_coarse_topGen hm hk c)) c'
  exact h

/-- **The projector on the top vectors is a polynomial in the generator.** If the crossing of
two cables acts on the cable space of two cables from `1` to `2 m + 1 - 2 j` by the scalar
`μ j`, for all `j ≤ m`, with `μ 0 = A^{-m²}` different from the other `μ j`, then the projector
on the top vectors of the cables `k`, `k + 1` is a polynomial in the generator `k` of the coarse
face model. -/
theorem exists_topGen_eq_aeval
    (H2 : ∀ j, j ≤ m → ∀ w ∈ cableSpace r m 2 (2 * m + 1 - 2 * j),
      cableBraid r m 2 (2 * m + 1 - 2 * j) 0 *ᵥ w = μ j • w)
    (hm : 0 < m) (hμ0 : μ 0 = (kauffmanA r)⁻¹ ^ (m * m)) (hμ : ∀ j, 0 < j → j ≤ m → μ j ≠ μ 0)
    (hk : k + 2 ≤ n) :
    ∃ q : ℂ[X], topGen r m n ℓ k = aeval (Face.gen r (Adm r m) (lastBlock r m) n ℓ k) q := by
  refine ⟨_, eq_aeval_of_mulVec_eq_smul_iff (μ := fun j : Fin (m + 1) => μ j) (t := 0)
    (gen_mem_unitaryGroup hk) (topGen_conjTranspose hk) (topGen_mul_self hm hk) ?_ ?_
    (aeval_gen_eq_zero H2 hk) (gen_mulVec_eq_smul_iff H2 hm hμ0 hμ hk)⟩
  · intro j hj
    exact hμ j (Nat.pos_of_ne_zero fun h => hj (Fin.ext h)) (Nat.lt_succ_iff.1 j.2)
  · show star (μ 0) * μ 0 = 1
    rw [hμ0, star_pow, star_inv₀, star_kauffmanA, inv_inv, ← mul_pow,
      mul_inv_cancel₀ (kauffmanA_ne_zero r), one_pow]

/-- **The first generator of the coarse model is diagonal.** If the crossing of two cables acts
on the cable space of two cables from `1` to `2 m + 1 - 2 j` by the scalar `μ j`, for all
`j ≤ m`, then the first generator of the coarse face model of `n ≥ 2` cables is the diagonal
matrix whose entry at a coarse walk is `μ j`, where `2 m + 1 - 2 j` is the vertex of the walk
after two cables. -/
theorem gen_zero_eq_diagonal_of_cableBraid
    (H2 : ∀ j, j ≤ m → ∀ w ∈ cableSpace r m 2 (2 * m + 1 - 2 * j),
      cableBraid r m 2 (2 * m + 1 - 2 * j) 0 *ᵥ w = μ j • w)
    (hn : 2 ≤ n) :
    Face.gen r (Adm r m) (lastBlock r m) n ℓ 0 =
      Matrix.diagonal fun c : CPath r m n ℓ => μ ((2 * m + 1 - c.vertex 2) / 2) := by
  rw [Matrix.ext_iff_mulVec]
  intro v
  funext c
  obtain ⟨p, hp⟩ := exists_through c
  have h1 := congrFun (cableBraid_mulVec_coarse (ℓ := ℓ) (show 0 + 2 ≤ n from hn) v) p
  rw [cableBraid_zero_mulVec_apply H2 hn (coarse_mem_cableSpace v) p,
    coarse_apply_of_through _ hp, coarse_apply_of_through _ hp, hp 2 hn, ← mul_assoc] at h1
  rw [mulVec_diagonal]
  exact (mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (coarseVec_ne_zero hp)) h1).symm

variable (r m n ℓ) in
/-- The generators of the coarse face model are unitary and satisfy the braid relations. -/
theorem isBraided : Face.IsBraided r (Adm r m) (lastBlock r m) n ℓ where
  mem_unitaryGroup _ hk := gen_mem_unitaryGroup hk
  comm _ _ hkk hk := gen_comm hkk hk
  braid _ hk := gen_braid hk

end Cable

end JonesRep
