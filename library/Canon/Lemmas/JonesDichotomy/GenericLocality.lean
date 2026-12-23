import Canon.Lemmas.JonesApproximation.QubitCode
import Canon.Lemmas.JonesDichotomy.GenericPlat

/-!
# Locality of the generic path model

A matrix `X` on the walks of `N` steps is *local* at the strands `s, …, s + m - 1`, with the
matrix `x` on the walks of `m` steps from `1` to `ℓ'` as its small form, when on the walks that
visit the vertex `1` at the position `s` and the vertex `ℓ'` at the position `s + m` it acts on
the part of the walk between these positions by `x` and leaves the rest of the walk alone
(`JonesRep.Generic.IsLocal`). Local matrices are closed under sums, multiples and products, the
small forms being combined in the same way.

In the generic path model the generators of the Temperley–Lieb algebra at the strands of a block
are local, with the generators of the block as small forms; so are the diagonal matrices that
read a vertex of the block. Hence every operator that is built from the generators of a block —
the projectors `e_i / δ`, twists, products of them — acts on the qubit code of a register as its
small form acts on the code of the block.

* `JonesRep.Generic.IsLocal`, with `IsLocal.one`, `IsLocal.add`, `IsLocal.sub`, `IsLocal.smul`,
  `IsLocal.mul`, `IsLocal.apply`, `IsLocal.mulVec`.
* `JonesRep.Generic.isLocal_tl`, `JonesRep.Generic.isLocal_diagonal_vertex`.
* `JonesRep.Generic.IsLocal.mulVec_codeVec`: a local matrix whose small form acts on the code
  walks of a block of qubits as a matrix `a` on bit strings sends code vectors of the register
  to code vectors, by `a` placed on the qubits of the block.
-/

namespace JonesRep.Generic

open Matrix JonesApproximation

variable {r N m s ℓ ℓ' : ℕ}

/-! ### Local matrices -/

/-- The matrix `X` on the walks of `N` steps is local at the strands `s, …, s + m - 1` with small
form `x`, a matrix on the walks of `m` steps from `1` to `ℓ'`: multiplied on either side by the
projection to the walks whose part between the positions `s` and `s + m` is a walk from `1` to
`ℓ'`, it is the block matrix of `x`. -/
def IsLocal (hsm : s + m ≤ N) (X : Matrix (Path r N ℓ) (Path r N ℓ) ℂ)
    (x : Matrix (Path r m ℓ') (Path r m ℓ') ℂ) : Prop :=
  X * blockMatrix hsm (1 : Matrix (Path r m ℓ') (Path r m ℓ') ℂ) = blockMatrix hsm x ∧
    blockMatrix hsm (1 : Matrix (Path r m ℓ') (Path r m ℓ') ℂ) * X = blockMatrix hsm x

/-- The unit matrix is local, with the unit matrix as small form. -/
theorem IsLocal.one (hsm : s + m ≤ N) :
    IsLocal (r := r) (ℓ := ℓ) (ℓ' := ℓ') hsm 1 1 :=
  ⟨Matrix.one_mul _, Matrix.mul_one _⟩

/-- A sum of local matrices is local, with the sum of the small forms. -/
theorem IsLocal.add {hsm : s + m ≤ N} {X Y : Matrix (Path r N ℓ) (Path r N ℓ) ℂ}
    {x y : Matrix (Path r m ℓ') (Path r m ℓ') ℂ} (hX : IsLocal hsm X x) (hY : IsLocal hsm Y y) :
    IsLocal hsm (X + Y) (x + y) :=
  ⟨by rw [add_mul, hX.1, hY.1, blockMatrix_add], by rw [mul_add, hX.2, hY.2, blockMatrix_add]⟩

/-- A multiple of a local matrix is local, with the multiple of the small form. -/
theorem IsLocal.smul {hsm : s + m ≤ N} {X : Matrix (Path r N ℓ) (Path r N ℓ) ℂ}
    {x : Matrix (Path r m ℓ') (Path r m ℓ') ℂ} (c : ℂ) (hX : IsLocal hsm X x) :
    IsLocal hsm (c • X) (c • x) :=
  ⟨by rw [Matrix.smul_mul, hX.1, blockMatrix_smul],
    by rw [Matrix.mul_smul, hX.2, blockMatrix_smul]⟩

/-- A difference of local matrices is local, with the difference of the small forms. -/
theorem IsLocal.sub {hsm : s + m ≤ N} {X Y : Matrix (Path r N ℓ) (Path r N ℓ) ℂ}
    {x y : Matrix (Path r m ℓ') (Path r m ℓ') ℂ} (hX : IsLocal hsm X x) (hY : IsLocal hsm Y y) :
    IsLocal hsm (X - Y) (x - y) :=
  ⟨by rw [sub_mul, hX.1, hY.1, blockMatrix_sub], by rw [mul_sub, hX.2, hY.2, blockMatrix_sub]⟩

/-- A product of local matrices is local, with the product of the small forms. -/
theorem IsLocal.mul {hsm : s + m ≤ N} {X Y : Matrix (Path r N ℓ) (Path r N ℓ) ℂ}
    {x y : Matrix (Path r m ℓ') (Path r m ℓ') ℂ} (hX : IsLocal hsm X x) (hY : IsLocal hsm Y y) :
    IsLocal hsm (X * Y) (x * y) := by
  have e1 : (blockMatrix hsm y : Matrix (Path r N ℓ) (Path r N ℓ) ℂ) =
      blockMatrix hsm (1 : Matrix (Path r m ℓ') (Path r m ℓ') ℂ) * blockMatrix hsm y := by
    rw [← blockMatrix_mul, Matrix.one_mul]
  have e2 : (blockMatrix hsm x : Matrix (Path r N ℓ) (Path r N ℓ) ℂ) =
      blockMatrix hsm x * blockMatrix hsm (1 : Matrix (Path r m ℓ') (Path r m ℓ') ℂ) := by
    rw [← blockMatrix_mul, Matrix.mul_one]
  constructor
  · rw [Matrix.mul_assoc, hY.1, e1, ← Matrix.mul_assoc, hX.1, ← blockMatrix_mul]
  · rw [← Matrix.mul_assoc, hX.2, e2, Matrix.mul_assoc, hY.2, ← blockMatrix_mul]

/-- The entries of a local matrix at a walk in the second place that visits the vertex `1` at
the position `s` and the vertex `ℓ'` at the position `s + m` are those of the block matrix of
its small form. -/
theorem IsLocal.apply {hsm : s + m ≤ N} {X : Matrix (Path r N ℓ) (Path r N ℓ) ℂ}
    {x : Matrix (Path r m ℓ') (Path r m ℓ') ℂ} (hX : IsLocal hsm X x) (P P' : Path r N ℓ)
    (hP' : IsPath r m ℓ' (P'.mid hsm)) : X P P' = blockMatrix hsm x P P' := by
  rw [← hX.1, blockMatrix_one, Matrix.mul_diagonal, if_pos hP', mul_one]

/-- On a vector supported on the walks that visit the vertex `1` at the position `s` and the
vertex `ℓ'` at the position `s + m`, a local matrix acts as the block matrix of its small
form. -/
theorem IsLocal.mulVec {hsm : s + m ≤ N} {X : Matrix (Path r N ℓ) (Path r N ℓ) ℂ}
    {x : Matrix (Path r m ℓ') (Path r m ℓ') ℂ} (hX : IsLocal hsm X x)
    (ψ : Path r N ℓ → ℂ) (hψ : ∀ P, ψ P ≠ 0 → IsPath r m ℓ' (P.mid hsm)) :
    X *ᵥ ψ = blockMatrix hsm x *ᵥ ψ := by
  funext P
  change ∑ P', X P P' * ψ P' = ∑ P', blockMatrix hsm x P P' * ψ P'
  refine Finset.sum_congr rfl fun P' _ => ?_
  by_cases h : ψ P' = 0
  · rw [h, mul_zero, mul_zero]
  · rw [hX.apply P P' (hψ P' h)]

/-! ### The generators -/

/-- The matrix of the generator `s + i` of the generic path model on the walks of `N` steps, at
a pair of walks the second of which has a walk from `1` to `ℓ'` as its part between the positions
`s` and `s + m`: it is the entry of the block matrix of the matrix of the generator `i` on the
walks of `m` steps. -/
theorem tl_shift_apply (δ : ℂ) (hsm : s + m ≤ N) (i : Fin (m - 1)) (P P' : Path r N ℓ)
    (hP' : IsPath r m ℓ' (P'.mid hsm)) :
    tl δ r N ℓ ⟨s + i, by have := i.isLt; omega⟩ P P' =
      blockMatrix hsm (tl δ r m ℓ' i) P P' := by
  have hi := i.isLt
  by_cases h : Path.BlockRel hsm ℓ' P P'
  · rw [blockMatrix_apply_of_blockRel hsm _ h]
    have hc : (∀ j : Fin (N + 1), (j : ℕ) ≠ s + (i + 1) → P.1 j = P'.1 j) ↔
        (∀ j : Fin (m + 1), (j : ℕ) ≠ i + 1 →
          (P.midPath hsm h.1.1).1 j = (P'.midPath hsm h.1.2).1 j) := by
      refine ⟨fun h1 j hj => ?_, fun h1 j hj => ?_⟩
      · exact h1 ⟨s + j, by have := j.isLt; omega⟩ (by dsimp only; omega)
      · by_cases hjo : (j : ℕ) < s ∨ s + m < (j : ℕ)
        · exact h.2 j hjo
        · have e : j = ⟨s + ((⟨(j : ℕ) - s, by omega⟩ : Fin (m + 1)) : ℕ), by simp; omega⟩ :=
            Fin.ext (by simp; omega)
          have h2 := h1 ⟨(j : ℕ) - s, by omega⟩ (by dsimp only; omega)
          have h3 : P.1 ⟨s + ((⟨(j : ℕ) - s, by omega⟩ : Fin (m + 1)) : ℕ), by simp; omega⟩ =
              P'.1 ⟨s + ((⟨(j : ℕ) - s, by omega⟩ : Fin (m + 1)) : ℕ), by simp; omega⟩ := h2
          rw [← e] at h3
          exact h3
    have v1 := Path.vertex_midPath hsm P h.1.1 (k := i + 1) (by omega)
    have v3 := Path.vertex_midPath hsm P' h.1.2 (k := i) (by omega)
    have v4 := Path.vertex_midPath hsm P' h.1.2 (k := i + 2) (by omega)
    unfold tl
    rw [v1, v3, v4]
    simp only [add_assoc, hc]
  · rw [blockMatrix_apply_of_not_blockRel hsm _ h]
    unfold tl
    rw [if_neg]
    rintro ⟨h1, -⟩
    apply h
    have e0 : P.1 ⟨s, by omega⟩ = P'.1 ⟨s, by omega⟩ := h1 _ (by dsimp only; omega)
    have em : P.1 ⟨s + m, by omega⟩ = P'.1 ⟨s + m, by omega⟩ :=
      h1 _ (by dsimp only; omega)
    have hP'' := (P'.isPath_mid_iff hsm).mp hP'
    refine ⟨⟨(P.isPath_mid_iff hsm).mpr ?_, hP'⟩,
      fun j hj => h1 j (by dsimp only; omega)⟩
    rw [e0, em]
    exact hP''

/-- The matrix of the generator `s + i` of the generic path model has no entry between a walk
whose part between the positions `s` and `s + m` is a walk from `1` to `ℓ'` and a walk whose part
is not: the generator changes no vertex at the two ends of the block. -/
theorem tl_shift_apply_eq_zero (δ : ℂ) (hsm : s + m ≤ N) (i : Fin (m - 1)) (P P' : Path r N ℓ)
    (hP : IsPath r m ℓ' (P.mid hsm)) (hP' : ¬ IsPath r m ℓ' (P'.mid hsm)) :
    tl δ r N ℓ ⟨s + i, by have := i.isLt; omega⟩ P P' = 0 := by
  have hi := i.isLt
  unfold tl
  rw [if_neg]
  rintro ⟨h1, -⟩
  apply hP'
  have e0 : P.1 ⟨s, by omega⟩ = P'.1 ⟨s, by omega⟩ := h1 _ (by dsimp only; omega)
  have em : P.1 ⟨s + m, by omega⟩ = P'.1 ⟨s + m, by omega⟩ := h1 _ (by dsimp only; omega)
  have hP'' := (P.isPath_mid_iff hsm).mp hP
  refine (P'.isPath_mid_iff hsm).mpr ?_
  rw [← e0, ← em]
  exact hP''

/-- **Locality of the generators.** In the generic path model the matrix of the generator
`s + i` on the walks of `N` steps is local at the strands `s, …, s + m - 1`, with the matrix of
the generator `i` on the walks of `m` steps as its small form. -/
theorem isLocal_tl (δ : ℂ) (hsm : s + m ≤ N) (i : Fin (m - 1)) :
    IsLocal hsm (tl δ r N ℓ ⟨s + i, by have := i.isLt; omega⟩) (tl δ r m ℓ' i) := by
  constructor
  · ext P P'
    rw [blockMatrix_one, Matrix.mul_diagonal]
    by_cases hP' : IsPath r m ℓ' (P'.mid hsm)
    · rw [if_pos hP', mul_one, tl_shift_apply δ hsm i P P' hP']
    · rw [if_neg hP', mul_zero, blockMatrix_apply_of_not_blockRel hsm _ (fun h => hP' h.1.2)]
  · ext P P'
    rw [blockMatrix_one, Matrix.diagonal_mul]
    by_cases hP : IsPath r m ℓ' (P.mid hsm)
    · rw [if_pos hP, one_mul]
      by_cases hP' : IsPath r m ℓ' (P'.mid hsm)
      · exact tl_shift_apply δ hsm i P P' hP'
      · rw [tl_shift_apply_eq_zero δ hsm i P P' hP hP',
          blockMatrix_apply_of_not_blockRel hsm _ (fun h => hP' h.1.2)]
    · rw [if_neg hP, zero_mul, blockMatrix_apply_of_not_blockRel hsm _ (fun h => hP h.1.1)]

/-! ### Diagonal matrices that read a vertex -/

/-- The diagonal matrix whose entry at a walk of `N` steps is a function of its vertex at the
position `s + j`, for `j ≤ m`, is local at the strands `s, …, s + m - 1`, with the diagonal
matrix of the same function of the vertex at the position `j` as its small form. -/
theorem isLocal_diagonal_vertex (hsm : s + m ≤ N) {j : ℕ} (hj : j ≤ m) (f : ℕ → ℂ) :
    IsLocal (r := r) (ℓ := ℓ) (ℓ' := ℓ') hsm
      (Matrix.diagonal fun P : Path r N ℓ => f (P.vertex (s + j)))
      (Matrix.diagonal fun q : Path r m ℓ' => f (q.vertex j)) := by
  have key : (blockMatrix hsm (Matrix.diagonal fun q : Path r m ℓ' => f (q.vertex j)) :
      Matrix (Path r N ℓ) (Path r N ℓ) ℂ) =
      Matrix.diagonal fun P : Path r N ℓ =>
        if IsPath r m ℓ' (P.mid hsm) then f (P.vertex (s + j)) else 0 := by
    ext P P'
    by_cases h : Path.BlockRel hsm ℓ' P P'
    · rw [blockMatrix_apply_of_blockRel hsm _ h]
      by_cases he : P = P'
      · subst he
        rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, if_pos h.1.1,
          Path.vertex_midPath hsm P h.1.1 hj]
      · rw [Matrix.diagonal_apply_ne _ (fun h' => he (h.eq_of_midPath_eq h')),
          Matrix.diagonal_apply_ne _ he]
    · rw [blockMatrix_apply_of_not_blockRel hsm _ h]
      by_cases he : P = P'
      · subst he
        rw [Matrix.diagonal_apply_eq, if_neg (fun h' => h (Path.BlockRel.refl h'))]
      · rw [Matrix.diagonal_apply_ne _ he]
  constructor
  · rw [key, blockMatrix_one, Matrix.diagonal_mul_diagonal]
    congr 1
    funext P
    split_ifs <;> simp
  · rw [key, blockMatrix_one, Matrix.diagonal_mul_diagonal]
    congr 1
    funext P
    split_ifs <;> simp

/-! ### The qubit code -/

variable {Q p K : ℕ}

/-- **A local matrix on the qubit code.** Let `X` be local at the strands of the qubits
`p, …, p + K - 1` of a register of `Q` qubits, and let its small form `x` act on the code walks
of the block as a matrix `a` on the bit strings of `K` qubits: the entries of `x` at two code
walks are the entries of `a`, and its entries at a walk that is not a code walk and a code walk
vanish. Then `X` sends the code vector of a vector `v` to the code vector of the image of `v`
under `a` placed on these qubits. -/
theorem IsLocal.mulVec_codeVec (hr : 4 ≤ r) (hK : p + K ≤ Q) {hsm : 4 * p + 4 * K ≤ 4 * Q}
    {X : Matrix (Path r (4 * Q) 1) (Path r (4 * Q) 1) ℂ}
    {x : Matrix (Path r (4 * K) 1) (Path r (4 * K) 1) ℂ} (hX : IsLocal hsm X x)
    (a : Matrix (Fin K → Bool) (Fin K → Bool) ℂ)
    (h1 : ∀ β β', x (codeWalk hr β) (codeWalk hr β') = a β β')
    (h2 : ∀ q β', codeWalk hr (decode q) ≠ q → x q (codeWalk hr β') = 0)
    (v : (Fin Q → Bool) → ℂ) :
    X *ᵥ codeVec hr v = codeVec hr (Quantum.placeGate a Q p hK *ᵥ v) := by
  rw [hX.mulVec (codeVec hr v), blockMatrix_mulVec_codeVec hr hK hsm x a h1 h2 v]
  intro P hP
  have hcode : codeWalk hr (decode P) = P := by
    by_contra hne
    exact hP (codeVec_of_ne hr v hne)
  rw [← hcode]
  exact isPath_mid_codeWalk hr hK hsm (decode P)

end JonesRep.Generic
