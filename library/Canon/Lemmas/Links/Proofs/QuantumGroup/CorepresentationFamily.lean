/-
Irreducible families of unitary matrices and inequivalent irreducible corepresentations.
-/
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.ClebschGordan
import Canon.Published.QuantumGroup.CorepresentationFamily

/-!
# Families of irreducible corepresentations and their direct sums

Two definitions speak of a family of irreducible corepresentations, no two of them equivalent.
One asks for intertwiners: they are scalars on one member and vanish between two members.  The
other asks that no unitary intertwines two members, and that the members are corepresentations of
a given quantum group.  By Schur's lemma they agree on unitary corepresentations.

Likewise a corepresentation can be built from the family in two ways.  One asks that the ranges of
the intertwiners out of the family fill the space, the other that it is equivalent to a direct sum
of members.  For an irreducible family and a unitary matrix these agree, and the second always
gives the first.  The first also accepts a summand of a member, so for a reducible member they
differ.
-/

open Matrix FreeOrth CompactMatrixQuantumGroup

namespace Published.Links.QuantumGroup

open Published.QuantumGroup

universe u

variable {A : Type u} [CStarAlgebra A]

/-! ## Numbering the basis -/

section Reindex

variable {I I' K K' : Type*} [Fintype I] [Fintype I'] [Fintype K] [Fintype K']

/-- Intertwiners do not depend on how the two bases are numbered. -/
theorem submatrix_mem_intertwiners_iff (e : I' ≃ I) (f : K' ≃ K) {v : Matrix I I A}
    {w : Matrix K K A} {T : Matrix K I ℂ} :
    T.submatrix f e ∈ intertwiners (v.submatrix e e) (w.submatrix f f) ↔
      T ∈ intertwiners v w := by
  refine ⟨fun h => ?_, submatrix_mem_intertwiners e f⟩
  simpa using submatrix_mem_intertwiners e.symm f.symm h

/-- Being unitary does not depend on how the basis is numbered. -/
theorem submatrix_mem_unitary_iff [DecidableEq I] [DecidableEq I'] (e : I' ≃ I)
    {v : Matrix I I A} :
    v.submatrix e e ∈ unitary (Matrix I' I' A) ↔ v ∈ unitary (Matrix I I A) := by
  have key : ∀ x y : Matrix I I A, x.submatrix e e = y.submatrix e e ↔ x = y := fun _ _ =>
    (reindex e.symm e.symm).apply_eq_iff_eq
  simp only [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv]
  rw [← submatrix_one_equiv e, key, key]

end Reindex

/-! ## Irreducible families -/

section Irreducible

variable {J : Type*} {σ τ : J → Type*} [∀ j, Fintype (σ j)] [∀ j, DecidableEq (σ j)]
  [∀ j, Fintype (τ j)] [∀ j, DecidableEq (τ j)]

/-- The members of an irreducible family may be written in other bases. -/
theorem isIrreducibleFamily_submatrix (e : ∀ j, τ j ≃ σ j) {u : ∀ j, Matrix (σ j) (σ j) A}
    (hu : IsIrreducibleFamily u) :
    IsIrreducibleFamily fun j => (u j).submatrix (e j) (e j) where
  unitary j := (submatrix_mem_unitary_iff (e j)).2 (hu.unitary j)
  nonempty j := (e j).nonempty_congr.2 (hu.nonempty j)
  eq_smul_one j T hT := by
    obtain ⟨T, rfl⟩ := (reindex (e j).symm (e j).symm).surjective T
    obtain ⟨a, rfl⟩ := hu.eq_smul_one j T ((submatrix_mem_intertwiners_iff (e j) (e j)).1 hT)
    exact ⟨a, by simp [submatrix_smul]⟩
  eq_zero i j hij T hT := by
    obtain ⟨T, rfl⟩ := (reindex (e j).symm (e i).symm).surjective T
    rw [hu.eq_zero i j hij T ((submatrix_mem_intertwiners_iff (e i) (e j)).1 hT)]
    simp

/-- The intertwiner form of irreducibility does not depend on how the bases are numbered. -/
theorem isIrreducibleFamily_submatrix_iff (e : ∀ j, τ j ≃ σ j)
    {u : ∀ j, Matrix (σ j) (σ j) A} :
    IsIrreducibleFamily (fun j => (u j).submatrix (e j) (e j)) ↔ IsIrreducibleFamily u := by
  refine ⟨fun h => ?_, isIrreducibleFamily_submatrix e⟩
  simpa using isIrreducibleFamily_submatrix (fun j => (e j).symm) h

/-- A family of unitary corepresentations consists of mutually inequivalent irreducible ones, in
the sense of `Published.QuantumGroup.IsInequivalentIrreducible`, exactly when it satisfies
`FreeOrth.IsIrreducibleFamily`.  The second notion does not mention the comultiplication, so that
the members are corepresentations is stated apart. -/
theorem isInequivalentIrreducible_iff_isIrreducibleFamily {d : J → ℕ}
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {u : ∀ j, Matrix (Fin (d j)) (Fin (d j)) A} :
    IsInequivalentIrreducible Δ u ↔
      (∀ j, IsUnitaryCorepMatrix Δ (u j)) ∧ IsIrreducibleFamily u := by
  constructor
  · rintro ⟨hu, h, h'⟩
    refine ⟨hu, fun j => (hu j).mem_unitary, fun j => ⟨⟨0, (h j).1⟩⟩, fun j => (h j).2,
      fun i j hij T hT => ?_⟩
    by_contra hne
    obtain ⟨U, hU, h1, h2⟩ := exists_unitary_of_irreducible (hu i).mem_unitary (hu j).mem_unitary
      (h i).2 (h j).2 hT hne
    exact h' hij ⟨U, h1, h2, hU⟩
  · rintro ⟨hu, h⟩
    refine ⟨hu, fun j => ⟨Fin.pos_iff_nonempty.2 (h.nonempty j), h.eq_smul_one j⟩,
      fun i j hij ⟨T, h1, _, h3⟩ => ?_⟩
    have := h.nonempty i
    rw [h.eq_zero i j hij T h3, Matrix.mul_zero] at h1
    exact zero_ne_one h1

/-- The same for a family whose members are written in arbitrary finite bases: they are numbered
before `Published.QuantumGroup.IsInequivalentIrreducible` is applied, and the condition
`FreeOrth.IsIrreducibleFamily` on the given matrices does not depend on the numbering. -/
theorem isInequivalentIrreducible_submatrix_iff_isIrreducibleFamily {d : J → ℕ}
    (e : ∀ j, Fin (d j) ≃ σ j) {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
    {u : ∀ j, Matrix (σ j) (σ j) A} :
    IsInequivalentIrreducible Δ (fun j => (u j).submatrix (e j) (e j)) ↔
      (∀ j, IsUnitaryCorepMatrix Δ ((u j).submatrix (e j) (e j))) ∧ IsIrreducibleFamily u := by
  rw [isInequivalentIrreducible_iff_isIrreducibleFamily, isIrreducibleFamily_submatrix_iff]

end Irreducible

/-! ## Direct sums of members -/

section DirectSum

variable {J : Type*} {σ : J → Type*} [∀ j, Fintype (σ j)] [∀ j, DecidableEq (σ j)]
  {I : Type*} [Fintype I] [DecidableEq I]

/-- Isometric intertwiners with orthogonal ranges that fill the space combine to a unitary
intertwiner out of the direct sum. -/
theorem isUnitarilyEquivalent_blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o]
    {τ : o → Type*} [∀ a, Fintype (τ a)] [∀ a, DecidableEq (τ a)] {w : ∀ a, Matrix (τ a) (τ a) A}
    {v : Matrix I I A} (hw : ∀ a, w a ∈ unitary (Matrix (τ a) (τ a) A))
    (S : ∀ a, Matrix I (τ a) ℂ) (hS : ∀ a, S a ∈ intertwiners (w a) v)
    (h1 : ∀ a, (S a)ᴴ * S a = 1) (h0 : ∀ a b, a ≠ b → (S a)ᴴ * S b = 0)
    (hsum : ∑ a, S a * (S a)ᴴ = 1) : IsUnitarilyEquivalent (blockDiagonal' w) v := by
  refine ⟨∑ a, S a * (blockIncl a)ᴴ, ?_, ?_, ?_⟩
  · simp only [conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sum_mul,
      Matrix.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) sum_blockIncl
    rw [Finset.sum_eq_single a (fun b _ hb => ?_) (by simp)]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (S a)ᴴ, h1, Matrix.one_mul]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (S _)ᴴ, h0 _ _ (by tauto), Matrix.zero_mul,
        Matrix.mul_zero]
  · simp only [conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sum_mul,
      Matrix.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hsum
    rw [Finset.sum_eq_single a (fun b _ hb => ?_) (by simp)]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (blockIncl a)ᴴ, blockIncl_conjTranspose_mul_self,
        Matrix.one_mul]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (blockIncl _)ᴴ,
        blockIncl_conjTranspose_mul_of_ne (by tauto), Matrix.zero_mul, Matrix.mul_zero]
  · exact mem_intertwiners.1 (sum_mem fun a _ => mul_mem_intertwiners (hS a)
      (conjTranspose_mem_intertwiners (hw a) (blockDiagonal'_mem_unitary hw)
        (blockIncl_mem_intertwiners w a)))

omit [∀ j, DecidableEq (σ j)] in
/-- Whether a family generates a matrix does not depend on how the bases are numbered. -/
theorem isGenerated_submatrix {τ : J → Type*} [∀ j, Fintype (τ j)] {I' : Type*} [Fintype I']
    [DecidableEq I'] (e : ∀ j, τ j ≃ σ j) (f : I' ≃ I) {u : ∀ j, Matrix (σ j) (σ j) A}
    {v : Matrix I I A} (h : IsGenerated u v) :
    IsGenerated (fun j => (u j).submatrix (e j) (e j)) (v.submatrix f f) := by
  obtain ⟨N, g, T, hT, h1⟩ := h
  refine ⟨N, g, fun k => (T k).submatrix f (e (g k)),
    fun k => submatrix_mem_intertwiners (e (g k)) f (hT k), ?_⟩
  rw [← submatrix_one_equiv f, ← h1]
  ext i j
  simp [Matrix.sum_apply]

variable {d : J → ℕ} {m : ℕ} {u : ∀ j, Matrix (Fin (d j)) (Fin (d j)) A}
  {v : Matrix (Fin m) (Fin m) A}

/-- A direct sum of members of a family, in the sense of `Published.QuantumGroup.IsDirectSumOf`,
is generated by the family in the sense of `FreeOrth.IsGenerated`. -/
theorem isGenerated_of_isDirectSumOf (h : IsDirectSumOf u v) : IsGenerated u v := by
  obtain ⟨N, f, T, _, h2, h3⟩ := h
  let S : ∀ k, Matrix (Σ l, Fin (d (f l))) (Fin (d (f k))) ℂ := blockIncl
  have hS : ∀ k, S k ∈ intertwiners (u (f k)) (blockDiagonal' fun l => u (f l)) :=
    blockIncl_mem_intertwiners _
  refine ⟨N, f, fun k => T * S k, fun k => mul_mem_intertwiners h3 (hS k), ?_⟩
  calc ∑ k, T * S k * (T * S k)ᴴ = T * (∑ k, S k * (S k)ᴴ) * Tᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    _ = 1 := by rw [sum_blockIncl, Matrix.mul_one, h2]

/-- For an irreducible family `u` and a unitary matrix `v` the condition `FreeOrth.IsGenerated`,
that the ranges of the intertwiners from members of `u` to `v` fill the space, says that `v` is a
direct sum of members of `u` in the sense of `Published.QuantumGroup.IsDirectSumOf`. -/
theorem isGenerated_iff_isDirectSumOf (hu : IsIrreducibleFamily u)
    (hv : v ∈ unitary (Matrix (Fin m) (Fin m) A)) : IsGenerated u v ↔ IsDirectSumOf u v := by
  refine ⟨fun h => ?_, isGenerated_of_isDirectSumOf⟩
  obtain ⟨s, S, -, hS, h1, h0, hsum⟩ := hu.exists_decomposition hv h
  let g := (Fintype.equivFin
    (Σ j : s, Fin (Module.finrank ℂ (intertwiners (u j) v)))).symm
  refine ⟨_, fun k => (g k).1, isUnitarilyEquivalent_blockDiagonal' (fun k => hu.unitary _)
    (fun k => S (g k)) (fun k => hS _) (fun k => h1 _)
    (fun k l hkl => h0 _ _ (g.injective.ne hkl)) ?_⟩
  rw [g.sum_comp fun p => S p * (S p)ᴴ, hsum]

/-- The same for matrices written in arbitrary finite bases: these are numbered before
`Published.QuantumGroup.IsDirectSumOf` is applied, and `FreeOrth.IsGenerated` for the given
matrices does not depend on the numbering. -/
theorem isGenerated_iff_isDirectSumOf_submatrix (e : ∀ j, Fin (d j) ≃ σ j) (f : Fin m ≃ I)
    {u : ∀ j, Matrix (σ j) (σ j) A} {v : Matrix I I A} (hu : IsIrreducibleFamily u)
    (hv : v ∈ unitary (Matrix I I A)) :
    IsGenerated u v ↔
      IsDirectSumOf (fun j => (u j).submatrix (e j) (e j)) (v.submatrix f f) := by
  rw [← isGenerated_iff_isDirectSumOf (isIrreducibleFamily_submatrix e hu)
    ((submatrix_mem_unitary_iff f).2 hv)]
  refine ⟨isGenerated_submatrix e f, fun h => ?_⟩
  simpa using isGenerated_submatrix (fun j => (e j).symm) f.symm h

/-- For a reducible member the notions differ.  The trivial corepresentation is a summand of the
trivial corepresentation of dimension two, hence generated by it in the sense of
`FreeOrth.IsGenerated`, and it is no direct sum of copies of it. -/
theorem isGenerated_and_not_isDirectSumOf :
    IsGenerated (σ := fun _ : Unit => Fin 2) (fun _ => (1 : Matrix (Fin 2) (Fin 2) A))
        (1 : Matrix (Fin 1) (Fin 1) A) ∧
      ¬IsDirectSumOf (d := fun _ : Unit => 2) (fun _ => (1 : Matrix (Fin 2) (Fin 2) A))
        (1 : Matrix (Fin 1) (Fin 1) A) := by
  constructor
  · refine ⟨1, fun _ => (), fun _ => of fun _ j => if j = 0 then 1 else 0,
      fun _ => by simp [mem_intertwiners], ?_⟩
    ext i j
    obtain rfl := Subsingleton.elim i j
    simp [Matrix.mul_apply]
  · rintro ⟨N, f, T, h1, h2, -⟩
    have h := Matrix.trace_mul_comm Tᴴ T
    rw [h1, h2, Matrix.trace_one, Matrix.trace_one, Fintype.card_sigma] at h
    have h' : N * 2 = 1 := by
      simpa using (Nat.cast_injective (R := ℂ) h)
    omega

end DirectSum

end Published.Links.QuantumGroup
