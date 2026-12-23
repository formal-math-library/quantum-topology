import Canon.Lemmas.Supplements.WebsterWilliamson.CrossingMinor
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.MatrixStack
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WordWeb

/-!
# Block diagonal matrices and their blocks

The group of the invertible block diagonal matrices for a partition of the indices is the product of
the groups of the blocks.

## Main definitions

* `WebsterWilliamson.blockSubgroup.IsBlocks b r`: the maps `r i` enumerate the blocks of the
  partition `b`.
* `WebsterWilliamson.blockSubgroup.IsBlocks.equiv`: the isomorphism with the product of the groups
  of the blocks.

## Main results

* `WebsterWilliamson.blockSubgroup.IsBlocks.existsUnique_symm`: several partitions at once.
-/

open Matrix

noncomputable section

namespace WebsterWilliamson

namespace blockSubgroup

variable {N : ℕ} {b : Fin N → Fin N} {ι : Type*} {m : ι → ℕ} {A B : Type*} [CommRing A] [CommRing B]

/-- The embeddings whose ranges are the blocks of a partition. -/
structure IsBlocks (b : Fin N → Fin N) (r : ∀ i, Fin (m i) ↪ Fin N) : Prop where
  mem_range (i : ι) (j : Fin (m i)) (q : Fin N) : b (r i j) = b q → q ∈ Set.range (r i)
  eq (i : ι) (j j' : Fin (m i)) : b (r i j) = b (r i j')
  injective : Function.Injective fun x : Σ i, Fin (m i) ↦ r x.1 x.2
  surjective (q : Fin N) : ∃ i j, r i j = q

namespace IsBlocks

variable {r : ∀ i, Fin (m i) ↪ Fin N} (h : IsBlocks b r)

variable (A) in
/-- The blocks of a block diagonal matrix. -/
def toFamily : blockSubgroup b A →* ∀ i, GL (Fin (m i)) A :=
  MonoidHom.pi fun i ↦ corner A (r i) (h.mem_range i)

include h in
theorem bijective_toFamily [Finite ι] : Function.Bijective (h.toFamily A) := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun g g' hg ↦ Subtype.ext (Units.ext (ext fun p q ↦ ?_)), fun G ↦ ?_⟩
  · by_cases hpq : b p = b q
    · obtain ⟨i, j, rfl⟩ := h.surjective p
      obtain ⟨j', rfl⟩ := h.mem_range i j q hpq
      exact congr(($hg i).1 j j')
    · rw [g.2 p q hpq, g'.2 p q hpq]
  · let e := Equiv.ofBijective _ ⟨h.injective, fun q ↦ by
      obtain ⟨i, j, h⟩ := h.surjective q
      exact ⟨⟨i, j⟩, h⟩⟩
    let M (G : ∀ i, GL (Fin (m i)) A) := (blockDiagonal' fun i ↦ (G i).1).submatrix e.symm e.symm
    have hM (G G') : M G * M G' = M (G * G') := by
      rw [submatrix_mul_equiv, ← blockDiagonal'_mul]
      rfl
    have hM' : M 1 = 1 := by
      refine Eq.trans ?_ (submatrix_one_equiv e.symm)
      exact congrArg (submatrix · e.symm e.symm) blockDiagonal'_one
    refine ⟨⟨⟨M G, M G⁻¹, ?_, ?_⟩, fun p q hpq ↦ ?_⟩, funext fun i ↦ Units.ext (ext fun j j' ↦ ?_)⟩
    · rw [hM, mul_inv_cancel, hM']
    · rw [hM, inv_mul_cancel, hM']
    · obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective p
      obtain ⟨⟨i', j'⟩, rfl⟩ := e.surjective q
      change blockDiagonal' (fun i ↦ (G i).1) (e.symm (e ⟨i, j⟩)) (e.symm (e ⟨i', j'⟩)) = 0
      rw [e.symm_apply_apply, e.symm_apply_apply]
      refine blockDiagonal'_apply_ne _ _ _ ?_
      rintro rfl
      exact hpq (h.eq i j j')
    · change blockDiagonal' (fun i ↦ (G i).1) (e.symm (e ⟨i, j⟩)) (e.symm (e ⟨i, j'⟩)) = _
      rw [e.symm_apply_apply, e.symm_apply_apply, blockDiagonal'_apply_eq]

/-- The group of the block diagonal matrices is the product of the groups of the blocks. -/
def equiv [Finite ι] : blockSubgroup b A ≃* ∀ i, GL (Fin (m i)) A :=
  MulEquiv.ofBijective (h.toFamily A) h.bijective_toFamily

theorem equiv_symm_apply [Finite ι] (G : ∀ i, GL (Fin (m i)) A) (i : ι) (j j' : Fin (m i)) :
    (h.equiv.symm G).1.1 (r i j) (r i j') = (G i).1 j j' :=
  congr(($(h.equiv.apply_symm_apply G) i).1 j j')

theorem map_equiv_symm [Finite ι] (f : A →+* B) (G : ∀ i, GL (Fin (m i)) A) :
    blockSubgroup.map b f (h.equiv.symm G) =
      h.equiv.symm fun i ↦ GeneralLinearGroup.map f (G i) :=
  h.equiv.eq_symm_apply.2 <| funext fun i ↦ Units.ext <| ext fun j j' ↦
    congrArg f (h.equiv_symm_apply G i j j')

/-- Matrices with given blocks are block diagonal matrices for several partitions, if every block
belongs to one of the partitions. -/
theorem existsUnique_symm {V T : Type*} [Finite V] {f : V → T} {m : V → ℕ} {b : T → Fin N → Fin N}
    {r : ∀ t (v : {v // f v = t}), Fin (m v) ↪ Fin N} (h : ∀ t, IsBlocks (b t) (r t))
    (M : ∀ t, blockSubgroup (b t) A) :
    ∃! x : ∀ v, GL (Fin (m v)) A, ∀ t, (h t).equiv.symm (fun v ↦ x v) = M t := by
  refine ⟨fun v ↦ (h (f v)).equiv (M _) ⟨v, rfl⟩, fun t ↦ ?_, fun x hx ↦ funext fun v ↦ ?_⟩
  · refine (h t).equiv.symm_apply_eq.2 (funext ?_)
    rintro ⟨v, rfl⟩
    rfl
  · exact congr($((h (f v)).equiv.symm_apply_eq.1 (hx (f v))) ⟨v, rfl⟩)

end IsBlocks

end blockSubgroup

section Intervals

variable {N : ℕ}

theorem blockSubgroup_intervals_le {K K' : Set ℕ} (h : K ⊆ K') {A : Type*} [CommRing A] :
    blockSubgroup (intervals (N := N) K') A ≤ blockSubgroup (intervals K) A :=
  fun _ hM p q hpq ↦ hM p q fun h' ↦ hpq <|
    intervals_eq_iff.2 fun c hc ↦ intervals_eq_iff.1 h' c (h hc)

/-- The matrix of two neighbouring blocks of a block diagonal matrix. -/
theorem submatrix_eq_blocks {A : Type*} [CommRing A] {b : Fin N → Fin N} (M : blockSubgroup b A)
    {m a a' : ℕ} (h : a + a' = m) {r : Fin m → Fin N} {s : Fin a → Fin N} {s' : Fin a' → Fin N}
    (hs : ∀ x, r (finCongr h (Fin.castAdd a' x)) = s x)
    (hs' : ∀ x, r (finCongr h (Fin.natAdd a x)) = s' x) (hb : ∀ x x', b (s x) ≠ b (s' x'))
    {G : GL (Fin a) A × GL (Fin a') A} (hG : M.1.1.submatrix s s = G.1.1)
    (hG' : M.1.1.submatrix s' s' = G.2.1) : M.1.1.submatrix r r = (blocks h G).1 := by
  let e := finSumFinEquiv.trans (finCongr h)
  have h₁ : (M.1.1.submatrix r r).submatrix e e = (blocks h G).1.submatrix e e := by
    rw [submatrix_blocks, ← hG, ← hG']
    refine ext fun x y ↦ ?_
    obtain x | x := x <;> obtain y | y := y
    · exact congrArg₂ M.1.1 (hs x) (hs y)
    · exact (congrArg₂ M.1.1 (hs x) (hs' y)).trans (M.2 _ _ (hb x y))
    · exact (congrArg₂ M.1.1 (hs' x) (hs y)).trans (M.2 _ _ (hb y x).symm)
    · exact congrArg₂ M.1.1 (hs' x) (hs' y)
  refine ext fun x y ↦ ?_
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  exact congr($h₁ x y)

end Intervals

end WebsterWilliamson
