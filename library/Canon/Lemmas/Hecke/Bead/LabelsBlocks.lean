import Canon.Lemmas.Hecke.Bead.LabelsImage
import Canon.Lemmas.Hecke.Bead.Trace
import Canon.Lemmas.KazhdanWenzl.YoungLabels
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# The blocks of the path representation

The paths that end at an alcove diagram carry a representation of the Hecke algebra, a block of
the path representation. Together the blocks are surjective onto the product of the matrix
algebras, and their common kernel is the kernel of the path representation. The restriction of
the block of a diagram to one strand fewer is the sum of the blocks of its predecessors, and on
the block of a row every generator acts by `q`.

## Main results

* `HeckeAlgebraB.Bead.blocks_surjective`: the blocks are jointly surjective.
* `HeckeAlgebraB.Bead.blockRep_incl`: the branching rule.
* `HeckeAlgebraB.Bead.blockRep_T_of_row`: the block of a row.
-/

open scoped Matrix

namespace HeckeAlgebraB

namespace Bead

open KazhdanWenzl YoungDiagram TensorRep

variable {k K n : ℕ} [NeZero (k + K)]

/-- The paths that end at an alcove diagram. -/
abbrev Fiber (μ : Alc k (k + K) n) : Type :=
  {p : Path (k + K) k n // p.finish = labelBeads μ}

/-- The matrices on the paths to a diagram respect products. -/
theorem rep_mul_submatrix (hl : 3 ≤ k + K) (μ : Alc k (k + K) n)
    (x y : HeckeAlgebraB ℂ (root (k + K) - 1) (root (k + K)) n) :
    (rep hl k n (x * y)).submatrix (Subtype.val : Fiber μ → Path (k + K) k n)
        (Subtype.val : Fiber μ → Path (k + K) k n) =
      (rep hl k n x).submatrix (Subtype.val : Fiber μ → Path (k + K) k n)
        (Subtype.val : Fiber μ → Path (k + K) k n) *
        (rep hl k n y).submatrix (Subtype.val : Fiber μ → Path (k + K) k n)
        (Subtype.val : Fiber μ → Path (k + K) k n) := by
  ext g f
  rw [map_mul, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine (Finset.sum_subset (Finset.subset_univ
    (Finset.univ.filter fun p : Path (k + K) k n => p.finish = labelBeads μ)) ?_).symm.trans ?_
  · intro p _ hp
    rw [rep_apply_eq_zero hl x (fun e => hp (by simp [← e, g.2])), zero_mul]
  · rw [Finset.sum_subtype (Finset.univ.filter fun p : Path (k + K) k n =>
      p.finish = labelBeads μ) (p := fun p => p.finish = labelBeads μ) (fun p => by simp)]
    rfl

/-- The block of an alcove diagram in the path representation. -/
noncomputable def blockRep (hl : 3 ≤ k + K) (μ : Alc k (k + K) n) :
    HeckeAlgebraB ℂ (root (k + K) - 1) (root (k + K)) n →ₐ[ℂ]
      Matrix (Fiber μ) (Fiber μ) ℂ where
  toFun x := (rep hl k n x).submatrix Subtype.val Subtype.val
  map_one' := by rw [map_one, Matrix.submatrix_one _ Subtype.coe_injective]
  map_mul' := rep_mul_submatrix hl μ
  map_zero' := by simp
  map_add' x y := by simp [Matrix.submatrix_add]
  commutes' r := by
    ext g f
    simp [Matrix.algebraMap_matrix_apply, Subtype.coe_injective.eq_iff]

/-- The entries of a block. -/
theorem blockRep_apply (hl : 3 ≤ k + K) (μ : Alc k (k + K) n)
    (x : HeckeAlgebraB ℂ (root (k + K) - 1) (root (k + K)) n) (g f : Fiber μ) :
    blockRep hl μ x g f = rep hl k n x g.1 f.1 :=
  rfl

omit [NeZero (k + K)] in
/-- Every diagram is the end of some path. -/
theorem nonempty_fiber (hk : 2 ≤ k) (hK : 0 < K) (μ : Alc k (k + K) n) : Nonempty (Fiber μ) :=
  (exists_path_finish hk hK n μ).elim fun p hp => ⟨⟨p, hp⟩⟩

omit [NeZero (k + K)] in
/-- Every path ends at exactly one diagram. -/
theorem fiber_val_bijective (hk : 2 ≤ k) :
    Function.Bijective (fun x : Σ μ : Alc k (k + K) n, Fiber μ => x.2.1) := by
  refine ⟨?_, fun p => ?_⟩
  · rintro ⟨μ, p, hp⟩ ⟨ν, q, hq⟩ (rfl : p = q)
    obtain rfl := labelBeads_injective (hp.symm.trans hq)
    rfl
  · obtain ⟨μ, hμ⟩ := exists_label_finish hk n p
    exact ⟨⟨μ, p, hμ.symm⟩, rfl⟩

/-- An element vanishes in the path representation exactly when it vanishes in every block. -/
theorem rep_eq_zero_iff (hl : 3 ≤ k + K) (hk : 2 ≤ k)
    (x : HeckeAlgebraB ℂ (root (k + K) - 1) (root (k + K)) n) :
    rep hl k n x = 0 ↔ ∀ μ : Alc k (k + K) n, blockRep hl μ x = 0 := by
  refine ⟨fun h μ => ?_, fun h => ?_⟩
  · ext g f
    rw [blockRep_apply, h]
    rfl
  · ext g f
    by_cases hgf : g.finish = f.finish
    · obtain ⟨μ, hμ⟩ := exists_label_finish hk n f
      have := congrFun (congrFun (h μ) ⟨g, hgf.trans hμ.symm⟩) ⟨f, hμ.symm⟩
      exact this
    · exact rep_apply_eq_zero hl x hgf

/-- **The blocks are jointly surjective.** -/
theorem blocks_surjective (hl : 3 ≤ k + K) (hk : 2 ≤ k) (hK : 0 < K)
    (M : ∀ μ : Alc k (k + K) n, Matrix (Fiber μ) (Fiber μ) ℂ) :
    ∃ x, ∀ μ, blockRep hl μ x = M μ := by
  classical
  set e := Equiv.ofBijective _ (fiber_val_bijective (K := K) (n := n) hk)
  have hmem : (Matrix.blockDiagonal' M).submatrix e.symm e.symm ∈ (rep hl k n).range := by
    rw [mem_range_rep hl hk hK]
    intro g f hgf
    rw [Matrix.submatrix_apply]
    refine Matrix.blockDiagonal'_apply_ne M _ _ fun h => hgf ?_
    have eg : g.finish = labelBeads (e.symm g).1 :=
      (congrArg Path.finish (e.apply_symm_apply g).symm).trans (e.symm g).2.2
    have ef : f.finish = labelBeads (e.symm f).1 :=
      (congrArg Path.finish (e.apply_symm_apply f).symm).trans (e.symm f).2.2
    exact eg.trans ((congrArg labelBeads h).trans ef.symm)
  obtain ⟨x, hx⟩ := (AlgHom.mem_range _).1 hmem
  refine ⟨x, fun μ => ?_⟩
  ext g f
  have es : ∀ p : Fiber μ, e.symm p.1 = ⟨μ, p⟩ := fun p => e.symm_apply_apply ⟨μ, p⟩
  rw [blockRep_apply, hx, Matrix.submatrix_apply, es, es, Matrix.blockDiagonal'_apply_eq]

omit [NeZero (k + K)] in
/-- The residue of the move from a predecessor to a diagram. -/
theorem exists_snoc_mem_fiber (hk : 2 ≤ k) {ν : Alc k (k + K) (n + 1)}
    {μ : Alc k (k + K) n} (h : Alc.edge k (k + K) n μ ν) (q : Fiber μ) :
    ∃ p : Fiber ν, p.1.init = q.1 := by
  obtain ⟨a, ha, hν⟩ := exists_move_of_edge hk h
  refine ⟨⟨q.1.snoc a (by rw [q.2]; exact ha), by rw [Path.finish_snoc, q.2, hν]⟩, ?_⟩
  exact Subtype.ext (Fin.init_snoc (α := fun _ => ZMod (k + K)) _ _)

omit [NeZero (k + K)] in
/-- A path to a diagram is determined by the path without its last move. -/
theorem fiber_ext {ν : Alc k (k + K) (n + 1)} {p p' : Fiber ν} (h : p.1.init = p'.1.init) :
    p = p' := by
  have hf : p.1.finish = p'.1.finish := p.2.trans p'.2.symm
  rw [← p.1.snoc_init, ← p'.1.snoc_init, Path.finish_snoc, Path.finish_snoc, h] at hf
  have hlast := eq_of_move_eq (h ▸ p.1.movable_last) p'.1.movable_last hf
  refine Subtype.ext (Subtype.ext ?_)
  calc p.1.1 = Fin.snoc p.1.init.1 p.1.last := (Fin.snoc_init_self p.1.1).symm
    _ = Fin.snoc p'.1.init.1 p'.1.last := by rw [h, hlast]
    _ = p'.1.1 := Fin.snoc_init_self p'.1.1

/-- The paths to a diagram, sorted by the predecessor through which they pass. -/
noncomputable def branchEquiv (hk : 2 ≤ k) (ν : Alc k (k + K) (n + 1)) :
    (Σ μ : {μ : Alc k (k + K) n // Alc.edge k (k + K) n μ ν}, Fiber μ.1) ≃ Fiber ν :=
  Equiv.ofBijective (fun x => (exists_snoc_mem_fiber hk x.1.2 x.2).choose) <| by
    refine ⟨fun x y hxy => ?_, fun p => ?_⟩
    · have h := congrArg (fun p : Fiber ν => p.1.init) hxy
      rw [(exists_snoc_mem_fiber hk x.1.2 x.2).choose_spec,
        (exists_snoc_mem_fiber hk y.1.2 y.2).choose_spec] at h
      obtain ⟨⟨μ, hμ⟩, q, hq⟩ := x
      obtain ⟨⟨μ', hμ'⟩, q', hq'⟩ := y
      obtain rfl : q = q' := h
      obtain rfl := labelBeads_injective (hq.symm.trans hq')
      rfl
    · obtain ⟨μ, hμ⟩ := exists_label_finish hk n p.1.init
      obtain ⟨ν', he, hν'⟩ := exists_edge_of_movable hk μ (a := p.1.last)
        (hμ ▸ p.1.movable_last)
      have hν : ν' = ν := labelBeads_injective (by
        rw [hν', hμ, ← Path.finish_snoc _ _ p.1.movable_last, p.1.snoc_init, p.2])
      subst hν
      exact ⟨⟨⟨μ, he⟩, ⟨p.1.init, hμ.symm⟩⟩,
        fiber_ext (exists_snoc_mem_fiber hk he ⟨p.1.init, hμ.symm⟩).choose_spec⟩

omit [NeZero (k + K)] in
/-- The path of a pair of a predecessor and a path to it passes through this path. -/
theorem init_branchEquiv (hk : 2 ≤ k) (ν : Alc k (k + K) (n + 1))
    (x : Σ μ : {μ : Alc k (k + K) n // Alc.edge k (k + K) n μ ν}, Fiber μ.1) :
    (branchEquiv hk ν x).1.init = x.2.1 :=
  (exists_snoc_mem_fiber hk x.1.2 x.2).choose_spec

/-- **The branching rule.** On one strand fewer the block of a diagram is the sum of the blocks
of its predecessors, each once. -/
theorem blockRep_incl [DecidableEq (Alc k (k + K) n)] (hl : 3 ≤ k + K) (hk : 2 ≤ k)
    (ν : Alc k (k + K) (n + 1))
    (x : HeckeAlgebraB ℂ (root (k + K) - 1) (root (k + K)) n) :
    (blockRep hl ν (incl _ _ (Nat.le_succ n) x)).submatrix (branchEquiv hk ν)
        (branchEquiv hk ν) =
      Matrix.blockDiagonal' fun μ : {μ : Alc k (k + K) n // Alc.edge k (k + K) n μ ν} =>
        blockRep hl μ.1 x := by
  ext ⟨μ, q⟩ ⟨μ', q'⟩
  set p := branchEquiv hk ν ⟨μ, q⟩
  set p' := branchEquiv hk ν ⟨μ', q'⟩
  have hp : p.1.init = q.1 := init_branchEquiv hk ν ⟨μ, q⟩
  have hp' : p'.1.init = q'.1 := init_branchEquiv hk ν ⟨μ', q'⟩
  rw [Matrix.submatrix_apply, blockRep_apply]
  have h := rep_incl_snoc hl x p.1.init p'.1.init ⟨p.1.last, p.1.movable_last⟩
    ⟨p'.1.last, p'.1.movable_last⟩
  change rep hl k (n + 1) _ p.1 p'.1 = _
  rw [← snocEquiv.apply_symm_apply p.1, ← snocEquiv.apply_symm_apply p'.1]
  refine h.trans ?_
  change (if p.1.last = p'.1.last then rep hl k n x p.1.init p'.1.init else 0) = _
  rw [congrArg₂ (rep hl k n x) hp hp']
  by_cases hμ : μ = μ'
  · subst hμ
    rw [Matrix.blockDiagonal'_apply_eq, blockRep_apply, if_pos]
    refine eq_of_move_eq (B := labelBeads μ.1) (q.2 ▸ hp ▸ p.1.movable_last)
      (q'.2 ▸ hp' ▸ p'.1.movable_last) ?_
    have e := p.2.trans p'.2.symm
    rw [← p.1.snoc_init, ← p'.1.snoc_init, Path.finish_snoc, Path.finish_snoc, hp, hp', q.2,
      q'.2] at e
    exact e
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hμ, rep_apply_eq_zero hl, ite_self]
    rw [q.2, q'.2]
    exact fun e => hμ (Subtype.ext (labelBeads_injective e))

omit [NeZero (k + K)] in
/-- The residues along a path to a row are consecutive. -/
theorem apply_of_row (hk : 2 ≤ k) :
    ∀ (n : ℕ) (μ : Alc k (k + K) n), μ.1.1.colLen 0 ≤ 1 → ∀ (p : Fiber μ) (i : Fin n),
      p.1.1 i = ((i.val + (k - 1) : ℕ) : ZMod (k + K))
  | 0, _, _, _, i => i.elim0
  | n + 1, ν, hν, p, i => by
    obtain ⟨⟨⟨μ, hμν⟩, q⟩, rfl⟩ := (branchEquiv hk ν).surjective p
    have hinit := init_branchEquiv hk ν ⟨⟨μ, hμν⟩, q⟩
    set p := branchEquiv hk ν ⟨⟨μ, hμν⟩, q⟩
    have hμ : μ.1.1.colLen 0 ≤ 1 := (colLen_zero_le_of_le hμν).trans hν
    obtain ⟨c, hc, hcν, -, -⟩ := exists_cell_of_le_of_card hμν (by rw [ν.1.2.1, μ.1.2.1])
    have hc0 : c.1 = 0 := by
      have h1 : (c.1, 0) ∈ ν.1.1 := ν.1.1.up_left_mem le_rfl (Nat.zero_le _)
        ((mem_cells _).1 (hcν ▸ Finset.mem_insert_self c _))
      rw [mem_iff_lt_colLen] at h1
      omega
    obtain ⟨ha, hb⟩ := move_of_cells_eq_insert hk hc hcν
    have hlast : p.1.last = (YoungDiagram.beta k μ.1.1 c.1 : ZMod (k + K)) := by
      have hB : p.1.init.finish = labelBeads μ := (congrArg Path.finish hinit).trans q.2
      refine eq_of_move_eq (B := labelBeads μ) (hB ▸ p.1.movable_last) ha ?_
      calc move (labelBeads μ) p.1.last = move p.1.init.finish p.1.last := by rw [hB]
        _ = (p.1.init.snoc p.1.last p.1.movable_last).finish :=
          (Path.finish_snoc _ _ p.1.movable_last).symm
        _ = _ := ((congrArg Path.finish p.1.snoc_init).trans p.2).trans hb
    induction i using Fin.lastCases with
    | last =>
      change p.1.last = _
      rw [hlast, hc0, YoungDiagram.beta, Fin.val_last]
      have h0 : μ.1.1.rowLen 0 = n := by
        have := sum_rowLen hμ
        rwa [Finset.sum_range_one, μ.1.2.1] at this
      rw [h0]
      rfl
    | cast i =>
      have := apply_of_row hk n μ hμ q i
      rw [← hinit] at this
      exact this

/-- **The block of a row.** Every generator acts by `q`. -/
theorem blockRep_T_of_row (hl : 3 ≤ k + K) (hk : 2 ≤ k) (μ : Alc k (k + K) n)
    (hμ : μ.1.1.colLen 0 ≤ 1) (i : Fin (n - 1)) :
    blockRep hl μ (T _ _ i) = root (k + K) • (1 : Matrix (Fiber μ) (Fiber μ) ℂ) := by
  classical
  ext g f
  have hR : f.1.1 (posR i) = f.1.1 (posL i) + 1 := by
    rw [apply_of_row hk n μ hμ, apply_of_row hk n μ hμ]
    simp only [posL, posR]
    push_cast
    ring
  rw [blockRep_apply, rep_T, genMat, Matrix.smul_apply, Matrix.one_apply, hR,
    diag_add_one (by omega), off_eq_zero_of_adjacent (by omega) (Or.inl rfl)]
  by_cases h : g = f <;> simp [h, Subtype.coe_injective.eq_iff]

end Bead

end HeckeAlgebraB
