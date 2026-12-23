import Canon.Lemmas.Cluster.FiniteType.ColumnFrame
import Canon.Lemmas.Links.Proofs.Cluster.EulerForm
import Canon.Published.Cluster.CMatrixFrame

/-!
# Frames of roots and the Euler conditions on c-vectors

`Cluster.PosCartan.Frame` puts conditions on an exchange matrix and a family of columns, for a
positive definite symmetrized Cartan matrix and a map from its indices to the natural numbers.
`Published.Cluster.IsCMatrixFrame` puts conditions on an exchange matrix and a matrix of c-vectors,
for any Cartan datum with a linear order of its indices. One of the latter is that a directed graph
of columns has no cycles, and in finite type this follows from the others.

## Main results

* `Published.Links.CMatrixFrame.frame_iff`: the two agree in finite type, for an increasing map.
* `Published.Links.CMatrixFrame.exists_forall_frame_iff`: the maps for which they agree.
-/

namespace Published.Links.CMatrixFrame

open _root_.Cluster QuantumGroup Root EulerForm

variable {ι : Type*} [Fintype ι] {M : PosCartan ι} {B C : Matrix ι ι ℤ}

omit [Fintype ι] in
/-- A vector that is not zero is negative exactly when its entries are non-positive. -/
theorem isNegVec_iff {v : ι → ℤ} (hv : v ≠ 0) : IsNegVec v ↔ v ≤ 0 :=
  (and_iff_left (neg_ne_zero.2 hv)).trans (neg_nonneg (a := v))

/-- The columns of a frame form no cycle on whose successive members the Euler form is not zero. -/
theorem acyclic [DecidableEq ι] {r : ι → ℕ} (hr : r.Injective) {C : ι → ι → ℤ}
    (h : M.Frame r B C) (i : ι) :
    ¬ Relation.TransGen (fun j l => j ≠ l ∧ M.euler r (C j) (C l) ≠ 0) i i := by
  classical
  obtain ⟨key, hkey⟩ := M.exists_isRootKey hr
  -- a path may turn from negative to positive columns once, and the key decreases otherwise
  let g (j : ι) : ℕ ×ₗ ℕ :=
    toLex (if IsPosVec (C j) then (0, key (C j)) else (1, key (-C j)))
  have step : ∀ j l, (j ≠ l ∧ M.euler r (C j) (C l) ≠ 0) → g l < g j := by
    rintro j l ⟨hjl, hne⟩
    by_cases hj : IsPosVec (C j)
    · have hl : IsPosVec (C l) := by_contra fun hl =>
        hne (h.opposite j l hj (h.neg_of_not_pos hl))
      simpa [g, hj, hl, Prod.Lex.toLex_lt_toLex] using hkey.lt_of_neg (h.root j) hj (h.root l) hl hr
        ((h.same j l hjl (iff_of_true hj hl)).lt_of_ne hne)
    · by_cases hl : IsPosVec (C l)
      · simp [g, hj, hl, Prod.Lex.toLex_lt_toLex]
      · simpa [g, hj, hl, Prod.Lex.toLex_lt_toLex] using hkey.lt_of_neg (h.root j).neg
          (h.neg_of_not_pos hj) (h.root l).neg (h.neg_of_not_pos hl) hr
          (by simpa using (h.same j l hjl (iff_of_false hj hl)).lt_of_ne hne)
  intro hi
  exact lt_irrefl (g i) (Relation.transGen_minimal (r' := fun j l => g l < g j) step i i hi)

/-- **The conditions agree in finite type.** Let the map `r` be increasing for the linear order of
the indices. Then an exchange matrix `B` and the family of the columns of `C` satisfy
`Cluster.PosCartan.Frame` exactly when `B` and `C` satisfy `Published.Cluster.IsCMatrixFrame` for
the Cartan datum of `M`. Every Cartan datum of finite type is that of some `M`. -/
theorem frame_iff [LinearOrder ι] {r : ι → ℕ} (hr : StrictMono r) :
    M.Frame r B C.col ↔ Cluster.IsCMatrixFrame (equivFiniteType M).1 B C := by
  have hE := euler_eq M hr
  have hform (x) : M.form x x = 2 * Published.RootSystem.eulerForm (equivFiniteType M).1 x x := by
    rw [← hE, M.two_mul_euler_self hr.injective]
  constructor
  · intro h
    have h0 (j) := (h.root j).ne_zero
    refine ⟨fun j => (isRoot_iff M _).1 (h.root j), ?_, fun i j hi hj => ?_, fun i j hij hs => ?_,
      ?_, fun i j => ?_⟩
    · exact linearIndependent_iff_injective_fintypeLinearCombination.2 h.indep
    · rw [← hE]
      exact h.opposite i j ⟨hi, h0 i⟩ ((isNegVec_iff (h0 j)).2 hj)
    · rw [← hE]
      refine h.same i j hij (hs.elim (fun hs => ?_) fun hs => ?_)
      · exact iff_of_true ⟨hs.1, h0 i⟩ ⟨hs.2, h0 j⟩
      · exact iff_of_false (fun h' => h'.not_isNegVec ((isNegVec_iff (h0 i)).2 hs.1))
          fun h' => h'.not_isNegVec ((isNegVec_iff (h0 j)).2 hs.2)
    · simpa only [← hE] using acyclic hr.injective h
    · have := h.exchange i j
      rw [hform, hE, hE, mul_assoc] at this
      exact mul_left_cancel₀ two_ne_zero this
  · intro h
    have hroot (j) := (isRoot_iff M _).2 (h.mem_roots j)
    have h0 (j) := (hroot j).ne_zero
    refine ⟨hroot, fun i j => ?_, fun i j hij hs => ?_, fun i j hi hj => ?_, ?_⟩
    · rw [hform, hE, hE, mul_assoc, h.exchange]
    · rw [hE]
      refine h.euler_nonpos i j hij ?_
      by_cases hi : IsPosVec (C.col i)
      · exact .inl ⟨hi.1, (hs.1 hi).1⟩
      · exact .inr ⟨(isNegVec_iff (h0 i)).1 ((hroot i).isPosVec_or_isNegVec.resolve_left hi),
          (isNegVec_iff (h0 j)).1 ((hroot j).isPosVec_or_isNegVec.resolve_left (mt hs.2 hi))⟩
    · rw [hE]
      exact h.euler_eq_zero i j hi.1 ((isNegVec_iff (h0 j)).1 hj)
    · exact linearIndependent_iff_injective_fintypeLinearCombination.1 h.linearIndependent

/-- The conditions depend on the map `r` only through its Euler matrix. -/
theorem frame_congr [DecidableEq ι] {r r' : ι → ℕ} (h : M.eulerMatrix r = M.eulerMatrix r')
    {C : ι → ι → ℤ} : M.Frame r B C ↔ M.Frame r' B C := by
  have h' : M.euler r = M.euler r' := by
    funext x y
    rw [PosCartan.euler, PosCartan.euler, h]
  constructor
  · intro k
    exact ⟨k.root, h' ▸ k.exchange, h' ▸ k.same, h' ▸ k.opposite, k.indep⟩
  · intro k
    exact ⟨k.root, h' ▸ k.exchange, h' ▸ k.same, h' ▸ k.opposite, k.indep⟩

omit [Fintype ι] in
/-- The unit matrix consists of the simple roots. -/
theorem col_one [DecidableEq ι] : (1 : Matrix ι ι ℤ).col = PosCartan.simpleRoot ι := by
  ext j i
  simp [PosCartan.simpleRoot, Matrix.one_apply, Pi.single_apply]

/-- The simple roots form a frame for every map `r`, with an exchange matrix that vanishes at the
indices at which `r` takes the same value. -/
theorem exists_frame [DecidableEq ι] (M : PosCartan ι) (r : ι → ℕ) :
    ∃ B : Matrix ι ι ℤ, M.Frame r B (1 : Matrix ι ι ℤ).col ∧ ∀ i j, r i = r j → B i j = 0 := by
  have hU : ∀ i j, M.euler r (PosCartan.simpleRoot ι i) (PosCartan.simpleRoot ι j) =
      M.eulerMatrix r i j := fun i j => by
    simp [PosCartan.euler, PosCartan.simpleRoot, Pi.single_apply, ite_mul, mul_ite]
  refine ⟨.of fun i j => if r j < r i then M.A i j else if r i < r j then -M.A i j else 0,
    ?_, fun i j h => by simp [h]⟩
  rw [col_one]
  refine ⟨M.isRoot_simpleRoot, fun i j => ?_, fun i j hij _ => ?_, fun i j _ hn => ?_, ?_⟩
  · rw [PosCartan.form_simpleRoot_self, hU, hU, Matrix.of_apply, PosCartan.eulerMatrix,
      PosCartan.eulerMatrix]
    rcases eq_or_ne i j with rfl | hij
    · simp
    rw [if_neg hij, if_neg hij.symm]
    rcases lt_trichotomy (r i) (r j) with h | h | h
    · rw [if_neg h.not_gt, if_pos h, if_neg h.not_gt, if_pos h, ← M.symm]
      ring
    · simp [h]
    · rw [if_pos h, if_pos h, if_neg h.not_gt]
      ring
  · rw [hU, PosCartan.eulerMatrix, if_neg hij]
    split_ifs
    · exact mul_nonpos_of_nonneg_of_nonpos (M.d_pos i).le (M.offDiag i j hij)
    · exact le_rfl
  · exact absurd hn (PosCartan.isPosVec_simpleRoot j).not_isNegVec
  · intro z z' e
    funext p
    simpa [PosCartan.simpleRoot, Pi.single_apply, Finset.sum_apply] using congrFun e p

/-- For some linear order of the indices `Cluster.PosCartan.Frame` with the map `r` agrees with
`Published.Cluster.IsCMatrixFrame` exactly when `r` takes different values at any two adjacent
indices. -/
theorem exists_forall_frame_iff [DecidableEq ι] (M : PosCartan ι) (r : ι → ℕ) :
    (∃ _ : LinearOrder ι, ∀ B C : Matrix ι ι ℤ,
      M.Frame r B C.col ↔ Cluster.IsCMatrixFrame (equivFiniteType M).1 B C) ↔
        ∀ i j, i ≠ j → M.A i j ≠ 0 → r i ≠ r j := by
  constructor
  · rintro ⟨_, h⟩ i j hij hA hr
    obtain ⟨B, hB, h0⟩ := exists_frame M r
    have := ((h B 1).1 hB).exchange i j
    have hE (a b : ι) : RootSystem.eulerForm (equivFiniteType M).1 ((1 : Matrix ι ι ℤ).col a)
        ((1 : Matrix ι ι ℤ).col b) = RootSystem.eulerMatrix (equivFiniteType M).1 a b := by
      rw [col_one, RootSystem.eulerForm]
      convert Matrix.toBilin'_single (RootSystem.eulerMatrix (equivFiniteType M).1) a b <;>
        exact funext fun p => by simp [PosCartan.simpleRoot, Pi.single_apply]
    rw [h0 i j hr, mul_zero, hE, hE, eulerMatrix_apply, eulerMatrix_apply, if_neg hij,
      if_neg hij.symm] at this
    have hd := (M.d_pos i).ne'
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · rw [if_neg hlt.not_gt, if_pos hlt, ← M.symm] at this
      exact mul_ne_zero hd hA (by linarith)
    · rw [if_pos hlt, if_neg hlt.not_gt] at this
      exact mul_ne_zero hd hA (by linarith)
  · intro h
    obtain ⟨inst, h⟩ := (exists_eulerMatrix_eq_iff M r).2 h
    refine ⟨inst, fun B C => ?_⟩
    have hr' : StrictMono fun i : ι => (Finset.univ.filter (· < i)).card := fun i j hij =>
      Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun k hk => by
        simp only [Finset.mem_filter_univ] at hk ⊢; exact hk.trans hij) |>.2 ⟨i, by simpa, by simp⟩)
    rw [← frame_iff hr']
    convert frame_congr (M := M) (B := B) (C := C.col) (Matrix.of.injective (h.trans ?_))
    convert (eulerMatrix_eq M hr').symm

end Published.Links.CMatrixFrame
