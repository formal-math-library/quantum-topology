/-
The gathered marks of a designed grid as a matrix over the polynomial ring.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.AxisSlice
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.FusedBase

/-!
# The gathered marks square to zero

Gather the weights of the marks of a designed grid, with the cut variables, along the folds of
the fused grid.  The gathered row of the top rows of the cut positions and the gathered column of
their left ends have product zero, as the `X` where they meet has weight zero, and every other
line keeps its product; so the weighted matrix squares to zero.  At zero variables it forbids the
marks seen from the circles outside the axis.

## Main results

* `Grid.BraidGrid.potential_foldWeight_markWeight`,
  `Grid.BraidGrid.weightedMatrix_foldWeight_markWeight_mul_self`.
* `Grid.BraidGrid.map_constantCoeff_foldWeight_markWeight`.
-/

open Finset Function MvPolynomial Dowlin FloerLinks.Detection

namespace Grid

variable {A : Type*} [CommRing A] {N q : ℕ}

/-- A sum of products over the fibres of a map is the sum of all values, if a value that is not
alone in its fibre is zero. -/
theorem sum_prod_fiber_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {g : ι → κ}
    (hg : Surjective g) (r : ι → A) (h : ∀ y y', g y' = g y → y' = y ∨ r y = 0) :
    ∑ p, ∏ y with g y = p, r y = ∑ y, r y := by
  classical
  rw [← sum_fiberwise univ g r]
  refine sum_congr rfl fun p _ => ?_
  obtain ⟨y₀, rfl⟩ := hg p
  by_cases hone : ∀ y, g y = g y₀ → y = y₀
  · rw [show univ.filter (fun y => g y = g y₀) = {y₀} from
      Finset.ext fun y => by simpa using ⟨hone y, fun e => e ▸ rfl⟩, prod_singleton, sum_singleton]
  · push Not at hone
    obtain ⟨y₁, hy₁, hne⟩ := hone
    have hzero : ∀ y, g y = g y₀ → r y = 0 := fun y hy => by
      rcases eq_or_ne y y₀ with rfl | hy₀
      · exact (h y y₁ hy₁).resolve_left hne
      · exact (h y y₀ hy.symm).resolve_left hy₀.symm
    refine Eq.trans (prod_eq_zero (i := y₀) (by simp) (hzero y₀ rfl)) (Eq.symm ?_)
    exact sum_eq_zero fun y hy => hzero y (mem_filter.1 hy).2

variable (f g : Fin N → Fin q) (V : Fin N × Fin N → A) (p : Fin q)

/-- The product over a gathered row is that over the rows gathered into it. -/
theorem prod_foldWeight_row_fiber :
    ∏ c, foldWeight f g V (c, p) = ∏ y with g y = p, ∏ x, V (x, y) := by
  simp only [foldWeight, prod_filter, Fintype.prod_prod_type]
  rw [prod_comm]
  refine (prod_congr rfl fun x _ => prod_comm).trans (prod_comm.trans ?_)
  refine prod_congr rfl fun y _ => ?_
  split_ifs with hy <;> simp [hy]

/-- The product over a gathered column is that over the columns gathered into it. -/
theorem prod_foldWeight_col_fiber :
    ∏ c, foldWeight f g V (p, c) = ∏ x with f x = p, ∏ y, V (x, y) := by
  simp only [foldWeight, prod_filter, Fintype.prod_prod_type]
  rw [prod_comm]
  refine prod_congr rfl fun x _ => prod_comm.trans ?_
  split_ifs with hx <;> simp [hx]

variable {f g V}

/-- Gathering keeps the potential if every line that is gathered with another one has product
zero. -/
theorem potential_foldWeight (hf : Surjective f) (hg : Surjective g)
    (hcol : ∀ x x', f x' = f x → x' = x ∨ ∏ y, V (x, y) = 0)
    (hrow : ∀ y y', g y' = g y → y' = y ∨ ∏ x, V (x, y) = 0) :
    potential (foldWeight f g V) = potential V := by
  simp only [potential, sum_sub_distrib, prod_foldWeight_row_fiber, prod_foldWeight_col_fiber]
  rw [sum_prod_fiber_eq hg _ hrow, sum_prod_fiber_eq hf _ hcol]

namespace BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) {n : ℕ} (r : Fin w.length → Bool)

/-- The cut variables have no constant term. -/
theorem constantCoeff_cutHom (q : MvPolynomial (Fin (size w)) ℚ) :
    constantCoeff (cutHom w n q) = constantCoeff q := by
  suffices h : (constantCoeff (R := ℚ) (σ := CutVar w n)).comp (cutHom w n).toRingHom =
      constantCoeff from RingHom.congr_fun h q
  refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_
  · simp [cutHom]
  · rw [RingHom.comp_apply, constantCoeff_X]
    show constantCoeff (cutHom w n (MvPolynomial.X i)) = 0
    rw [cutHom, aeval_X]
    split_ifs
    · simp
    · split <;> simp

/-- The `X` where the top row and the left end of a cut position meet has weight zero. -/
theorem cutHom_markWeight_left {k : Fin m} (hk : (k : ℕ) < n) :
    cutHom w n ((diagram w r).markWeight ℚ (colIdx w (.left k), rowIdx w (.top k))) = 0 := by
  have hX : rowIdx w (.top k) = (diagram w r).X (colIdx w (.left k)) := by rw [diagram_X]; rfl
  have hO : (diagram w r).O.symm (rowIdx w (.top k)) = colIdx w (.right k) := by
    rw [Equiv.symm_apply_eq, diagram_O]; rfl
  conv_lhs => rw [hX, Diagram.markWeight_X, ← hX, hO, map_add, cutHom_X_left w hk,
    cutHom_X w ⟨colIdx w (.right k), fun _ _ e => by simp at e⟩]
  exact neg_add_cancel _

variable (hn : 0 < n) (hnm : n ≤ m)

include hn hnm

/-- **The gathered marks have potential zero.** -/
theorem potential_foldWeight_markWeight :
    potential (foldWeight (fusedCol w (n := n)) (fusedRow w)
      (cutHom w n ∘ (diagram w r).markWeight ℚ)) = 0 := by
  have hle := cut_le_size w hnm
  rw [potential_foldWeight]
  · simpa [potential, map_sum, map_sub, map_prod] using
      congrArg (cutHom w n) ((diagram w r).potential_markWeight (k := ℚ))
  · intro p
    refine ⟨⟨if (p : ℕ) = 0 then 0 else p + (n - 1), by split_ifs <;> omega⟩, Fin.ext ?_⟩
    simp only [val_colFold]
    split_ifs <;> omega
  · exact fun p => ⟨⟨p, by omega⟩, Fin.ext (by simp only [val_rowFold]; omega)⟩
  · intro x x' h
    by_cases hx : (x : ℕ) < n
    · obtain ⟨c, rfl⟩ := (colIdx w).surjective x
      obtain ⟨k, hk, rfl⟩ := (colIdx_lt_iff w hnm c).1 hx
      exact Or.inr (prod_eq_zero (mem_univ (rowIdx w (.top k))) (cutHom_markWeight_left w r hk))
    · refine Or.inl (Fin.ext ?_)
      have := congrArg Fin.val h
      simp only [val_colFold] at this
      omega
  · intro y y' h
    by_cases hy : size w - n ≤ (y : ℕ)
    · obtain ⟨c, rfl⟩ := (rowIdx w).surjective y
      obtain ⟨k, hk, rfl⟩ := (rowIdx_ge_iff w hnm c).1 hy
      exact Or.inr (prod_eq_zero (mem_univ (colIdx w (.left k))) (cutHom_markWeight_left w r hk))
    · refine Or.inl (Fin.ext ?_)
      have := congrArg Fin.val h
      simp only [val_rowFold] at this
      omega

/-- **The gathered marks square to zero.** -/
theorem weightedMatrix_foldWeight_markWeight_mul_self
    (T : SignAssignment (size w - n + 1)) :
    weightedMatrix T (foldWeight (fusedCol w (n := n)) (fusedRow w)
        (cutHom w n ∘ (diagram w r).markWeight ℚ)) *
      weightedMatrix T (foldWeight (fusedCol w (n := n)) (fusedRow w)
        (cutHom w n ∘ (diagram w r).markWeight ℚ)) = 0 := by
  rw [weightedMatrix_mul_self T (by unfold size; omega),
    potential_foldWeight_markWeight w r hn hnm, zero_smul]

/-- With all variables zero the gathered marks forbid the blocks with marks outside the axis. -/
theorem constantCoeff_comp_foldWeight_markWeight :
    constantCoeff ∘ foldWeight (fusedCol w (n := n)) (fusedRow w)
        (cutHom w n ∘ (diagram w r).markWeight ℚ) =
      forbidWeight (axisOuterCells w hnm hn r) (1 : _ × _ → ℚ) := by
  classical
  have hle := cut_le_size w hnm
  have hbase : constantCoeff ∘ cutHom w n ∘ (diagram w r).markWeight ℚ =
      forbidWeight (diagram w r).markCells (1 : _ × _ → ℚ) := by
    funext z
    rw [comp_apply, comp_apply, constantCoeff_cutHom, Diagram.markWeight, forbidWeight]
    split_ifs with hO hX
    · rw [constantCoeff_X, Set.indicator_of_notMem (by simp [Diagram.markCells, hO])]
    · rw [map_add, constantCoeff_X, constantCoeff_X, add_zero,
        Set.indicator_of_notMem (by simp [Diagram.markCells, hX])]
    · rw [map_one, Set.indicator_of_mem (by simp [Diagram.markCells, hO, hX, eq_comm])]
      rfl
  have hcorner : ((0, Fin.last _) : Fin (size w - n + 1) × Fin (size w - n + 1)) ∈
      (fun z => (fuseIndex (keptCol w hn hnm) z.1, fuseIndex (keptRow w hn hnm) z.2)) ''
        (diagram w r).markCells := by
    refine ⟨(colIdx w (.left ⟨0, hn.trans_le hnm⟩),
      (diagram w r).X (colIdx w (.left ⟨0, hn.trans_le hnm⟩))), by simp [Diagram.markCells],
      Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · rw [fuseIndex_keptCol_val, colIdx_left_val, Fin.val_zero, if_pos hn]
    · rw [fuseIndex_keptRow_val, diagram_X, Fin.val_last,
        show rowX w r (.left ⟨0, hn.trans_le hnm⟩) = .top ⟨0, hn.trans_le hnm⟩ from rfl,
        rowIdx_top_val]
      simp only
      omega
  rw [axisOuterCells, Set.insert_eq_of_mem hcorner, ← fuseWeight_forbidWeight, map_foldWeight,
    hbase]
  funext p
  simp only [foldWeight, fuseWeight, fuseIndex_keptCol w hn hnm, fuseIndex_keptRow w hn hnm]

/-- **At zero variables the gathered marks are the part outside the axis.** -/
theorem map_constantCoeff_foldWeight_markWeight (T : SignAssignment (size w - n + 1)) :
    (weightedMatrix T (foldWeight (fusedCol w (n := n)) (fusedRow w)
        (cutHom w n ∘ (diagram w r).markWeight ℚ))).map constantCoeff =
      weightedMatrix T (forbidWeight (axisOuterCells w hnm hn r) (1 : _ × _ → ℚ)) := by
  rw [weightedMatrix_map, constantCoeff_comp_foldWeight_markWeight w r hn hnm]

end BraidGrid

end Grid
