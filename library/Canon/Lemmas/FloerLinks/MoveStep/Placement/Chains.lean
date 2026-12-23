/-
Chains of segments of a diagram as parametrised paths.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Configurations
import Canon.Lemmas.FoamCategories.Lasagna.RoundDisc
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeArcs
import Mathlib.Analysis.Convex.Strict

/-!
# Chains of segments

Consecutive segments of a diagram, the first and the last possibly cut short, are run through by
a path on `[0, 1]` in equal times.

## Main definitions and results

* `FloerLinks.MovePlacement.EdgeChain`: such a chain, with its path.
* `FloerLinks.MovePlacement.EdgeChain.path_time`: the path is affine on each segment.
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.MovePlacement

/-- The path through the points `w 0, …, w L`, each step in the same time. -/
def polygonPath (L : ℕ) (w : ℕ → ℝ × ℝ) (u : ℝ) : ℝ × ℝ :=
  w 0 + ∑ j ∈ Finset.range L, max 0 (min 1 (u * L - j)) • (w (j + 1) - w j)

theorem continuous_polygonPath (L : ℕ) (w : ℕ → ℝ × ℝ) : Continuous (polygonPath L w) := by
  unfold polygonPath
  fun_prop

theorem polygonPath_of_mem {L j : ℕ} (hj : j < L) (w : ℕ → ℝ × ℝ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    polygonPath L w ((j + s) / L) = AffineMap.lineMap (w j) (w (j + 1)) s := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hterm : ∀ i ∈ Finset.range L,
      max 0 (min 1 ((j + s) / L * L - i)) • (w (i + 1) - w i) =
        (if i < j then w (i + 1) - w i else 0) +
          if i = j then s • (w (j + 1) - w j) else 0 := by
    intro i _
    rw [div_mul_cancel₀ _ hL]
    rcases lt_trichotomy i j with h | rfl | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [min_eq_left (le_sub_iff_add_le'.2 (le_add_of_le_of_nonneg this hs.1)), max_eq_right
          zero_le_one, one_smul, if_pos h,
        if_neg h.ne, add_zero]
    · rw [add_sub_cancel_left, min_eq_right hs.2, max_eq_right hs.1, if_neg (lt_irrefl _),
        if_pos rfl, zero_add]
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      rw [max_eq_left (min_le_of_right_le (by linarith [hs.2])), zero_smul, if_neg h.asymm,
        if_neg h.ne', add_zero]
  have hfilter : (Finset.range L).filter (fun i => i < j) = Finset.range j := by
    ext i; simp; omega
  rw [polygonPath, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_range.2 hj), ← Finset.sum_filter, hfilter, Finset.sum_range_sub,
    ← add_assoc, add_sub_cancel, AffineMap.lineMap_apply_module']
  abel

/-- Consecutive segments `g 0, …, g (L - 1)` of a diagram, run from the parameter `a` on the
first to the parameter `b` on the last. -/
structure EdgeChain (D : DrawnDiagram) where
  /-- The number of segments. -/
  length : ℕ
  /-- The segments. -/
  edge : ℕ → Fin D.numEdges
  /-- The parameter at which the first segment is entered. -/
  first : ℝ
  /-- The parameter at which the last segment is left. -/
  last : ℝ
  length_pos : 0 < length
  first_mem : first ∈ Ico (0 : ℝ) 1
  last_mem : last ∈ Ioc (0 : ℝ) 1
  first_lt_last : length = 1 → first < last
  next : ∀ j, j + 1 < length → D.tail (edge (j + 1)) = D.head (edge j)
  edge_inj : ∀ i < length, ∀ j < length, edge i = edge j → i = j

namespace EdgeChain

variable {D : DrawnDiagram} (C : EdgeChain D)

/-- The parameter at which the `j`-th segment is entered. -/
def lo (j : ℕ) : ℝ := if j = 0 then C.first else 0

/-- The parameter at which the `j`-th segment is left. -/
def hi (j : ℕ) : ℝ := if j + 1 = C.length then C.last else 1

/-- The vertices of the chain. -/
def vertex (j : ℕ) : ℝ × ℝ :=
  if j < C.length then AffineMap.lineMap (D.tail (C.edge j)) (D.head (C.edge j)) (C.lo j)
  else AffineMap.lineMap (D.tail (C.edge (C.length - 1))) (D.head (C.edge (C.length - 1))) C.last

/-- The path of the chain. -/
def path : ℝ → ℝ × ℝ := polygonPath C.length C.vertex

/-- The time at which the path passes the point of parameter `τ` on its `j`-th segment. -/
def time (j : ℕ) (τ : ℝ) : ℝ := (j + (τ - C.lo j) / (C.hi j - C.lo j)) / C.length

theorem lo_lt_hi {j : ℕ} (_hj : j < C.length) : 0 ≤ C.lo j ∧ C.lo j < C.hi j ∧ C.hi j ≤ 1 := by
  unfold lo hi
  refine ⟨?_, ?_, ?_⟩
  · split_ifs
    exacts [C.first_mem.1, le_rfl]
  · split_ifs with h₀ h₁ h₁
    · exact C.first_lt_last (by omega)
    · exact C.first_mem.2
    · exact C.last_mem.1
    · exact one_pos
  · split_ifs
    exacts [C.last_mem.2, le_rfl]

theorem vertex_succ {j : ℕ} (hj : j < C.length) :
    C.vertex (j + 1) = AffineMap.lineMap (D.tail (C.edge j)) (D.head (C.edge j)) (C.hi j) := by
  unfold vertex hi lo
  by_cases h : j + 1 < C.length
  · rw [if_pos h, if_neg (Nat.succ_ne_zero j), if_neg h.ne, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one, C.next j h]
  · rw [if_neg h, if_pos (by omega), show C.length - 1 = j by omega]

/-- On the `j`-th segment the path is affine. -/
theorem path_time {j : ℕ} (hj : j < C.length) {τ : ℝ} (hτ : τ ∈ Icc (C.lo j) (C.hi j)) :
    C.path (C.time j τ) = AffineMap.lineMap (D.tail (C.edge j)) (D.head (C.edge j)) τ := by
  obtain ⟨-, hlt, -⟩ := C.lo_lt_hi hj
  have hd := (sub_pos.2 hlt).ne'
  have hs : (τ - C.lo j) / (C.hi j - C.lo j) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 hτ.1) (sub_nonneg.2 hlt.le),
      (div_le_one (sub_pos.2 hlt)).2 (sub_le_sub hτ.2 le_rfl)⟩
  rw [path, time, polygonPath_of_mem hj _ hs, C.vertex_succ hj, vertex, if_pos hj]
  simp only [AffineMap.lineMap_apply_module', smul_add, smul_sub]
  match_scalars <;> field_simp <;> ring

theorem time_mem {j : ℕ} (hj : j < C.length) {τ : ℝ} (hτ : τ ∈ Icc (C.lo j) (C.hi j)) :
    C.time j τ ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨-, hlt, -⟩ := C.lo_lt_hi hj
  have h0 : 0 ≤ (τ - C.lo j) / (C.hi j - C.lo j) :=
    div_nonneg (sub_nonneg.2 hτ.1) (sub_nonneg.2 hlt.le)
  have h1 : (τ - C.lo j) / (C.hi j - C.lo j) ≤ 1 :=
    (div_le_one (sub_pos.2 hlt)).2 (sub_le_sub hτ.2 le_rfl)
  refine ⟨div_nonneg (by positivity) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.2 C.length_pos)).2 ?_⟩
  have : (j : ℝ) + 1 ≤ C.length := by exact_mod_cast hj
  exact (add_le_add le_rfl h1).trans this

/-- Every time is that of a point of some segment. -/
theorem exists_time {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ j < C.length, ∃ τ ∈ Icc (C.lo j) (C.hi j), C.time j τ = u := by
  have hL : (0 : ℝ) < C.length := Nat.cast_pos.2 C.length_pos
  set j := min ⌊u * C.length⌋₊ (C.length - 1) with hjdef
  have hjl : j < C.length := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt C.length_pos one_pos)
  have h0 : (j : ℝ) ≤ u * C.length :=
    le_trans (Nat.cast_le.2 (min_le_left _ _)) (Nat.floor_le (mul_nonneg hu.1 hL.le))
  have h1 : u * C.length ≤ j + 1 := by
    rcases le_total ⌊u * C.length⌋₊ (C.length - 1) with h | h
    · rw [hjdef, min_eq_left h]; exact (Nat.lt_floor_add_one _).le
    · rw [hjdef, min_eq_right h, Nat.cast_sub C.length_pos]
      push_cast
      nlinarith [hu.2]
  obtain ⟨-, hlt, -⟩ := C.lo_lt_hi hjl
  have hd := sub_pos.2 hlt
  refine ⟨j, hjl, C.lo j + (u * C.length - j) * (C.hi j - C.lo j), ⟨?_, ?_⟩, ?_⟩
  · nlinarith
  · nlinarith
  · rw [time, add_sub_cancel_left, mul_div_cancel_right₀ _ hd.ne', add_sub_cancel,
      mul_div_cancel_right₀ _ hL.ne']

/-- The end of a segment that is not the last and the start of the next have one time. -/
theorem time_next {j : ℕ} (hj : j + 1 < C.length) :
    C.time j 1 = C.time (j + 1) 0 ∧ C.hi j = 1 ∧ C.lo (j + 1) = 0 := by
  obtain ⟨-, hlt, -⟩ := C.lo_lt_hi (j := j) (by omega)
  have hhi : C.hi j = 1 := if_neg hj.ne
  have hlo : C.lo (j + 1) = 0 := if_neg (Nat.succ_ne_zero j)
  refine ⟨?_, hhi, hlo⟩
  rw [time, time, hlo, hhi, div_self (hhi ▸ sub_ne_zero.2 hlt.ne')]
  simp

theorem time_lt {j : ℕ} (hj : j < C.length) {τ τ' : ℝ} (h : τ < τ') :
    C.time j τ < C.time j τ' :=
  div_lt_div_of_pos_right (add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_right
    (sub_lt_sub_right h _) (sub_pos.2 (C.lo_lt_hi hj).2.1))) (Nat.cast_pos.2 C.length_pos)

/-- Away from its ends the parameter on a segment gives a time strictly inside. -/
theorem time_mem_Ioo {j : ℕ} (hj : j < C.length) {τ : ℝ}
    (hτ : τ ∈ Icc (C.lo j) (C.hi j)) (h₀ : j = 0 → C.lo j < τ)
    (h₁ : j + 1 = C.length → τ < C.hi j) : C.time j τ ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨-, hlt, -⟩ := C.lo_lt_hi hj
  have hd := sub_pos.2 hlt
  have hL : (0 : ℝ) < C.length := Nat.cast_pos.2 C.length_pos
  have hs0 : 0 ≤ (τ - C.lo j) / (C.hi j - C.lo j) := div_nonneg (sub_nonneg.2 hτ.1) hd.le
  have hs1 : (τ - C.lo j) / (C.hi j - C.lo j) ≤ 1 := (div_le_one hd).2 (sub_le_sub hτ.2 le_rfl)
  refine ⟨div_pos ?_ hL, (div_lt_one hL).2 ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | h
    · simpa using div_pos (sub_pos.2 (h₀ rfl)) hd
    · have : (1 : ℝ) ≤ j := by exact_mod_cast h
      linarith
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with h | h
    · have hlast : (τ - C.lo j) / (C.hi j - C.lo j) < 1 :=
        (div_lt_one hd).2 (sub_lt_sub_right (h₁ h) _)
      have : (j : ℝ) + 1 = C.length := by exact_mod_cast h
      exact (add_lt_add_of_le_of_lt le_rfl hlast).trans_eq this
    · have : (j : ℝ) + 1 + 1 ≤ C.length := by exact_mod_cast h
      linarith

theorem path_ends : C.path 0 = C.vertex 0 ∧ C.path 1 = C.vertex C.length := by
  constructor
  · simpa [path] using polygonPath_of_mem C.length_pos C.vertex (s := 0) ⟨le_rfl, zero_le_one⟩
  · have h := polygonPath_of_mem (Nat.sub_lt C.length_pos one_pos) C.vertex (s := 1)
      ⟨zero_le_one, le_rfl⟩
    rw [show C.length - 1 + 1 = C.length from Nat.sub_add_cancel C.length_pos,
      AffineMap.lineMap_apply_one, Nat.cast_sub (show 1 ≤ C.length from C.length_pos),
      Nat.cast_one, sub_add_cancel, div_self (Nat.cast_ne_zero.2 C.length_pos.ne')] at h
    exact h

end EdgeChain

end FloerLinks.MovePlacement

end
