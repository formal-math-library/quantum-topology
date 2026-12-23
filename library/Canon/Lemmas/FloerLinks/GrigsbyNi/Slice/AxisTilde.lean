/-
Tilde complex of the grid with the axis on its extreme slice.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Engine.TildeTop
import Canon.Lemmas.FloerLinks.GrigsbyNi.Engine.TotalGrading
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.AxisArcs
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.AxisSlice
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.Retract
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Push

/-!
# The extreme slice of tilde homology of the grid with the axis

On the circles inside the rectangle the tilde complex is that of arc moves
(`FloerLinks.GrigsbyNi.IsArcMove`), whose only survivors are the flat permutations, one for
every set `s` of positions below `n`; the survivor of `s` has Maslov and total Alexander
gradings `|s|` above the identity (`Grid.BraidGrid.grading_lift_isFlatArcs`).  So the slice in a total Alexander grading
`a` is exact exactly if the fused designed grid with its marked blocks forbidden is exact in every
grading `a - |s|` (`Grid.BraidGrid.isExactOn_axisSlice_iff`): it is that complex tensor the inner
part, of dimension `2 ^ n`.

## Main results

* `Grid.BraidGrid.isExactOn_lift_iff`
* `Grid.BraidGrid.grading_lift_isFlatArcs`
* `Grid.BraidGrid.isExactOn_axisSlice_iff`
-/

open Finset Function Equiv FloerLinks.Detection FloerLinks.GrigsbyNi

namespace Grid

namespace BraidGrid

variable {n : ℕ} {k : Type*} [Field k]

/-- A nonzero entry on the circles inside is an arc move. -/
theorem exists_isArcMove_of_ne_zero (T : SignAssignment (n + 1)) {y y' : Perm (Fin (n + 1))}
    (h : weightedMatrix T (forbidWeight (axisInnerCells n) (1 : Fin _ × Fin _ → k))
      (Fin.revPerm * y) (Fin.revPerm * y') ≠ 0) :
    ∃ a b, IsArcMove y a b ∧ y' = y * swap a b := by
  obtain ⟨r, hs, ht, hr⟩ := exists_rect_of_weightedMatrix_ne_zero T h
  have hav := avoids_of_cellWeight_ne_zero hr
  have hsrc : ∀ i, (r.src i : ℕ) = n - (y i : ℕ) := fun i => by
    rw [hs, Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
    omega
  have hb := r.bottom_eq
  have hp := r.top_eq
  set a := r.rect.left with ha
  set b := r.rect.right with hb'
  have hab : a ≠ b := r.rect.left_ne_right
  have hcd : r.rect.bottom ≠ r.rect.top := r.rect.bottom_ne_top
  have hzero : ∀ c ρ, (c, ρ) ∈ axisInnerCells n →
      ¬ (InArc a b c ∧ InArc r.rect.bottom r.rect.top ρ) := fun c ρ hc hin => by
    have := hav (c, ρ) hc
    rw [RectB.chain, if_pos hin] at this
    exact one_ne_zero this
  have hin_a : InArc a b a := by unfold InArc; omega
  have hin_c : InArc r.rect.bottom r.rect.top r.rect.bottom := by unfold InArc; omega
  have hlt : a < b := by
    by_contra hba
    refine hzero (Fin.last n) r.rect.bottom (Or.inl (Fin.val_last n)) ⟨?_, hin_c⟩
    have := Fin.le_last a
    unfold InArc
    omega
  have hcd' : r.rect.bottom < r.rect.top := by
    by_contra hdc
    refine hzero a (Fin.last n) (Or.inr (Or.inl (Fin.val_last n))) ⟨hin_a, ?_⟩
    have := Fin.le_last r.rect.bottom
    unfold InArc
    omega
  have h1 := hsrc a
  have h2 := hsrc b
  rw [← hb] at h1
  rw [← hp] at h2
  have hya := (y a).isLt
  have hyb := (y b).isLt
  have hd : y b < y a := by omega
  refine ⟨a, b, ⟨hlt, hd, ?_, fun i hi hi' hv => ?_⟩, ?_⟩
  · by_contra hside
    push Not at hside
    have hk : max (a : ℕ) (y b) + 1 ≤ n := by omega
    refine hzero ⟨max (a : ℕ) (y b), by omega⟩ ⟨n - 1 - max (a : ℕ) (y b), by omega⟩
      (Or.inr (Or.inr (by simp only; omega))) ⟨?_, ?_⟩
    · left; simp only [Fin.le_def, Fin.lt_def]; omega
    · left; simp only [Fin.le_def, Fin.lt_def]; omega
  · refine r.empty i (Or.inl ⟨hi, hi'⟩) (Or.inl ?_)
    have := hsrc i
    have := (y i).isLt
    constructor <;> omega
  · refine mul_left_cancel (a := Fin.revPerm) ?_
    rw [← ht, ← mul_assoc, ← hs, r.tgt_eq]

/-- An arc move has a nonzero entry on the circles inside. -/
theorem weightedMatrix_ne_zero_of_isArcMove (T : SignAssignment (n + 1))
    {y : Perm (Fin (n + 1))} {a b : Fin (n + 1)} (h : IsArcMove y a b) :
    weightedMatrix T (forbidWeight (axisInnerCells n) (1 : Fin _ × Fin _ → k))
      (Fin.revPerm * y) (Fin.revPerm * (y * swap a b)) ≠ 0 := by
  obtain ⟨hlt, hd, hside, hempty⟩ := h
  set x := Fin.revPerm * y with hx
  have hxv : ∀ i, (x i : ℕ) = n - (y i : ℕ) := fun i => by
    rw [hx, Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
    omega
  have hxa := hxv a
  have hxb := hxv b
  have hya := (y a).isLt
  have hyb := (y b).isLt
  have he : EmptyAt x a b := fun i hi hi' => by
    have := hxv i
    have := (y i).isLt
    simp only [InOpenArc] at hi hi'
    refine hempty i ?_ ?_ ⟨?_, ?_⟩ <;> omega
  set r := EmptyRectB.ofCols x a b hlt.ne he with hr
  have hav : r.rect.Avoids (axisInnerCells n) := fun ⟨c, ρ⟩ hc => by
    rw [hr, EmptyRectB.chain_ofCols, if_neg]
    rintro ⟨h1, h2⟩
    simp only [InArc] at h1 h2
    simp only [axisInnerCells, Set.mem_ofPred_eq] at hc
    omega
  -- a second rectangle does not count
  have rest : ∀ r' ∈ univ.filter (fun r' : EmptyRectB (n + 1) => r'.src = x), r' ≠ r →
      r'.tgt = x * swap a b → ((T.sign r' : ℤˣ) : ℤ) •
        cellWeight (forbidWeight (axisInnerCells n) (1 : Fin _ × Fin _ → k)) r'.rect.chain = 0 := by
    intro r' hr' hne ht
    by_contra hne'
    have hz : cellWeight (forbidWeight (axisInnerCells n) (1 : Fin _ × Fin _ → k))
        r'.rect.chain ≠ 0 :=
      fun h0 => hne' (by rw [h0, smul_zero])
    have hs' : r'.src = x := (mem_filter.1 hr').2
    -- the columns of the rectangle are the two exchanged ones
    have hsw : swap r'.rect.left r'.rect.right = swap a b :=
      mul_left_cancel (a := x) (by rw [← ht, r'.tgt_eq, hs'])
    have hl := DFunLike.congr_fun hsw r'.rect.left
    rw [swap_apply_left] at hl
    have hl' : r'.rect.left = a ∨ r'.rect.left = b := by
      by_contra hno
      push Not at hno
      rw [swap_apply_of_ne_of_ne hno.1 hno.2] at hl
      exact r'.rect.left_ne_right hl.symm
    rcases hl' with hla | hlb
    · rw [hla, swap_apply_left] at hl
      exact hne (EmptyRectB.ext_cols hs' hla hl)
    · rw [hlb, swap_apply_right] at hl
      have := avoids_of_cellWeight_ne_zero hz (Fin.last n, r'.rect.bottom)
        (Or.inl (Fin.val_last n))
      have hin : InArc r'.rect.left r'.rect.right (Fin.last n) := by
        rw [hlb, hl]
        have := Fin.le_last b
        unfold InArc
        omega
      have hin' : InArc r'.rect.bottom r'.rect.top r'.rect.bottom := by
        have := r'.rect.bottom_ne_top
        unfold InArc
        omega
      rw [RectB.chain, if_pos ⟨hin, hin'⟩] at this
      exact one_ne_zero this
  rw [← mul_assoc, ← hx, weightedMatrix, rectMatrix_apply, Finset.sum_eq_single r]
  rotate_left
  · intro r' hr' hne
    split_ifs with ht
    swap
    · rfl
    exact rest r' hr' hne ht
  · intro hno
    exact (hno (mem_filter.2 ⟨mem_univ _, rfl⟩)).elim
  · rw [if_pos (show r.tgt = x * swap a b from rfl)]
    rcases Int.units_eq_one_or (T.sign r) with e | e <;>
      simp [e, cellWeight_ne_zero_of_avoids (k := k) (w := 1) (fun _ _ => one_ne_zero) hav]

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) (hnm : n ≤ m) (r : Fin w.length → Bool)
  (e : Bool)

/-- The gradings agree at the ends of a nonzero entry of the tilde matrix. -/
theorem grading_eq_of_ne_zero {N : ℕ} {G : Diagram N} (S : SignAssignment N)
    {x y : Perm (Fin N)}
    (h : weightedMatrix S (forbidWeight G.markCells (1 : Fin _ × Fin _ → k)) x y ≠ 0) :
    G.maslov y = G.maslov x - 1 ∧ G.alexander y = G.alexander x ∧
      G.totalAlexander y = G.totalAlexander x := by
  obtain ⟨r, rfl, rfl, hr⟩ := exists_rect_of_weightedMatrix_ne_zero S h
  obtain ⟨h1, h2⟩ := G.containsMarks_markCells.grading_tgt r (avoids_of_cellWeight_ne_zero hr)
  exact ⟨h1, h2, by rw [Diagram.totalAlexander, Diagram.totalAlexander, h2]⟩

/-- **The slice is closed** in the tilde complex. -/
theorem inAxisSlice_iff_of_ne_zero (S : SignAssignment (size w + 2))
    {x y : Perm (Fin (size w + 2))}
    (h : weightedMatrix S
      (forbidWeight (axisDiagram w hnm r e).markCells (1 : Fin _ × Fin _ → k)) x y ≠ 0) :
    InAxisSlice w n x ↔ InAxisSlice w n y := by
  have hA := alexander_axisComponent_sub w hnm r e x y
  rw [(grading_eq_of_ne_zero S h).2.1, sub_self] at hA
  have hc : axisCount w n x = axisCount w n y := by
    have : (axisCount w n x : ℚ) = axisCount w n y := by
      cases e <;> simp at hA <;> linarith
    exact_mod_cast this
  rw [inAxisSlice_iff w hnm, inAxisSlice_iff w hnm, hc]

/-- The state with arcs `y` inside and `v` outside. -/
noncomputable def axisState (p : Perm (Fin (n + 1)) × Perm (Fin (size w - n + 1))) :
    Perm (Fin (size w + 2)) :=
  (axisSplit w hnm).lift (Fin.revPerm * p.1) p.2

/-- States with different parts are different. -/
theorem axisState_injective : Injective (axisState w hnm) := fun p p' h => by
  obtain ⟨h1, h2⟩ := (axisSplit w hnm).lift_inj.1 h
  exact Prod.ext (mul_left_cancel h1) h2

/-- The slice consists of these states. -/
theorem range_axisState : Set.range (axisState w hnm) = {x | InAxisSlice w n x} := by
  ext x
  rw [Set.mem_ofPred_eq, inAxisSlice_iff_exists w hnm]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, _, rfl⟩
  · rintro ⟨u, v, rfl⟩
    refine ⟨((Fin.revPerm : Perm (Fin (n + 1)))⁻¹ * u, v), ?_⟩
    rw [axisState, mul_inv_cancel_left]

variable (hn : 0 < n)

/-- **The slice is the flat arcs tensor the circles outside**, for every set of states that the
entries do not leave. -/
theorem isExactOn_lift_iff (S : SignAssignment (size w + 2))
    (T' : SignAssignment (size w - n + 1))
    (A : Set (Perm (Fin (n + 1)) × Perm (Fin (size w - n + 1))))
    (hA : ∀ p p', weightedMatrix S
      (forbidWeight (axisDiagram w hnm r e).markCells (1 : Fin _ × Fin _ → k))
      (axisState w hnm p) (axisState w hnm p') ≠ 0 → (p ∈ A ↔ p' ∈ A)) :
    IsExactOn (weightedMatrix S
          (forbidWeight (axisDiagram w hnm r e).markCells (1 : Fin _ × Fin _ → k)))
        (axisState w hnm '' A) ↔
      ∀ y, IsFlatArcs y → IsExactOn
        (weightedMatrix T' (forbidWeight (axisOuterCells w hnm hn r) (1 : Fin _ × Fin _ → k)))
        {v | (y, v) ∈ A} := by
  classical
  set D := axisSplit w hnm
  set G := axisDiagram w hnm r e
  set M := weightedMatrix S (forbidWeight G.markCells (1 : Fin _ × Fin _ → k))
  rw [isExactOn_image_iff (axisState_injective w hnm)]
  set P := M.submatrix (axisState w hnm) (axisState w hnm)
  set Mi := fun T : SignAssignment (n + 1) =>
    weightedMatrix T (forbidWeight (axisInnerCells n) (1 : Fin _ × Fin _ → k))
  set Mo := fun T : SignAssignment (size w - n + 1) =>
    weightedMatrix T (forbidWeight (axisOuterCells w hnm hn r) (1 : Fin _ × Fin _ → k))
  -- the matrix of the slice is the tensor sum
  obtain ⟨T, T₂, η, hη⟩ := exists_sign_split D (forbidWeight G.markCells (1 : Fin _ × Fin _ → k))
    (fun u j => by
      rw [fuseWeight_forbidWeight, image_markCells_inner]
      refine Set.indicator_of_notMem (Set.notMem_compl_iff.2 (show _ ∈ axisInnerCells n from
        Or.inl ?_)) _
      show (fuseIndex D.col (D.col' j) : ℕ) = n
      rw [fuseIndex_col_val, axisSplit_col'_val, if_neg]
      split_ifs <;> omega)
    (fun x i => by
      rw [fuseWeight_forbidWeight, image_markCells_outer w hnm hn]
      refine Set.indicator_of_notMem (Set.notMem_compl_iff.2 ?_) _
      refine Set.mem_insert_iff.2 (Or.inl (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
      · show (fuseIndex D.col' (D.col i) : ℕ) = 0
        rw [fuseIndex_col'_val, axisSplit_col_val]
        omega
      · show (fuseIndex D.row' (D.row (x i)) : ℕ) = _
        rw [fuseIndex_row'_val, axisSplit_row_val, Fin.val_last]
        omega) S
  rw [fuseWeight_forbidWeight, image_markCells_inner, fuseWeight_forbidWeight,
    image_markCells_outer w hnm hn] at hη
  have hdiag : ∀ {N : ℕ} (T : SignAssignment N) (v : Fin N × Fin N → k) (x : Perm (Fin N)),
      weightedMatrix T v x x = 0 := fun T v x => by
    by_contra h
    obtain ⟨r, h1, h2, -⟩ := exists_rect_of_weightedMatrix_ne_zero T h
    exact r.tgt_ne_src (h2.trans h1.symm)
  have hP : ∀ y y' v v', ((η (Fin.revPerm * y) v * η (Fin.revPerm * y') v' : ℤˣ) : ℤ) •
      P (y, v) (y', v') = (if v = v' then Mi T (Fin.revPerm * y) (Fin.revPerm * y') else 0) +
        if y = y' then (Perm.sign (Fin.revPerm * y) : ℤ) • Mo T₂ v v' else 0 := fun y y' v v' => by
    refine (hη _ _ _ _).trans ?_
    simp only [mul_right_inj]
    rfl
  have hne : ∀ {y y' v v'}, P (y, v) (y', v') ≠ 0 →
      (v = v' ∧ ∃ a b, IsArcMove y a b ∧ y' = y * swap a b) ∨ y = y' := by
    intro y y' v v' h
    by_cases hy : y = y'
    · exact Or.inr hy
    have := hP y y' v v'
    rw [if_neg hy, add_zero] at this
    by_cases hv : v = v'
    · rw [if_pos hv] at this
      refine Or.inl ⟨hv, exists_isArcMove_of_ne_zero (k := k) T fun h0 => h ?_⟩
      rw [show Mi T (Fin.revPerm * y) (Fin.revPerm * y') = 0 from h0] at this
      rcases Int.units_eq_one_or (η (Fin.revPerm * y) v * η (Fin.revPerm * y') v') with e | e <;>
        simpa [e] using this
    · rw [if_neg hv] at this
      refine absurd ?_ h
      rcases Int.units_eq_one_or (η (Fin.revPerm * y) v * η (Fin.revPerm * y') v') with e | e <;>
        simpa [e] using this
  have hcl : ∀ p p', P p p' ≠ 0 → (p ∈ A ↔ p' ∈ A) := hA
  have hsq : P * P = 0 := by
    ext p p'
    have hzero := congrFun (congrFun (forbidWeight_mul_self S (w := (1 : Fin _ × Fin _ → k))
      G.containsMarks_markCells) (axisState w hnm p)) (axisState w hnm p')
    refine Eq.trans ?_ hzero
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Eq.trans ?_ (Finset.sum_subset (subset_univ (univ.image (axisState w hnm)))
      fun x _ hx => ?_)
    · rw [sum_image fun a _ b _ h => axisState_injective w hnm h]
      rfl
    by_contra hne'
    have hx' : InAxisSlice w n x :=
      (inAxisSlice_iff_of_ne_zero w hnm r e S (left_ne_zero_of_mul hne')).1
        ((inAxisSlice_iff_exists w hnm _).2 ⟨_, _, rfl⟩)
    obtain ⟨q, rfl⟩ := (range_axisState w hnm).ge hx'
    exact hx (mem_image_of_mem _ (mem_univ q))
  have hκ : ∀ p ∈ A, ∀ p' ∈ A, P p p' ≠ 0 → arcKey p'.1 ≤ arcKey p.1 := by
    rintro ⟨y, v⟩ - ⟨y', v'⟩ - h
    rcases hne h with ⟨-, a, b, hm, rfl⟩ | rfl
    · rcases hm.key_cases with h' | ⟨h', -⟩
      · exact h'.le
      · exact h'.le
    · exact le_rfl
  -- the positive levels are split
  have hlev : ∀ c, c ≠ 0 → IsExactOn P {p | p ∈ A ∧ arcKey p.1 = c} := by
    intro c hc
    refine isExactOn_of_split (P := fun p => IsNested p.1) ?_ hsq ?_ ?_
    · rintro p ⟨hp, hpc⟩ p' ⟨hp', hpc'⟩ q hq
      by_contra h
      have h1 := left_ne_zero_of_mul h
      have h2 := right_ne_zero_of_mul h
      have hqA := (hcl _ _ h1).1 hp
      exact hq ⟨hqA, le_antisymm ((hκ _ hp _ hqA h1).trans hpc.le)
        (hpc'.ge.trans (hκ _ hqA _ hp' h2))⟩
    · rintro ⟨y, v⟩ ⟨hy, hyc⟩ hnest
      obtain ⟨t, p, q, hl, hlt⟩ := hnest
      have hmove := hl.isArcMove hlt
      have hPne : P (y, v) (y * swap p q, v) ≠ 0 := fun h0 => by
        have h' := hP y (y * swap p q) v v
        rw [h0, smul_zero, if_pos rfl, if_neg fun h => ?_, add_zero] at h'
        · exact weightedMatrix_ne_zero_of_isArcMove T hmove h'.symm
        · exact hmove.lt.ne (y.injective (by
            have := DFunLike.congr_fun h p
            rwa [Perm.mul_apply, swap_apply_left] at this))
      refine ⟨(y * swap p q, v), ⟨⟨(hcl _ _ hPne).1 hy, ?_⟩, ?_, hPne⟩, ?_⟩
      · show arcKey (y * swap p q) = c
        rw [← hyc, hl.mul_swap.arcKey_eq, hl.arcKey_eq, arcRank, arcRank, hl.mul_swap.arcs,
          hl.arcs]
      · show ¬ IsNested (y * swap p q)
        rw [hl.mul_swap.isNested_iff, Perm.mul_apply, Perm.mul_apply, swap_apply_left,
          swap_apply_right]
        exact not_lt.2 hlt.le
      · rintro ⟨y', v'⟩ ⟨⟨-, hc'⟩, hn', hPy⟩
        rcases hne hPy with ⟨rfl, a, b, hm, rfl⟩ | rfl
        · rcases hm.key_cases with h' | ⟨-, h' | ⟨t', p', q', hl', -, heq⟩⟩
          · exact absurd (hc'.trans hyc.symm) h'.ne
          · exact absurd (h'.1 ⟨t, p, q, hl, hlt⟩) hn'
          · obtain ⟨-, rfl, rfl⟩ := hl.unique hl'
            exact Prod.ext heq rfl
        · exact absurd ⟨t, p, q, hl, hlt⟩ hn'
    · rintro ⟨y, v⟩ ⟨hy, hyc⟩ hnest
      obtain ⟨t, p, q, hl⟩ := exists_isLastPair (y := y) fun hf =>
        hc (hyc ▸ arcKey_eq_zero_iff.2 hf)
      have hlt : y p < y q := lt_of_le_of_ne (not_lt.1 fun h => hnest (hl.isNested_iff.2 h))
        fun h => hl.lt.ne (y.injective h)
      set y₀ := y * swap p q with hy₀
      have hl₀ : IsLastPair y₀ t p q := hl.mul_swap
      have hlt₀ : y₀ q < y₀ p := by
        rw [hy₀, Perm.mul_apply, Perm.mul_apply, swap_apply_left, swap_apply_right]
        exact hlt
      have hmove := hl₀.isArcMove hlt₀
      have hback : y₀ * swap p q = y := by rw [hy₀, mul_assoc, swap_mul_self, mul_one]
      have hPne : P (y₀, v) (y, v) ≠ 0 := fun h0 => by
        have h' := hP y₀ y v v
        rw [h0, smul_zero, if_pos rfl, if_neg fun h => ?_, add_zero, ← hback] at h'
        · exact weightedMatrix_ne_zero_of_isArcMove T hmove h'.symm
        · exact hl.lt.ne (y.injective (by
            have := DFunLike.congr_fun h p
            rw [hy₀, Perm.mul_apply, swap_apply_left] at this
            exact this.symm))
      refine ⟨(y₀, v), ⟨⟨(hcl _ _ hPne).2 hy, ?_⟩, ⟨t, p, q, hl₀, hlt₀⟩, hPne⟩, ?_⟩
      · show arcKey y₀ = c
        rw [← hyc, hl₀.arcKey_eq, hl.arcKey_eq, arcRank, arcRank, hl₀.arcs, hl.arcs]
      · rintro ⟨y', v'⟩ ⟨⟨-, hc'⟩, hn', hPy⟩
        rcases hne hPy with ⟨rfl, a, b, hm, heq⟩ | rfl
        · rcases hm.key_cases with h' | ⟨-, h' | ⟨t', p', q', hl', -, heq'⟩⟩
          · exact absurd ((show arcKey y = c from hyc).trans hc'.symm) (heq ▸ h'.ne)
          · exact absurd (heq ▸ h'.1 hn') hnest
          · rw [heq'] at heq
            obtain ⟨-, rfl, rfl⟩ := hl.unique (heq ▸ hl'.mul_swap)
            refine Prod.ext ?_ rfl
            show y' = y₀
            rw [hy₀, heq, mul_assoc, swap_mul_self, mul_one]
        · exact absurd hn' hnest
  rw [isExactOn_iff_lowest hsq hcl hκ hlev,
    isExactOn_iff_fibres _ fun p p' hp hp' h => ?_]
  swap
  · rcases hne (y := p.1) (y' := p'.1) (v := p.2) (v' := p'.2) h with ⟨-, a, b, hm, -⟩ | h'
    · exact absurd hm (arcKey_eq_zero_iff.1 hp.2).not_isArcMove
    · exact h'
  -- one fibre
  obtain ⟨g, hg⟩ := T'.exists_gauge T₂
  have hfib : ∀ y (s : Set (Perm (Fin (size w - n + 1)))),
      IsExactOn (fun v v' => P (y, v) (y, v')) s ↔ IsExactOn (Mo T') s := by
    intro y s
    let φ : Perm (Fin (size w - n + 1)) → kˣ := fun v =>
      Units.map (Int.castRingHom k : ℤ →* k) (η (Fin.revPerm * y) v * g v)
    have hsq' : ∀ z : ℤˣ, (((z : ℤ) : k)) * ((z : ℤ) : k) = 1 := fun z => by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    refine isExactOn_iff_of_units φ
      (Units.map (Int.castRingHom k : ℤ →* k) (Perm.sign (Fin.revPerm * y))) (fun v v' => ?_)
      fun v => hsq' (η (Fin.revPerm * y) v * g v)
    have h1 : Mo T' v v' = (((g v * g v' : ℤˣ) : ℤ) : k) * Mo T₂ v v' := by
      simp only [Mo, weightedMatrix, rectMatrix_apply, mul_sum]
      refine sum_congr rfl fun z hz => ?_
      split_ifs with h
      · rw [hg, (mem_filter.1 hz).2, h, Units.val_mul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul,
          mul_assoc]
      · rw [mul_zero]
    have h2 := hP y y v v'
    rw [if_pos rfl, show (if v = v' then Mi T (Fin.revPerm * y) (Fin.revPerm * y) else 0) = 0 by
      rw [show Mi T (Fin.revPerm * y) (Fin.revPerm * y) = 0 from hdiag _ _ _, ite_self],
      zero_add, zsmul_eq_mul, zsmul_eq_mul] at h2
    show P (y, v) (y, v') = _
    simp only [φ, Units.coe_map, MonoidHom.coe_coe, Int.coe_castRingHom]
    rw [h1]
    have e1 := hsq' (η (Fin.revPerm * y) v)
    have e2 := hsq' (η (Fin.revPerm * y) v')
    have e3 := hsq' (g v)
    have e4 := hsq' (g v')
    push_cast at h2 ⊢
    linear_combination (((η (Fin.revPerm * y) v : ℤ) : k) *
      ((η (Fin.revPerm * y) v' : ℤ) : k)) * h2 -
      (P (y, v) (y, v') * ((η (Fin.revPerm * y) v' : ℤ) : k) *
        ((η (Fin.revPerm * y) v' : ℤ) : k)) * e1 - P (y, v) (y, v') * e2 -
      (((Perm.sign (Fin.revPerm * y) : ℤ) : k) * ((η (Fin.revPerm * y) v : ℤ) : k) *
        ((η (Fin.revPerm * y) v' : ℤ) : k) * Mo T₂ v v' *
          ((g v' : ℤ) : k) * ((g v' : ℤ) : k)) * e3 -
      (((Perm.sign (Fin.revPerm * y) : ℤ) : k) * ((η (Fin.revPerm * y) v : ℤ) : k) *
        ((η (Fin.revPerm * y) v' : ℤ) : k) * Mo T₂ v v') * e4
  simp only [hfib]
  refine forall_congr' fun y => ?_
  by_cases hy : IsFlatArcs y
  · rw [show {v | (y, v) ∈ {p | p ∈ A ∧ arcKey p.1 = 0}} = {v | (y, v) ∈ A} from
      Set.ext fun v => and_iff_left (arcKey_eq_zero_iff.2 hy)]
    exact (imp_iff_right hy).symm
  · refine iff_of_true (fun z hz _ => ⟨0, by simp, fun v hv => ?_⟩) fun h => absurd h hy
    exact absurd (arcKey_eq_zero_iff.1 hv.2) hy

/-- **The gradings of the flat arcs**: both lie by the number of backward arcs above those of the
identity. -/
theorem grading_lift_isFlatArcs {y : Perm (Fin (n + 1))} (hy : IsFlatArcs y)
    (v : Perm (Fin (size w - n + 1))) :
    (axisDiagram w hnm r e).maslov (axisState w hnm (y, v)) =
        (axisDiagram w hnm r e).maslov (axisState w hnm (1, v)) + (backSteps y).card ∧
      (axisDiagram w hnm r e).totalAlexander (axisState w hnm (y, v)) =
        (axisDiagram w hnm r e).totalAlexander (axisState w hnm (1, v)) + (backSteps y).card := by
  classical
  set G := axisDiagram w hnm r e
  set D := axisSplit w hnm
  suffices ∀ S : Finset (Fin n), ∃ z, IsFlatArcs z ∧ backSteps z = S ∧
      (∀ i : Fin (n + 1), (∀ j ∈ S, (j : ℕ) + 1 < i) → z i = i) ∧
      G.maslov (axisState w hnm (z, v)) = G.maslov (axisState w hnm (1, v)) + S.card ∧
      G.totalAlexander (axisState w hnm (z, v)) =
        G.totalAlexander (axisState w hnm (1, v)) + S.card by
    obtain ⟨z, hz, hzS, -, h1, h2⟩ := this (backSteps y)
    obtain rfl := hy.ext hz hzS.symm
    exact ⟨h1, h2⟩
  intro S
  induction S using Finset.induction_on_max with
  | empty => exact ⟨1, fun i => by simp, by ext j; simp [backSteps, Fin.ext_iff], fun i _ => rfl,
      by simp, by simp⟩
  | insert j S hj ih =>
    obtain ⟨y₀, hf, hS, hfix, hM, hA⟩ := ih
    have hfix' : ∀ i : Fin (n + 1), (j : ℕ) < i → y₀ i = i := fun i hi => hfix i fun j' hj' => by
      have := hj j' hj'; omega
    obtain ⟨h1, h2, h3⟩ := hf.swap_mul hfix'
    have hnot : j ∉ S := fun h => lt_irrefl _ (hj j h)
    refine ⟨_, h1, hS ▸ h2, fun i hi => h3 i (hi j (mem_insert_self _ _)), ?_⟩
    rw [card_insert_of_notMem hnot]
    -- the strip of height one between the two exchanged values
    set z := swap j.castSucc j.succ * y₀ with hz
    set p := y₀.symm j.castSucc with hp
    have hyp : y₀ p = j.castSucc := Equiv.apply_symm_apply _ _
    have hys : y₀ j.succ = j.succ := hfix' _ (by simp)
    have hpj : (p : ℕ) < (j.succ : Fin (n + 1)) := by
      have h := hf p
      rw [hyp] at h
      have hne : p ≠ j.succ := fun e => by
        rw [e, hys, Fin.ext_iff] at hyp
        simp at hyp
      have := Fin.val_ne_of_ne hne
      simp only [Fin.val_castSucc, Fin.val_succ] at *
      omega
    have hzp : z p = j.succ := by rw [hz, Perm.mul_apply, hyp, swap_apply_left]
    have hzs : z j.succ = j.castSucc := by rw [hz, Perm.mul_apply, hys, swap_apply_right]
    have hzy : (Fin.revPerm * z) * swap p j.succ = Fin.revPerm * y₀ := by
      rw [mul_assoc, hz, mul_assoc, mul_swap_eq_swap_mul y₀, hyp, hys, ← mul_assoc (Equiv.swap _ _),
        swap_mul_self, one_mul]
    set x := axisState w hnm (z, v) with hx
    have hxp : (x (D.col p) : ℕ) = size w - n + 1 + (n - ((j : ℕ) + 1)) := by
      rw [hx, axisState, D.lift_col, axisSplit_row_val, Perm.mul_apply, hzp, Fin.revPerm_apply,
        Fin.val_rev, Fin.val_succ]
      omega
    have hxs : (x (D.col j.succ) : ℕ) = size w - n + 1 + (n - (j : ℕ)) := by
      rw [hx, axisState, D.lift_col, axisSplit_row_val, Perm.mul_apply, hzs, Fin.revPerm_apply,
        Fin.val_rev, Fin.val_castSucc]
      omega
    have hjn := j.isLt
    have he : EmptyAt x (D.col p) (D.col j.succ) := fun i _ hi => by
      simp only [InOpenArc] at hi
      omega
    have hne : D.col p ≠ D.col j.succ := D.col.injective.ne (Fin.ne_of_val_ne hpj.ne)
    set R := EmptyRectB.ofCols x (D.col p) (D.col j.succ) hne he
    have htgt : R.tgt = axisState w hnm (y₀, v) := by
      show x * swap (D.col p) (D.col j.succ) = _
      rw [hx, axisState, ← D.lift_mul_swap, hzy]
      rfl
    have hrow : ∀ (c ρ : Fin (size w + 2)), R.rect.chain (c, ρ) =
        if ((p : ℕ) + 1 ≤ c ∧ (c : ℕ) < (j : ℕ) + 2) ∧
          (ρ : ℕ) = size w - n + 1 + (n - ((j : ℕ) + 1)) then 1 else 0 := fun c ρ => by
      rw [EmptyRectB.chain_ofCols]
      refine if_congr ?_ rfl rfl
      simp only [InArc, Fin.le_def, Fin.lt_def, hxp, hxs, axisSplit_col_val, Fin.val_succ, D]
      simp only [Fin.val_succ] at hpj
      omega
    have hjm : (j : ℕ) < m := lt_of_lt_of_le hjn hnm
    have hsz := cut_le_size w hnm
    -- the one old row in the strip
    have hrowtop : (axisRow w (n := n) (rowIdx w (.top ⟨j, hjm⟩)) : ℕ) =
        size w - n + 1 + (n - ((j : ℕ) + 1)) := by
      simp only [axisRow, rowIdx_top_val]
      split_ifs <;> omega
    have hcolX : ∀ i, R.rect.chain (i, G.X i) =
        if i = axisCol w (n := n) (colIdx w (.left ⟨j, hjm⟩)) then 1 else 0 := fun i => by
      rw [hrow]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨-, hX⟩
        refine G.X.injective (Fin.ext ?_)
        rw [hX, axisDiagram_X, diagram_X]
        exact hrowtop.symm
      · rintro rfl
        rw [axisDiagram_X, diagram_X]
        refine ⟨?_, hrowtop⟩
        simp only [axisCol, colIdx_left_val]
        simp only [Fin.val_succ] at hpj
        split_ifs; omega
    have hcolO : ∀ i, R.rect.chain (i, G.O i) = 0 := fun i => by
      rw [hrow, if_neg]
      rintro ⟨⟨-, hi⟩, hO⟩
      have hi' : i = axisCol w (n := n) (colIdx w (.right ⟨j, hjm⟩)) := by
        refine G.O.injective (Fin.ext ?_)
        rw [hO, axisDiagram_O, diagram_O]
        exact hrowtop.symm
      have hge : n ≤ (colIdx w (.right ⟨j, hjm⟩) : ℕ) := not_lt.1 fun h => by
        obtain ⟨k', -, hk'⟩ := (colIdx_lt_iff w hnm _).1 h
        exact nomatch hk'
      rw [hi'] at hi
      simp only [axisCol] at hi
      split_ifs at hi <;> omega
    have hMs := G.maslov_src R
    rw [sum_eq_zero fun i _ => hcolO i, htgt] at hMs
    have hAs : G.totalAlexander R.src - G.totalAlexander R.tgt =
        ∑ i, (R.rect.chain (i, G.X i) - R.rect.chain (i, G.O i)) := by
      rw [← Diagram.sum_component_columns G fun i => R.rect.chain (i, G.X i) -
        R.rect.chain (i, G.O i)]
      refine Int.cast_injective (α := ℚ) ?_
      simp only [Int.cast_sub, Diagram.totalAlexander_cast, ← Finset.sum_sub_distrib,
        G.alexander_src_sub_tgt R, Int.cast_sum]
    simp only [hcolX, hcolO, sub_zero, sum_ite_eq', mem_univ, if_true, htgt] at hAs
    have hsrc : R.src = x := rfl
    rw [hsrc] at hMs hAs
    push_cast
    constructor <;> linarith

/-- **The extreme slice in a total Alexander grading** is exact exactly if, for every set of
positions below `n`, the complex outside is exact in that grading less the number of the
positions. -/
theorem isExactOn_axisSlice_iff (S : SignAssignment (size w + 2))
    (T' : SignAssignment (size w - n + 1)) (a : ℤ) :
    IsExactOn (weightedMatrix S
          (forbidWeight (axisDiagram w hnm r e).markCells (1 : Fin _ × Fin _ → k)))
        {x | InAxisSlice w n x ∧ (axisDiagram w hnm r e).totalAlexander x = a} ↔
      ∀ s : Finset (Fin n), IsExactOn
        (weightedMatrix T' (forbidWeight (axisOuterCells w hnm hn r) (1 : Fin _ × Fin _ → k)))
        {v | (axisDiagram w hnm r e).totalAlexander (axisState w hnm (1, v)) + s.card = a} := by
  set G := axisDiagram w hnm r e
  have hset : {x | InAxisSlice w n x ∧ G.totalAlexander x = a} =
      axisState w hnm '' {p | G.totalAlexander (axisState w hnm p) = a} := by
    ext x
    constructor
    · rintro ⟨hx, ha⟩
      obtain ⟨p, rfl⟩ := (range_axisState w hnm).ge hx
      exact ⟨p, ha, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(range_axisState w hnm).le ⟨p, rfl⟩, hp⟩
  rw [hset, isExactOn_lift_iff w hnm r e hn S T' _ fun p p' h => by
    simp only [Set.mem_ofPred_eq, (grading_eq_of_ne_zero S h).2.2, G]]
  constructor
  · intro h s
    obtain ⟨y, hy, hys, -⟩ := exists_isFlatArcs s
    convert h y hy using 2
    ext v
    simp only [Set.mem_ofPred_eq]
    rw [
      (grading_lift_isFlatArcs w hnm r e hy v).2, hys]
  · intro h y hy
    convert h (backSteps y) using 2
    ext v
    simp only [Set.mem_ofPred_eq]
    rw [
      (grading_lift_isFlatArcs w hnm r e hy v).2]

end BraidGrid

end Grid
