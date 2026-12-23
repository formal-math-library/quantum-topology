/-
The homology of the part outside the axis fills one interval.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.AxisSlice
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.CutCircles
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.MinusGrid

/-!
# The part outside the axis of the grid with the axis

In the grid with the axis read the states of greatest axis grading on the circles outside the
rectangle, with the variable of every column of the designed grid but the left ends of the cut
positions, which are zero.  If every component of the closed word has a cut left end, every
variable is null-homotopic.  So if some complex over the polynomial ring with the same reduction
has one class at most, the homology with all the marks forbidden fills one interval of length
`size w - n`, whose place is read off the Euler characteristic.

## Main results

* `Grid.BraidGrid.exists_axisOuter_interval`: the interval.
-/

open Finset Function MvPolynomial Module SubquotientHomology FloerLinks.Detection

namespace Grid.BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) {n : ℕ}

/-- The variable of a column of the grid with the axis: none at the columns of the axis and at the
left ends of the cut positions. -/
noncomputable def axisCutVar (hnm : n ≤ m) (c : Fin (size w + 2)) : Option (CutVar w n) :=
  Sum.elim
    (fun i => if h : ∀ k : Fin m, (k : ℕ) < n → i ≠ colIdx w (.left k) then some ⟨i, h⟩ else none)
    (fun _ => none) ((axisColEquiv w hnm).symm c)

variable (hnm : n ≤ m)

/-- The variable at an old column. -/
theorem axisCutVar_axisCol (i : Fin (size w)) :
    axisCutVar w hnm (axisCol w (n := n) i) =
      if h : ∀ k : Fin m, (k : ℕ) < n → i ≠ colIdx w (.left k) then some ⟨i, h⟩ else none := by
  rw [axisCutVar, show (axisColEquiv w hnm).symm (axisCol w (n := n) i) = Sum.inl i from
    (Equiv.symm_apply_eq _).2 rfl]
  rfl

/-- The columns of the axis have no variable. -/
theorem axisCutVar_axisSideCol (u : Bool) :
    axisCutVar w hnm (axisSideCol w hnm u) = none := by
  rw [axisCutVar, show (axisColEquiv w hnm).symm (axisSideCol w hnm u) = Sum.inr u from
    (Equiv.symm_apply_eq _).2 rfl]
  rfl

variable (hn : 0 < n) (r : Fin w.length → Bool) (e : Bool) (x₀ : Equiv.Perm (Fin (n + 1)))

include hn

/-- With all variables zero the minus weights forbid the marks. -/
theorem constantCoeff_comp_minusWeight_axis :
    constantCoeff ∘ fuseWeight (axisSplit w hnm).col' (axisSplit w hnm).row'
        ((axisDiagram w hnm r e).minusWeight (axisCutVar w hnm) ℚ) =
      forbidWeight (axisOuterCells w hnm hn r) (1 : _ × _ → ℚ) := by
  classical
  rw [← image_markCells_outer w hnm hn r e, ← fuseWeight_forbidWeight]
  funext b
  rw [Function.comp_apply, fuseWeight, fuseWeight, map_prod]
  refine prod_congr rfl fun z _ => ?_
  set G := axisDiagram w hnm r e
  by_cases hX : z.2 = G.X z.1
  · rw [show z = (z.1, G.X z.1) from Prod.ext rfl hX, Diagram.minusWeight_X, map_zero,
      forbidWeight, Set.indicator_of_notMem (by simp [Diagram.markCells])]
  by_cases hO : z.2 = G.O z.1
  · rw [show z = (z.1, G.O z.1) from Prod.ext rfl hO, Diagram.minusWeight_O,
      forbidWeight, Set.indicator_of_notMem (by simp [Diagram.markCells])]
    cases axisCutVar w hnm z.1 <;> simp
  · rw [Diagram.minusWeight_of_ne hO hX, map_one, forbidWeight,
      Set.indicator_of_mem (by simp [Diagram.markCells, hX, hO, eq_comm])]
    rfl

/-- The blocks of the circles inside hold a mark of the axis. -/
theorem fixedBlocksVanish_axis :
    (axisDiagram w hnm r e).FixedBlocksVanish (axisCutVar w hnm) ℚ (axisSplit w hnm).col'
      (axisSplit w hnm).row' (fuseLift (axisSplit w hnm).col (axisSplit w hnm).base x₀) := by
  intro c hc
  set D := axisSplit w hnm
  obtain ⟨i, rfl⟩ := (D.cover c).resolve_right fun h => hc h
  rw [fuseLift_apply D.base_col]
  refine prod_eq_zero (i := (axisSideCol w hnm false,
      (axisDiagram w hnm r e).X (axisSideCol w hnm false)))
    (mem_filter.2 ⟨mem_univ _, Fin.ext ?_, Fin.ext ?_⟩) (Diagram.minusWeight_X _)
  · rw [fuseIndex_col'_val, fuseIndex_col'_val, axisSplit_col_val]
    simp only [axisSideCol, Bool.false_eq_true, if_false]
    omega
  · rw [fuseIndex_row'_val, fuseIndex_row'_val, axisSplit_row_val, axisDiagram_X_side]
    simp only [axisSideRow]
    split_ifs <;> omega

/-- **The interval of the part outside the axis.**  If every component of the closed word has a
cut left end and a square-zero matrix over the polynomial ring with the marks forbidden at zero
variables has one class at most, then, unless the Euler characteristic vanishes, the homology with
all marks forbidden fills one interval of length `size w - n`. -/
theorem exists_axisOuter_interval
    (hcut : ∀ i, ∃ k : Fin m, (k : ℕ) < n ∧
      (diagram w r).comp i = (diagram w r).comp (colIdx w (.left k)))
    (T : SignAssignment (size w - n + 1))
    (D : Matrix (Equiv.Perm (Fin (size w - n + 1))) (Equiv.Perm (Fin (size w - n + 1)))
      (MvPolynomial (CutVar w n) ℚ))
    (hDD : D * D = 0)
    (hD : D.map constantCoeff =
      weightedMatrix T (forbidWeight (axisOuterCells w hnm hn r) (1 : _ × _ → ℚ)))
    [Module.Finite ℚ (↥(LinearMap.ker (D.vecMulLinear.restrictScalars ℚ)) ⧸
      (LinearMap.range (D.vecMulLinear.restrictScalars ℚ)).comap
        (LinearMap.ker (D.vecMulLinear.restrictScalars ℚ)).subtype)]
    (hone : finrank ℚ (↥(LinearMap.ker (D.vecMulLinear.restrictScalars ℚ)) ⧸
      (LinearMap.range (D.vecMulLinear.restrictScalars ℚ)).comap
        (LinearMap.ker (D.vecMulLinear.restrictScalars ℚ)).subtype) ≤ 1)
    (hne : ∑ v, (((axisDiagram w hnm r e).maslov
        ((axisSplit w hnm).lift x₀ v)).negOnePow : ℤ) •
      (LaurentPolynomial.T ((axisDiagram w hnm r e).totalAlexander
        ((axisSplit w hnm).lift x₀ v)) : LaurentPolynomial ℤ) ≠ 0) :
    let M v := (axisDiagram w hnm r e).maslov ((axisSplit w hnm).lift x₀ v)
    let A v := (axisDiagram w hnm r e).totalAlexander ((axisSplit w hnm).lift x₀ v)
    ∃ h₀ s₀ : ℤ, (∀ p : ℤ × ℤ, finrank ℚ (homologyIn
        (weightedMatrix T (forbidWeight (axisOuterCells w hnm hn r) (1 : _ × _ → ℚ))).vecMulLinear
        (CochainComplex.coordinatePiece (fun v => (M v - A v, A v)) p)
        (CochainComplex.coordinatePiece (fun v => (M v - A v, A v)) (p.1 + 1, p.2))) =
          if p.1 = h₀ ∧ p.2 ≤ s₀ then (size w - n).choose (s₀ - p.2).toNat else 0) ∧
      ∑ v, ((M v).negOnePow : ℤ) • (LaurentPolynomial.T (A v) : LaurentPolynomial ℤ) =
        ((h₀ + s₀).negOnePow : ℤ) • (LaurentPolynomial.T s₀ *
          (1 - LaurentPolynomial.T (-1)) ^ (size w - n)) := by
  classical
  intro M A
  have hle := cut_le_size w hnm
  set S := axisSplit w hnm with hS
  set G := axisDiagram w hnm r e with hG
  have hmap : (weightedMatrix T (fuseWeight S.col' S.row'
      (G.minusWeight (axisCutVar w hnm) ℚ))).map constantCoeff =
      weightedMatrix T (forbidWeight (axisOuterCells w hnm hn r) (1 : _ × _ → ℚ)) := by
    rw [weightedMatrix_map, constantCoeff_comp_minusWeight_axis w hnm hn r e]
  have hlift : ∀ v, fuseLift S.col' (fuseLift S.col S.base x₀) v = S.lift x₀ v := fun v =>
    (S.lift_eq' x₀ v).symm
  obtain ⟨h₀, s₀, hfin, hchi⟩ := G.exists_fused_interval (ν := axisCutVar w hnm) (K := ℚ)
    S.col' S.row' (S.base_left x₀) (fixedBlocksVanish_axis w hnm hn r e x₀) T
    (by unfold size; omega)
    (fun u => ⟨axisCol w (n := n) u.1, by rw [axisCutVar_axisCol, dif_pos u.2]⟩)
    (fun i hi => by
      obtain ⟨j | u, rfl⟩ := (axisColEquiv w hnm).surjective i
      · rw [show (axisColEquiv w hnm) (Sum.inl j) = axisCol w (n := n) j from rfl] at hi ⊢
        rw [hG, axisDiagram_next, axisCutVar_axisCol] at hi
        rw [hG, axisDiagram_next, axisDiagram_O]
        have hk : ∀ k : Fin m, (k : ℕ) < n → (diagram w r).next j ≠ colIdx w (.left k) := by
          by_contra h
          exact hi (dif_neg h)
        set i' := (diagram w r).next j with hi'
        have hn' : n ≤ (i' : ℕ) := not_lt.1 fun h => hk ⟨i', h.trans_le hnm⟩ h (Fin.ext (by
          rw [colIdx_left_val]))
        have hO : (diagram w r).O j = (diagram w r).X i' := by
          rw [hi', Diagram.next_apply, Equiv.apply_symm_apply]
        obtain ⟨c₀, hc₀⟩ := (colIdx w).surjective i'
        have hrow : ((diagram w r).O j : ℕ) < size w - n := by
          rw [hO, ← hc₀, diagram_X]
          by_contra hlt
          obtain ⟨k, hk'⟩ : ∃ k : Fin m, rowX w r c₀ = .top k ∧ (k : ℕ) < n := by
            have hv := (rowIdx w (rowX w r c₀)).isLt
            have hnlt : size w - 1 - (rowIdx w (rowX w r c₀) : ℕ) < n := by omega
            refine ⟨⟨size w - 1 - (rowIdx w (rowX w r c₀) : ℕ), hnlt.trans_le hnm⟩,
              (rowIdx w).injective (Fin.ext ?_), hnlt⟩
            rw [rowIdx_top_val]
            simp only
            omega
          have hc : c₀ = .left k := by rw [← colX_rowX w r c₀, hk'.1]; rfl
          exact hk k hk'.2 (by rw [← hc, hc₀])
        refine ⟨fun c hc => Fin.ext ?_, fun c hc => Fin.ext ?_⟩
        · have h := congrArg Fin.val hc
          rw [hS, fuseIndex_col'_val, fuseIndex_col'_val] at h
          simp only [axisCol] at h ⊢
          split_ifs at h ⊢ <;> omega
        · have h := congrArg Fin.val hc
          rw [hS, fuseIndex_row'_val, fuseIndex_row'_val] at h
          simp only [axisRow] at h ⊢
          split_ifs at h ⊢ ; omega
      · rw [show (axisColEquiv w hnm) (Sum.inr u) = axisSideCol w hnm u from rfl] at hi
        rw [hG, axisDiagram_next_side, axisCutVar_axisSideCol] at hi
        exact absurd rfl hi)
    (fun i => by
      obtain ⟨j | u, rfl⟩ := (axisColEquiv w hnm).surjective i
      · obtain ⟨k, hk, hc⟩ := hcut j
        refine ⟨axisCol w (n := n) (colIdx w (.left k)), ?_, ?_⟩
        · rw [axisCutVar_axisCol, dif_neg fun h => h k hk rfl]
        · refine Quotient.sound (?_ : G.next.SameCycle _ _)
          obtain ⟨l, hl⟩ := (Quotient.exact hc :
            Equiv.Perm.SameCycle (diagram w r).next j _).exists_nat_pow_eq
          rw [show (axisColEquiv w hnm) (Sum.inl j) = axisCol w (n := n) j from rfl, ← hl]
          clear hl hc hcut
          induction l with
          | zero => exact Equiv.Perm.SameCycle.refl _ _
          | succ l ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ← axisDiagram_next w hnm r e]
            exact ih.apply_right
      · exact ⟨_, axisCutVar_axisSideCol w hnm u, rfl⟩)
    D hDD (hD.trans hmap.symm) hone (by simpa only [hlift] using hne)
  have hM : (fun v => G.maslov (fuseLift S.col' (fuseLift S.col S.base x₀) v)) = M :=
    funext fun v => congrArg G.maslov (hlift v)
  have hA : (fun v => G.totalAlexander (fuseLift S.col' (fuseLift S.col S.base x₀) v)) = A :=
    funext fun v => congrArg G.totalAlexander (hlift v)
  rw [card_cutVar w hnm] at hfin hchi
  refine ⟨h₀, s₀, fun p => ?_, ?_⟩
  · have h := hfin p
    rw [hM, hA] at h
    unfold SpecialisedHomology at h
    rw [hmap] at h
    exact h
  · refine Eq.trans (sum_congr rfl fun v _ => ?_) hchi
    rw [← congrFun hM v, ← congrFun hA v]

end Grid.BraidGrid
