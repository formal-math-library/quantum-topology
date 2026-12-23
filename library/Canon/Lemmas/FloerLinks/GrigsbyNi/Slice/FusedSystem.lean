/-
The cut variables of the fused grid in the segments of the strand code of the word.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.CodePermute
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.CodeBridge
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.EdgeScalars
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.FusedVertex
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.ThroughIff
import Mathlib.Tactic.LinearCombination

/-!
# The fused grid and the code of the word

The variables of the fused grid go to the signed segments of the code of the word.  Over a state
the top ideal of the code pulls back to the squares of the circles without cut strands, the state
has its meetings on different circles exactly when it is through, and the slope of a block at the
bit of its crossing becomes a nonzero multiple of the sum of the two segments at its crossing.

## Main results

* `FloerLinks.GrigsbyNi.Braided.cutSegmentHom`, `comap_cutSegmentHom`.
* `FloerLinks.GrigsbyNi.Braided.isTopState_iff_isThrough`.
* `FloerLinks.GrigsbyNi.Braided.cutSegmentHom_slope`.
* `FloerLinks.GrigsbyNi.Braided.blockSegmentHom`, `comap_blockSegmentHom`,
  `isTopState_permute_iff`, `blockSegmentHom_slope`: the same over the vertices of the cube, the
  crossings in the order of the blocks.
-/

open Function Relation MvPolynomial Dowlin Grid.BraidGrid FloerLinks.GrigsbyNi.Seam

noncomputable section

namespace FloerLinks.GrigsbyNi.Braided

variable {m n : ℕ} {w : List (Fin (m - 1) × Bool)} {hn : n ≤ m} {S : StrandCode n w.length}

/-- The cut variables, sent to the signed segments through their columns. -/
def cutSegmentHom (h : IsWordCode w hn S) :
    MvPolynomial (CutVar w n) ℚ →ₐ[ℚ] MvPolynomial (Node n w.length) ℚ :=
  (segmentHom h).comp (rename Subtype.val)

/-- An ideal with both ends of the cut strands meets the cut variables in its image. -/
theorem comap_rename_val {I : Ideal (MvPolynomial (Fin (size w)) ℚ)}
    (hleft : ∀ k : Fin m, (k : ℕ) < n → X (colIdx w (.left k)) ∈ I)
    (hright : ∀ k : Fin m, (k : ℕ) < n → X (colIdx w (.right k)) ∈ I) :
    (∀ f, rename Subtype.val (cutHom w n f) - f ∈ I) ∧
      I.comap (rename Subtype.val) = I.map (cutHom w n) := by
  have hsub : ∀ f, rename Subtype.val (cutHom w n f) - f ∈ I := fun f => by
    have h : (Ideal.Quotient.mkₐ ℚ I).comp ((rename Subtype.val).comp (cutHom w n)) =
        Ideal.Quotient.mkₐ ℚ I := by
      refine algHom_ext fun i => ?_
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
      by_cases hi : ∀ k : Fin m, (k : ℕ) < n → i ≠ colIdx w (.left k)
      · rw [show (X i : MvPolynomial (Fin (size w)) ℚ) = X (⟨i, hi⟩ : CutVar w n).1 from rfl,
          cutHom_X, rename_X, sub_self]
        exact zero_mem _
      · push Not at hi
        obtain ⟨k, hk, rfl⟩ := hi
        rw [cutHom_X_left w hk, map_neg, rename_X]
        exact sub_mem (neg_mem (hright k hk)) (hleft k hk)
    exact Ideal.Quotient.eq.1 (AlgHom.congr_fun h f)
  refine ⟨hsub, le_antisymm (fun g hg => ?_) (Ideal.map_le_iff_le_comap.2 fun f hf => ?_)⟩
  · have hid : cutHom w n (rename Subtype.val g) = g := by
      rw [← AlgHom.comp_apply, show (cutHom w n).comp (rename Subtype.val) = AlgHom.id ℚ _ from
        algHom_ext fun i => by simp [cutHom_X], AlgHom.id_apply]
    rw [← hid]
    exact Ideal.mem_map_of_mem _ hg
  · rw [Ideal.mem_comap, Ideal.mem_comap]
    have := add_mem (hsub f) hf
    rwa [sub_add_cancel] at this

section State

/-- The cut left ends lie in the span of the cut left ends. -/
theorem left_mem (I : Ideal (MvPolynomial (Fin (size w)) ℚ)) (k : Fin m) (hk : (k : ℕ) < n) :
    (X (colIdx w (.left k)) : MvPolynomial (Fin (size w)) ℚ) ∈
      I ⊔ Ideal.span {f | ∃ k : Fin m, (k : ℕ) < n ∧ f = X (colIdx w (.left k))} :=
  Ideal.mem_sup_right (Ideal.subset_span ⟨k, hk, rfl⟩)

variable (v : List (Fin (m - 1) × Bool)) (hv : v.length = w.length)
  (hpos : ∀ t : Fin w.length, ((v.get (t.cast hv.symm)).1 : ℕ) = pos w t)
  (s : (Braid.closureDiagram v).State)

include hpos hv in
/-- The cut ends lie in the preimage of the squares with the cut left ends. -/
theorem right_mem (k : Fin m) (hk : (k : ℕ) < n) :
    (X (colIdx w (.right k)) : MvPolynomial (Fin (size w)) ℚ) ∈
      (squareIdeal ℚ ((Braid.closureDiagram v).Circle s)).comap (circleAlgHom w v s) ⊔
        Ideal.span {f | ∃ k : Fin m, (k : ℕ) < n ∧ f = X (colIdx w (.left k))} := by
  rw [← sub_add_cancel (X (colIdx w (.right k)) : MvPolynomial (Fin (size w)) ℚ)
    (X (colIdx w (.left k)))]
  refine add_mem (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right (Ideal.subset_span ⟨k, hk, rfl⟩))
  rw [Ideal.mem_comap, map_sub, circleAlgHom_X, circleAlgHom_X, colArc_right w v hv hpos,
    colSign_colIdx, colSign_colIdx]
  simp [position]

include hpos hv in
/-- **The top ideal in the cut variables**: the preimage of the squares of the circles without cut
strands. -/
theorem comap_cutSegmentHom (h : IsWordCode w hn S) (hn0 : 0 < n) (s' : Fin w.length → Bool)
    (hs : ∀ t, turned w n S s' t = !smoothingChoice w v hv s t) :
    (S.topIdeal ℚ s').comap (cutSegmentHom h) =
      (variableSquaresIdeal ℚ (FreeCircle w v n s)).comap (cutCircleHom w v n s) := by
  rw [comap_cutCircleHom_eq w v s hv hpos ⟨⟨0, hn0.trans_le hn⟩, hn0⟩,
    ← (comap_rename_val (left_mem (n := n) _) (right_mem (n := n) v hv hpos s)).2, ← comap_topIdeal v hv hpos s h hn0 s' hs]
  ext f
  simp [cutSegmentHom]

end State

/-- **The meetings lie on different circles exactly when the state is through.** -/
theorem isTopState_iff_isThrough (h : IsWordCode w hn S) {R : Fin w.length → Bool}
    {s' : Fin w.length → Bool} (hs : ∀ t, turned w n S s' t = R t) :
    S.IsTopState s' ↔ IsThrough w n R := by
  rw [isThrough_iff_closure, ← funext hs]
  constructor
  · intro htop k k' hk hk' e
    obtain ⟨j, rfl⟩ := exists_meetPosition_eq (hn := hn) hk
    obtain ⟨j', rfl⟩ := exists_meetPosition_eq (hn := hn) hk'
    exact congrArg (meetPosition hn) (htop (S.circ_eq_iff.2 ((h.rel_iff s' (.inl j) (.inl j')).2 e)))
  · exact fun H j j' e => meetPosition_injective (H _ _ (meetPosition_lt j) (meetPosition_lt j')
      ((h.rel_iff s' (.inl j) (.inl j')).1 (S.circ_eq_iff.1 e)))

/-- The segment that ends at the point before a node. -/
theorem segmentOf_inPoint (h : IsWordCode w hn S) (q : Node n w.length) :
    segmentOf h (inPoint w hn q) = S.inSeg q :=
  eq_of_steps (steps_segmentOf h _) (h.steps_inSeg q)

/-- The image of a column outside the cut left ends. -/
theorem cutSegmentHom_cutHom_X (h : IsWordCode w hn S) {c : Col w}
    (hc : ∀ k : Fin m, c ≠ .left k) :
    cutSegmentHom h (cutHom w n (X (colIdx w c))) =
      C ((-1 : ℚ) ^ (position w c : ℕ)) * X (segmentOf h (colPoint w (colIdx w c))) := by
  have e : (X (colIdx w c) : MvPolynomial (Fin (size w)) ℚ) =
      X (⟨colIdx w c, fun k _ e => hc k ((colIdx w).injective e)⟩ : CutVar w n).1 := rfl
  rw [e, cutHom_X, cutSegmentHom, AlgHom.comp_apply, rename_X, segmentHom_X, colSign_colIdx]

/-- The column of the step into a letter at an entry. -/
theorem cutSegmentHom_step (h : IsWordCode w hn S) (t : Fin w.length) (b : Bool) :
    cutSegmentHom h (cutHom w n (X (colIdx w (.step t (entry w t b))))) =
      C ((-1 : ℚ) ^ (entry w t b : ℕ)) * X (S.inSeg (Sum.inr (t, b))) := by
  rw [cutSegmentHom_cutHom_X h (c := .step t (entry w t b)) (fun _ e => by simp at e),
    ← segmentOf_inPoint h,
    show colPoint w (colIdx w (.step t (entry w t b))) = inPoint w hn (Sum.inr (t, b)) by
      simp [colPoint, inPoint, height, position, Fin.ext_iff]]
  rfl

/-- The column out of a letter on a side. -/
theorem cutSegmentHom_exit (h : IsWordCode w hn S) (t : Fin w.length) (e b : Bool)
    (hb : side w t (!(sgn w t ^^ e)) = entry w t (!b)) :
    cutSegmentHom h (cutHom w n (X (colIdx w (.exit t e)))) =
      C ((-1 : ℚ) ^ (entry w t (!b) : ℕ)) * X (Sum.inr (t, b)) := by
  rw [cutSegmentHom_cutHom_X h (c := .exit t e) (fun _ e => by simp at e),
    show position w (.exit t e) = entry w t (!b) from hb,
    show colPoint w (colIdx w (.exit t e)) = outPoint w hn (Sum.inr (t, b)) by
      simp [colPoint, outPoint, height, position, Fin.ext_iff, ← hb],
    segmentOf_outPoint]

/-- The two segments at a crossing count twice in the sum of the four ends. -/
theorem sum_ends_sub_mem {p : ℕ} (T : StrandCode n p) (c : Fin p) (s : Fin p → Bool) :
    X (T.inSeg (Sum.inr (c, true))) + X (T.inSeg (Sum.inr (c, false))) +
        X (Sum.inr (c, true)) + X (Sum.inr (c, false)) - C 2 * T.segSum ℚ c ∈
      T.topIdeal ℚ s := by
  have hrel : ∀ {y y'}, T.Rel s y y' →
      (X y - X y' : MvPolynomial (Node n p) ℚ) ∈ T.topIdeal ℚ s := fun hy =>
    Ideal.subset_span (Or.inl (Or.inl ⟨_, _, hy, rfl⟩))
  rw [StrandCode.segSum, map_ofNat]
  by_cases hc : s c = T.oriented c
  · have h1 := hrel (.rel _ _ (StrandCode.Link.straight c true hc))
    have h2 := hrel (.rel _ _ (StrandCode.Link.straight c false hc))
    simp only [Bool.not_true, Bool.not_false] at h1 h2
    convert sub_mem h1 h2 using 1
    simp only [StrandCode.segIn, StrandCode.segOut]
    ring
  · have h1 := hrel (.rel _ _ (StrandCode.Link.turnedIn c hc))
    have h2 := hrel (.rel _ _ (StrandCode.Link.turnedOut c hc))
    convert add_mem h1 h2 using 1
    simp only [StrandCode.segIn, StrandCode.segOut]
    ring

/-- **The slope of a block at the bit of its crossing** is a multiple of the sum of the two
segments at the crossing. -/
theorem cutSegmentHom_slope (h : IsWordCode w hn S) (hm : 0 < m) (t : Fin w.length)
    (s' : Fin w.length → Bool) :
    cutSegmentHom h (cutHom w n ((blockGrid w ℚ hm).slope t (sgn w t))) -
        C (-2 * (-1) ^ (lo w t : ℕ)) * S.segSum ℚ t ∈ S.topIdeal ℚ s' := by
  have hsum := Ideal.mul_mem_left _ (C (-(-1 : ℚ) ^ (lo w t : ℕ))) (sum_ends_sub_mem S t s')
  convert hsum using 1
  have hpar : ((-1 : ℚ) ^ (hi w t : ℕ)) = -(-1) ^ (lo w t : ℕ) := by
    simp [hi, lo, pow_succ]
  have hup : entry w t (sgn w t) = hi w t := by simp [entry, side]
  have hlo : entry w t (!sgn w t) = lo w t := by cases hs : sgn w t <;> simp [entry, side, hs]
  cases hs : sgn w t <;> simp only [hs, Bool.not_false, Bool.not_true] at hup hlo
  · have e₁ := cutSegmentHom_exit h t false true (by simp [hup, side, hs])
    have e₂ := cutSegmentHom_exit h t true false (by simp [hlo, side, hs])
    simp only [BlockGrid.slope, upperRow_blockGrid, lowerRow_blockGrid, leftCol_blockGrid,
      rightCol_blockGrid, colW, colE, map_add, map_sub]
    rw [e₁, e₂, ← hup, cutSegmentHom_step h t false, hup, ← hlo, cutSegmentHom_step h t true,
      hlo]
    simp only [Bool.not_true, Bool.not_false, hup, hlo, hpar, map_neg, map_mul, map_ofNat]
    ring
  · have e₁ := cutSegmentHom_exit h t false true (by simp [hlo, side, hs])
    have e₂ := cutSegmentHom_exit h t true false (by simp [hup, side, hs])
    simp only [BlockGrid.slope, upperRow_blockGrid, lowerRow_blockGrid, leftCol_blockGrid,
      rightCol_blockGrid, colW, colE, map_add, map_sub]
    rw [e₁, e₂, ← hup, cutSegmentHom_step h t true, hup, ← hlo, cutSegmentHom_step h t false,
      hlo]
    simp only [Bool.not_true, Bool.not_false, hup, hlo, hpar, map_neg, map_mul, map_ofNat]
    ring

section Blocks

variable (o : Equiv.Perm (Fin w.length)) (v : Fin w.length → Bool)

/-- The bits of a vertex of the cube turn back the same letters of the code of the word. -/
theorem turned_flip (h : IsWordCode w hn S) (t : Fin w.length) :
    turned w n S ((fun i => !v i) ∘ o.symm) t = Grid.BraidGrid.turned w o v t := by
  simp [turned, Grid.BraidGrid.turned, h.oriented]

/-- The cut variables in the segments of the code with the crossings in the order of the blocks. -/
def blockSegmentHom (h : IsWordCode w hn S) :
    MvPolynomial (CutVar w n) ℚ →ₐ[ℚ] MvPolynomial (Node n w.length) ℚ :=
  (rename (StrandCode.permuteNode o)).comp (cutSegmentHom h)

/-- **The relations of a vertex in the segments**: the top ideal pulls back to the preimage of
the squares of the circles without cut strands. -/
theorem comap_blockSegmentHom (h : IsWordCode w hn S) (hn0 : 0 < n) :
    ((S.permute o).topIdeal ℚ fun i => !v i).comap (blockSegmentHom o h) =
      (variableSquaresIdeal ℚ (FreeCircle w (flipWord w) n (turnedState w o v))).comap
        (cutCircleHom w (flipWord w) n (turnedState w o v)) := by
  rw [← comap_cutSegmentHom (flipWord w) (length_flipWord w) (pos_flipWord w)
    (turnedState w o v) h hn0 ((fun i => !v i) ∘ o.symm) fun t => by
      rw [turned_flip o v h, smoothingChoice_turnedState, Bool.not_not]]
  ext f
  simp only [Ideal.mem_comap, blockSegmentHom, AlgHom.comp_apply]
  exact S.rename_mem_topIdeal_permute o ℚ _ _

/-- **A vertex has the meetings on different circles exactly when it is through.** -/
theorem isTopState_permute_iff (h : IsWordCode w hn S) :
    (S.permute o).IsTopState (fun i => !v i) ↔ IsThrough w n (Grid.BraidGrid.turned w o v) := by
  rw [← isTopState_iff_isThrough h (turned_flip o v h)]
  exact forall_congr' fun j => forall_congr' fun j' => imp_congr
    (S.circ_permute_iff o (fun i => !v i) (Sum.inl j) (Sum.inl j')) Iff.rfl

/-- **The slope of a block at the bit of its crossing in the segments of the ordered code.** -/
theorem blockSegmentHom_slope (h : IsWordCode w hn S) (hn0 : 0 < n) (i : Fin w.length) :
    blockSegmentHom o h ((fusedGrid w hn0 hn o).slope i ((sgn w ∘ o) i)) -
        C (-2 * (-1) ^ (lo w (o i) : ℕ)) * (S.permute o).segSum ℚ i ∈
      (S.permute o).topIdeal ℚ fun i => !v i := by
  have hseg : (S.permute o).segSum ℚ i = rename (StrandCode.permuteNode o) (S.segSum ℚ (o i)) := by
    have hin := S.inSeg_permute o (Sum.inr (o i, false))
    rw [StrandCode.permuteNode_inr, Equiv.symm_apply_apply] at hin
    simp only [StrandCode.segSum, StrandCode.segIn, StrandCode.segOut, map_add, rename_X,
      StrandCode.permuteNode_inr, Equiv.symm_apply_apply, hin]
  rw [(mid_slope_fusedGrid w hn0 hn o i).2, hseg, blockSegmentHom, AlgHom.comp_apply,
    ← rename_C (R := ℚ) (StrandCode.permuteNode (n := n) o), ← map_mul, ← map_sub]
  exact (S.rename_mem_topIdeal_permute o ℚ _ _).2
    (cutSegmentHom_slope h (hn0.trans_le hn) (o i) _)

end Blocks

end FloerLinks.GrigsbyNi.Braided

end
