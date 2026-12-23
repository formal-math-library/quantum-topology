/-
The algebra of the circles that no cut strand runs on, in the cut variables.
-/
import Canon.Lemmas.Dowlin.DesignedKernel
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.FusedFold
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.WingedPicks

/-!
# The circles of a state without the cut strands

The cut variables map to the polynomials in the circles of a state that carry no cut strand, the
circles of the cut strands going to zero (`Grid.BraidGrid.cutCircleHom`).  The preimage of the
squares is the image of the preimage of the squares of all circles with the cut left ends added
(`Grid.BraidGrid.comap_cutCircleHom_eq`).

## Main declarations

* `Grid.BraidGrid.FreeCircle`, `Grid.BraidGrid.killStrands`, `Grid.BraidGrid.cutCircleHom`.
* `Grid.BraidGrid.comap_cutCircleHom_eq`, `Grid.BraidGrid.card_cutVar`.
-/

open MvPolynomial Function Dowlin

namespace Grid.BraidGrid

variable {m : ℕ} (w v : List (Fin (m - 1) × Bool)) (n : ℕ)

/-- The circles of a state that no cut strand runs on. -/
abbrev FreeCircle (s : (Braid.closureDiagram v).State) : Type :=
  {c : (Braid.closureDiagram v).Circle s // ∀ k : Fin m, (k : ℕ) < n →
    (Braid.closureDiagram v).circleOf s (colArc w v (colIdx w (.left k))) ≠ c}

variable (s : (Braid.closureDiagram v).State)

open scoped Classical in
/-- The circles of the cut strands are sent to zero. -/
noncomputable def killStrands :
    MvPolynomial ((Braid.closureDiagram v).Circle s) ℚ →ₐ[ℚ]
      MvPolynomial (FreeCircle w v n s) ℚ :=
  aeval fun c => if h : ∀ k : Fin m, (k : ℕ) < n →
    (Braid.closureDiagram v).circleOf s (colArc w v (colIdx w (.left k))) ≠ c then X ⟨c, h⟩ else 0

/-- The cut variables in the circles without cut strands. -/
noncomputable def cutCircleHom :
    MvPolynomial (CutVar w n) ℚ →ₐ[ℚ] MvPolynomial (FreeCircle w v n s) ℚ :=
  aeval fun i => killStrands w v n s (circleAlgHom w v s (X i.1))

/-- A circle without a cut strand keeps its variable. -/
theorem killStrands_X_free (c : FreeCircle w v n s) : killStrands w v n s (X c.1) = X c := by
  rw [killStrands, aeval_X, dif_pos c.2]

variable {n}

/-- The circle of a cut strand goes to zero. -/
theorem killStrands_X_strand {k : Fin m} (hk : (k : ℕ) < n) :
    killStrands w v n s
      (X ((Braid.closureDiagram v).circleOf s (colArc w v (colIdx w (.left k))))) = 0 := by
  rw [killStrands, aeval_X, dif_neg fun h => h k hk rfl]

/-- The left end of a cut strand goes to zero. -/
theorem killStrands_circleAlgHom_left {k : Fin m} (hk : (k : ℕ) < n) :
    killStrands w v n s (circleAlgHom w v s (X (colIdx w (.left k)))) = 0 := by
  rw [circleAlgHom_X, map_mul, killStrands_X_strand w v s hk, mul_zero]

/-- Linear forms stay linear. -/
theorem isHomogeneous_killStrands_X (c : (Braid.closureDiagram v).Circle s) :
    (killStrands w v n s (X c)).IsHomogeneous 1 := by
  rw [killStrands, aeval_X]
  split_ifs
  exacts [isHomogeneous_X _ _, isHomogeneous_zero _ _ _]

/-- The cut variables go to linear forms. -/
theorem isHomogeneous_cutCircleHom_X (i : CutVar w n) :
    (cutCircleHom w v n s (X i)).IsHomogeneous 1 := by
  rw [cutCircleHom, aeval_X, circleAlgHom_X, map_mul,
    show killStrands w v n s (C _) = C _ from aeval_C _ _]
  simpa using (isHomogeneous_C _ _).mul (isHomogeneous_killStrands_X w v s _)

/-- Cutting keeps degrees. -/
theorem isHomogeneous_cutHom {f : MvPolynomial (Fin (size w)) ℚ} {j : ℕ}
    (hf : f.IsHomogeneous j) : (cutHom w n f).IsHomogeneous j := by
  rw [aeval_unique (cutHom w n)]
  refine one_mul j ▸ hf.aeval (n := 1) _ fun i => ?_
  by_cases hi : ∀ k : Fin m, (k : ℕ) < n → i ≠ colIdx w (.left k)
  · show (cutHom w n (X (⟨i, hi⟩ : CutVar w n).1)).IsHomogeneous 1
    rw [cutHom_X]
    exact isHomogeneous_X _ _
  · push Not at hi
    obtain ⟨k, hk, rfl⟩ := hi
    rw [comp_apply, cutHom_X_left w hk]
    exact (isHomogeneous_X _ _).neg

/-- Every cut variable comes from a column. -/
theorem cutHom_surjective : Surjective (cutHom w n) := by
  intro f
  refine ⟨rename Subtype.val f, ?_⟩
  rw [← AlgHom.comp_apply, show (cutHom w n).comp (rename Subtype.val) = AlgHom.id ℚ _ from
    algHom_ext fun i => by simp [cutHom_X], AlgHom.id_apply]

/-- The square of a circle goes into the squares. -/
theorem sq_killStrands_X_mem (c : (Braid.closureDiagram v).Circle s) :
    killStrands w v n s (X c) ^ 2 ∈ variableSquaresIdeal ℚ (FreeCircle w v n s) := by
  rw [killStrands, aeval_X]
  split_ifs with h
  · exact Ideal.subset_span ⟨⟨c, h⟩, rfl⟩
  · simp

/-- The squares of all circles go into those of the remaining ones. -/
theorem squareIdeal_le_comap_killStrands :
    squareIdeal ℚ ((Braid.closureDiagram v).Circle s) ≤
      (variableSquaresIdeal ℚ (FreeCircle w v n s)).comap (killStrands w v n s) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, map_sub, map_pow, map_pow]
  exact sub_mem (sq_killStrands_X_mem w v s a) (sq_killStrands_X_mem w v s b)

/-- What goes into the squares lies in the squares of all circles and the cut strands. -/
theorem comap_killStrands_le (hn : ∃ k : Fin m, (k : ℕ) < n)
    {J : Ideal (MvPolynomial ((Braid.closureDiagram v).Circle s) ℚ)}
    (hsq : squareIdeal ℚ ((Braid.closureDiagram v).Circle s) ≤ J)
    (hcut : ∀ k : Fin m, (k : ℕ) < n →
      X ((Braid.closureDiagram v).circleOf s (colArc w v (colIdx w (.left k)))) ∈ J) :
    (variableSquaresIdeal ℚ (FreeCircle w v n s)).comap (killStrands w v n s) ≤ J := by
  let θ : MvPolynomial (FreeCircle w v n s) ℚ →ₐ[ℚ]
      MvPolynomial ((Braid.closureDiagram v).Circle s) ℚ := rename Subtype.val
  have hθ : (Ideal.Quotient.mkₐ ℚ J).comp (θ.comp (killStrands w v n s)) =
      Ideal.Quotient.mkₐ ℚ J := by
    refine algHom_ext fun c => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, killStrands, aeval_X]
    split_ifs with hc
    · simp [θ]
    · push Not at hc
      obtain ⟨k, hk, rfl⟩ := hc
      rw [map_zero, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
      exact hcut k hk
  have hvs : variableSquaresIdeal ℚ (FreeCircle w v n s) ≤ J.comap θ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨c, rfl⟩
    obtain ⟨k, hk⟩ := hn
    rw [SetLike.mem_coe, Ideal.mem_comap, map_pow, show θ (X c) = X c.1 from rename_X _ _,
      ← sub_add_cancel (X c.1 ^ 2)
        (X ((Braid.closureDiagram v).circleOf s (colArc w v (colIdx w (.left k)))) ^ 2)]
    exact add_mem (hsq (sq_sub_sq_mem _ _)) (Ideal.pow_mem_of_mem J (hcut k hk) 2 two_pos)
  intro g hg
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have h := AlgHom.congr_fun hθ g
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h
  rw [← h, Ideal.Quotient.eq_zero_iff_mem]
  exact hvs hg

/-- There are as many variables as columns other than the cut left ends. -/
theorem card_cutVar (hnm : n ≤ m) : Fintype.card (CutVar w n) = size w - n := by
  have hle : n ≤ size w := hnm.trans (le_size w)
  have h : ∀ i : Fin (size w),
      (∀ k : Fin m, (k : ℕ) < n → i ≠ colIdx w (.left k)) ↔ n ≤ (i : ℕ) := fun i => by
    refine ⟨fun h => not_lt.1 fun hi => h ⟨i, hi.trans_le hnm⟩ hi (Fin.ext ?_), fun hi k hk e => ?_⟩
    · rw [colIdx_left_val]
    · rw [e, colIdx_left_val] at hi
      omega
  rw [Fintype.card_congr (Equiv.subtypeEquivRight h), Fintype.card_subtype,
    Finset.card_eq_of_equiv_fin (n := size w - n)]
  exact
    { toFun := fun i => ⟨(i : Fin (size w)) - n, by
        have := (Finset.mem_filter.1 i.2).2
        have := (i : Fin (size w)).isLt
        omega⟩
      invFun := fun j => ⟨⟨j + n, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩⟩
      left_inv := fun i => by
        have := (Finset.mem_filter.1 i.2).2
        exact Subtype.ext (Fin.ext (by simp; omega))
      right_inv := fun j => Fin.ext (by simp) }

variable (hv : v.length = w.length)
  (hpos : ∀ t : Fin w.length, ((v.get (t.cast hv.symm)).1 : ℕ) = pos w t)

include hv hpos

/-- The two ends of a closing arc lie on one arc. -/
theorem colArc_right (k : Fin m) :
    colArc w v (colIdx w (.right k)) = colArc w v (colIdx w (.left k)) :=
  colArc_colO w v hv hpos (.top k) fun _ _ => by simp

/-- **Cutting commutes with killing the strands.** -/
theorem cutCircleHom_cutHom (f : MvPolynomial (Fin (size w)) ℚ) :
    cutCircleHom w v n s (cutHom w n f) = killStrands w v n s (circleAlgHom w v s f) := by
  refine AlgHom.congr_fun (φ₁ := (cutCircleHom w v n s).comp (cutHom w n))
    (φ₂ := (killStrands w v n s).comp (circleAlgHom w v s)) (algHom_ext fun i => ?_) f
  simp only [AlgHom.comp_apply]
  by_cases hi : ∀ k : Fin m, (k : ℕ) < n → i ≠ colIdx w (.left k)
  · rw [show (X i : MvPolynomial (Fin (size w)) ℚ) = X (⟨i, hi⟩ : CutVar w n).1 from rfl,
      cutHom_X, cutCircleHom, aeval_X]
  · push Not at hi
    obtain ⟨k, hk, rfl⟩ := hi
    rw [cutHom_X_left w hk, map_neg, cutCircleHom, aeval_X,
      killStrands_circleAlgHom_left w v s hk]
    rw [circleAlgHom_X, map_mul, colArc_right w v hv hpos, killStrands_X_strand w v s hk,
      mul_zero, neg_zero]

/-- Every polynomial in the remaining circles comes from the cut variables. -/
theorem cutCircleHom_surjective : Surjective (cutCircleHom w v n s) := by
  intro g
  obtain ⟨f, hf⟩ := circleAlgHom_surjective w v hv s (rename Subtype.val g)
  refine ⟨cutHom w n f, ?_⟩
  rw [cutCircleHom_cutHom w v s hv hpos, hf, ← AlgHom.comp_apply,
    show (killStrands w v n s).comp (rename Subtype.val) = AlgHom.id ℚ _ from
      algHom_ext fun c => by simp [killStrands_X_free], AlgHom.id_apply]

omit hpos in
/-- An ideal with the preimage of the squares of all circles and the cut left ends has the
preimage of the squares of the remaining circles. -/
theorem comap_killStrands_circleAlgHom_le (hn : ∃ k : Fin m, (k : ℕ) < n)
    {I : Ideal (MvPolynomial (Fin (size w)) ℚ)}
    (hsq : (squareIdeal ℚ ((Braid.closureDiagram v).Circle s)).comap (circleAlgHom w v s) ≤ I)
    (hcut : ∀ k : Fin m, (k : ℕ) < n → X (colIdx w (.left k)) ∈ I) :
    (variableSquaresIdeal ℚ (FreeCircle w v n s)).comap
      ((killStrands w v n s).comp (circleAlgHom w v s)) ≤ I := by
  intro f hf
  have hsurj := circleAlgHom_surjective w v hv s
  have h : circleAlgHom w v s f ∈ I.map (circleAlgHom w v s) := by
    refine comap_killStrands_le w v s hn (fun g hg => ?_) (fun k hk => ?_) hf
    · obtain ⟨g, rfl⟩ := hsurj g
      exact Ideal.mem_map_of_mem _ (hsq hg)
    · have := Ideal.mul_mem_left _ (C (colSign w (colIdx w (.left k))))
        (Ideal.mem_map_of_mem (circleAlgHom w v s) (hcut k hk))
      rwa [circleAlgHom_X, ← mul_assoc, ← C_mul, colSign_mul_self, C_1, one_mul] at this
  obtain ⟨g, hg, e⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).1 h
  rw [← sub_add_cancel f g]
  refine add_mem (hsq ?_) hg
  rw [Ideal.mem_comap, map_sub, e, sub_self]
  exact Ideal.zero_mem _

/-- **The preimage of the squares**: the image of the preimage of the squares of all circles and
the cut left ends. -/
theorem comap_cutCircleHom_eq (hn : ∃ k : Fin m, (k : ℕ) < n) :
    (variableSquaresIdeal ℚ (FreeCircle w v n s)).comap (cutCircleHom w v n s) =
      Ideal.map (cutHom w n)
        ((squareIdeal ℚ ((Braid.closureDiagram v).Circle s)).comap (circleAlgHom w v s) ⊔
          Ideal.span {x | ∃ k : Fin m, (k : ℕ) < n ∧ x = X (colIdx w (.left k))}) := by
  refine le_antisymm (fun f hf => ?_) (Ideal.map_le_iff_le_comap.2 (sup_le ?_ ?_))
  · obtain ⟨f, rfl⟩ := cutHom_surjective w f
    rw [Ideal.mem_comap, cutCircleHom_cutHom w v s hv hpos] at hf
    exact Ideal.mem_map_of_mem _ (comap_killStrands_circleAlgHom_le w v s hv hn le_sup_left
      (I := _ ⊔ Ideal.span {x | ∃ k : Fin m, (k : ℕ) < n ∧ x = X (colIdx w (.left k))})
      (fun k hk => Ideal.mem_sup_right (Ideal.subset_span ⟨k, hk, rfl⟩)) hf)
  · intro f hf
    rw [Ideal.mem_comap, Ideal.mem_comap, cutCircleHom_cutHom w v s hv hpos]
    exact squareIdeal_le_comap_killStrands w v s hf
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_comap, cutCircleHom_cutHom w v s hv hpos,
      killStrands_circleAlgHom_left w v s hk]
    exact Ideal.zero_mem _

end Grid.BraidGrid
