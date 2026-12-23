/-
The circles of the designed grid in the segments of the strand code of a word.
-/
import Canon.Lemmas.Dowlin.DesignedKernel
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braided.WordCode
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.TopAlgebra
import Mathlib.RingTheory.Ideal.Maps

/-!
# The designed grid and the code of the word

A column of the designed grid stands at a level between the letters and a position, and every
such point carries a column.  Two columns lie on one circle of a state of the closure diagram
exactly when their points are joined in the smoothing of the closed word, so sending the variable
of a column to the signed segment through its point turns the algebra of the circles, with the
cut positions killed, into the top algebra of the code.

## Main results

* `FloerLinks.GrigsbyNi.Braided.colPoint_surjective`: every point carries a column.
* `FloerLinks.GrigsbyNi.Braided.circleOf_colArc_eq_iff`: the circles of the columns.
* `FloerLinks.GrigsbyNi.Braided.comap_topIdeal`: the top ideal in the variables of the columns.
-/

open Function Relation MvPolynomial Dowlin Grid.BraidGrid FloerLinks.GrigsbyNi.Seam

noncomputable section

namespace FloerLinks.GrigsbyNi.Braided

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)}

variable (w) in
/-- The point of a column: the level at which it is drawn and the position of its strand. -/
def colPoint (i : Fin (size w)) : Point w :=
  (⟨height w ((colIdx w).symm i), Nat.lt_succ_of_le (height_le w _)⟩,
    position w ((colIdx w).symm i))

/-- Every point carries a column. -/
theorem colPoint_surjective : Surjective (colPoint w) := by
  rintro ⟨t, k⟩
  induction t using Fin.lastCases with
  | last =>
    exact ⟨colIdx w (.right k), by simp [colPoint, height, position, Fin.ext_iff]⟩
  | cast t =>
    exact ⟨colIdx w (.step t k), by simp [colPoint, height, position, Fin.ext_iff]⟩

variable (v : List (Fin (m - 1) × Bool)) (hv : v.length = w.length)
  (hpos : ∀ t : Fin w.length, ((v.get (t.cast hv.symm)).1 : ℕ) = pos w t)
  (s : (Braid.closureDiagram v).State)

/-- The circle of a state at a point. -/
def pointCircle (x : Point w) : (Braid.closureDiagram v).Circle s :=
  (Braid.closureDiagram v).circleOf s (Braid.arcAt v x.2 x.1.val)

/-- The circle at the point of a column is the circle of its arc. -/
theorem pointCircle_colPoint (i : Fin (size w)) :
    pointCircle v s (colPoint w i) = (Braid.closureDiagram v).circleOf s (colArc w v i) :=
  rfl

include hpos

/-- Points that a segment of the smoothing joins are on one circle. -/
theorem pointCircle_eq_of_stateJoin {x y : Point w}
    (hxy : StateJoin w 0 (fun t => !smoothingChoice w v hv s t) x y) :
    pointCircle v s x = pointCircle v s y := by
  have hs : ∀ (c : Fin v.length) (i j : ZMod 4),
      (Braid.closureDiagram v).smooth s (c, i) = (c, j) →
      (Braid.closureDiagram v).circleOf s ((Braid.closureDiagram v).edgeOf (c, i)) =
        (Braid.closureDiagram v).circleOf s ((Braid.closureDiagram v).edgeOf (c, j)) :=
    fun c i j h => by
      rw [(Braid.closureDiagram v).circleOf_edgeOf, (Braid.closureDiagram v).circleOf_edgeOf,
        ← (Braid.closureDiagram v).dartCircle_smooth s (c, i), h]
      rfl
  unfold pointCircle
  cases hxy with
  | vertical t k hk =>
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases hmem : k = lo w t ∨ k = hi w t
    · have hr : smoothingChoice w v hv s t = true := by simpa using hk (by simpa using hmem)
      obtain ⟨h₁, h₂⟩ := smooth_dart v s (t.cast hv.symm) hr
      rcases hmem with rfl | rfl
      · obtain ⟨e₁, e₂⟩ := arcAt_side w v hv hpos t false
        simp only [side, Bool.false_eq_true, if_false] at e₁ e₂
        rw [e₁, e₂]
        exact hs _ 2 3 h₂
      · obtain ⟨e₁, e₂⟩ := arcAt_side w v hv hpos t true
        simp only [side, if_true] at e₁ e₂
        rw [e₁, e₂]
        exact hs _ 1 0 h₁
    · rw [not_or] at hmem
      rw [arcAt_succ w v hv hpos hmem.1 hmem.2]
  | lower t ht =>
    obtain ⟨h₁, -⟩ := smooth_dart' v s (t.cast hv.symm)
      (show smoothingChoice w v hv s t = false by simpa using ht)
    obtain ⟨e₁, -⟩ := arcAt_side w v hv hpos t false
    obtain ⟨e₂, -⟩ := arcAt_side w v hv hpos t true
    simp only [side, Bool.false_eq_true, if_false, if_true] at e₁ e₂
    simp only [Fin.val_castSucc]
    rw [e₁, e₂]
    exact (hs _ 1 2 h₁).symm
  | upper t ht =>
    obtain ⟨-, h₂⟩ := smooth_dart' v s (t.cast hv.symm)
      (show smoothingChoice w v hv s t = false by simpa using ht)
    obtain ⟨-, e₁⟩ := arcAt_side w v hv hpos t false
    obtain ⟨-, e₂⟩ := arcAt_side w v hv hpos t true
    simp only [side, Bool.false_eq_true, if_false, if_true] at e₁ e₂
    simp only [Fin.val_succ]
    rw [e₁, e₂]
    exact hs _ 3 0 h₂
  | closing k hk =>
    simp only [Fin.val_zero, Fin.val_last, ← hv, Braid.arcAt_length]

omit hpos in
/-- The points of joined columns are joined in the smoothing of the closed word. -/
theorem eqvGen_colPoint_of_smoothingJoin {a c : Fin (size w)}
    (h : (diagram w (crossings w)).SmoothingJoin (colW w) (colE w)
      (smoothingChoice w v hv s) a c) :
    EqvGen (StateJoin w 0 fun t => !smoothingChoice w v hv s t) (colPoint w a) (colPoint w c) := by
  set R : Fin w.length → Bool := fun t => !smoothingChoice w v hv s t
  have hpoint : ∀ x : Col w, colPoint w (colIdx w x) =
      (⟨height w x, Nat.lt_succ_of_le (height_le w x)⟩, position w x) := fun x => by
    simp [colPoint]
  have hin : ∀ (t : Fin w.length) (u : Bool),
      colPoint w (colIdx w (.step t (side w t u))) = (t.castSucc, side w t u) := fun t u => by
    simp [hpoint, height, position, Fin.ext_iff]
  have hout : ∀ (t : Fin w.length) (e : Bool),
      colPoint w (colIdx w (.exit t e)) = (t.succ, side w t (!(sgn w t ^^ e))) := fun t e => by
    simp [hpoint, height, position, Fin.ext_iff]
  cases h with
  | outside hc hO =>
    obtain rfl := eq_colO_rowX w hO
    obtain ⟨c, rfl⟩ := (colIdx w).surjective c
    rw [(colIdx w).symm_apply_apply]
    obtain ⟨x, rfl⟩ : ∃ x, c = colX w (crossings w) x := ⟨_, (colX_rowX w (crossings w) c).symm⟩
    rw [rowX_colX]
    rcases x with j | ⟨j, t⟩ | ⟨t, u⟩
    · simp only [colO, colX, hpoint]
      simp only [height, position]
      exact .symm _ _ (.rel _ _ (.closing j (Nat.zero_le _)))
    · have hX : colPoint w (colIdx w (colX w (crossings w) (.strand j t))) = (t, j) := by
        by_cases ht : t = Fin.last w.length
        · subst ht
          simp [hpoint, colX, height, position, Fin.ext_iff]
        · simp [hpoint, colX, height, position, ht]
      rw [hX]
      induction t using Fin.cases with
      | zero =>
        convert EqvGen.refl ((0, j) : Point w) using 1
        simp [hpoint, colO, height, position]
      | succ t =>
        simp only [colO, Fin.succ_ne_zero, dite_false, Fin.pred_succ]
        split_ifs with h₁ h₂
        · subst h₁
          rw [hout]
          cases sgn w t <;> simp [side] <;> exact .refl _
        · subst h₂
          rw [hout]
          cases sgn w t <;> simp [side] <;> exact .refl _
        · rw [hpoint]
          exact .rel _ _ (.vertical t j fun hmem => by simp [h₁, h₂] at hmem)
    · exfalso
      simp only [colX, colW, colE, ne_eq, EmbeddingLike.apply_eq_iff_eq] at hc
      have := hc t
      revert this
      cases sgn w t <;> cases u <;> simp [crossings]
  | @orientedW t a hr hO =>
    obtain rfl := eq_colO_rowX w hO
    simp only [colE, colW, (colIdx w).symm_apply_apply, colO_rowX_exit, hin, hout]
    refine .rel _ _ ?_
    convert StateJoin.vertical (n := 0) (R := R) t (side w t (!(sgn w t ^^ false))) fun _ =>
      by simp only [R, hr, Bool.not_true] using 2
    cases sgn w t <;> rfl
  | @orientedE t a hr hO =>
    obtain rfl := eq_colO_rowX w hO
    simp only [colE, colW, (colIdx w).symm_apply_apply, colO_rowX_exit, hin, hout]
    refine .rel _ _ ?_
    convert StateJoin.vertical (n := 0) (R := R) t (side w t (!(sgn w t ^^ true))) fun _ =>
      by simp only [R, hr, Bool.not_true] using 2
    cases sgn w t <;> rfl
  | @incoming t a b hr ha hb =>
    obtain rfl := eq_colO_rowX w ha
    obtain rfl := eq_colO_rowX w hb
    simp only [colE, colW, (colIdx w).symm_apply_apply, colO_rowX_exit, hin]
    cases sgn w t <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      side, Bool.false_eq_true, if_false, if_true]
    · exact .rel _ _ (.lower t (by simp [R, hr]))
    · exact .symm _ _ (.rel _ _ (.lower t (by simp [R, hr])))
  | @outgoing t hr =>
    simp only [colE, colW, hout]
    cases sgn w t <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      side, Bool.false_eq_true, if_false, if_true]
    · exact .symm _ _ (.rel _ _ (.upper t (by simp [R, hr])))
    · exact .rel _ _ (.upper t (by simp [R, hr]))

include hpos in
/-- Points joined in the smoothing of the closed word are on one circle. -/
theorem pointCircle_eq_of_eqvGen {x y : Point w}
    (h : EqvGen (StateJoin w 0 fun t => !smoothingChoice w v hv s t) x y) :
    pointCircle v s x = pointCircle v s y := by
  induction h with
  | rel x y h => exact pointCircle_eq_of_stateJoin v hv hpos s h
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Two columns lie on one circle exactly when their points are joined in the smoothing of the
closed word.** -/
theorem circleOf_colArc_eq_iff (a c : Fin (size w)) :
    (Braid.closureDiagram v).circleOf s (colArc w v a) =
        (Braid.closureDiagram v).circleOf s (colArc w v c) ↔
      EqvGen (StateJoin w 0 fun t => !smoothingChoice w v hv s t)
        (colPoint w a) (colPoint w c) := by
  constructor
  · intro h
    have h' := (eqvGen_smoothingJoin_iff w v hv hpos s a c).2 h
    clear h
    induction h' with
    | rel x y h => exact eqvGen_colPoint_of_smoothingJoin v hv s h
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  · exact pointCircle_eq_of_eqvGen v hv hpos s

omit hpos

variable {n : ℕ} {hn : n ≤ m} {S : StrandCode n w.length}

/-- The segment through a point. -/
def segmentOf (h : IsWordCode w hn S) (x : Point w) : Node n w.length := (h.covered x).choose

/-- The segment through a point runs through it. -/
theorem steps_segmentOf (h : IsWordCode w hn S) (x : Point w) :
    Steps w n (outPoint w hn (segmentOf h x)) x :=
  (h.covered x).choose_spec

/-- The segment at the start of a segment is this segment. -/
theorem segmentOf_outPoint (h : IsWordCode w hn S) (q : Node n w.length) :
    segmentOf h (outPoint w hn q) = q :=
  eq_of_steps (steps_segmentOf h _) .refl

/-- The variables of the columns, sent to the signed segments through their points. -/
def segmentHom (h : IsWordCode w hn S) :
    MvPolynomial (Fin (size w)) ℚ →ₐ[ℚ] MvPolynomial (Node n w.length) ℚ :=
  aeval fun i => C (colSign w i) * X (segmentOf h (colPoint w i))

/-- The image of the variable of a column. -/
theorem segmentHom_X (h : IsWordCode w hn S) (i : Fin (size w)) :
    segmentHom h (X i) = C (colSign w i) * X (segmentOf h (colPoint w i)) :=
  aeval_X _ i

variable (w) in
/-- The circle through a segment. -/
def segmentCircle (hn : n ≤ m) (q : Node n w.length) : (Braid.closureDiagram v).Circle s :=
  pointCircle v s (outPoint w hn q)

include hpos hv in
/-- The segment through a point is on the circle at the point. -/
theorem segmentCircle_segmentOf (h : IsWordCode w hn S) (x : Point w) :
    segmentCircle w v s hn (segmentOf h x) = pointCircle v s x :=
  pointCircle_eq_of_eqvGen v hv hpos s (IsWordCode.eqvGen_of_steps _ (steps_segmentOf h x))

include hpos hv in
/-- The circles of the columns factor through the segments. -/
theorem rename_comp_segmentHom (h : IsWordCode w hn S) :
    (rename (segmentCircle w v s hn)).comp (segmentHom h) = circleAlgHom w v s := by
  refine MvPolynomial.algHom_ext fun i => ?_
  rw [AlgHom.comp_apply, segmentHom_X, map_mul, rename_C, rename_X, circleAlgHom_X,
    segmentCircle_segmentOf v hv hpos s h, pointCircle_colPoint]

include hpos hv in
/-- Every circle runs through a segment. -/
theorem segmentCircle_surjective (h : IsWordCode w hn S) :
    Surjective (segmentCircle w v s hn : Node n w.length → _) := fun C => by
  obtain ⟨e, rfl⟩ := (Braid.closureDiagram v).circleOf_surjective s C
  obtain ⟨i, rfl⟩ := colArc_surjective w v hv e
  exact ⟨segmentOf h (colPoint w i), segmentCircle_segmentOf v hv hpos s h _⟩

include hpos in
/-- Two segments are on one circle exactly when the code relates them. -/
theorem segmentCircle_eq_iff (h : IsWordCode w hn S) {s' : Fin w.length → Bool}
    (hs : ∀ t, turned w n S s' t = !smoothingChoice w v hv s t) (q q' : Node n w.length) :
    segmentCircle w v s hn q = segmentCircle w v s hn q' ↔ S.Rel s' q q' := by
  rw [h.rel_iff, funext hs]
  refine ⟨fun e => ?_, pointCircle_eq_of_eqvGen v hv hpos s⟩
  obtain ⟨a, ha⟩ := colPoint_surjective (outPoint w hn q)
  obtain ⟨c, hc⟩ := colPoint_surjective (outPoint w hn q')
  rw [← ha, ← hc]
  unfold segmentCircle at e
  rw [← ha, ← hc] at e
  exact (circleOf_colArc_eq_iff v hv hpos s a c).1 e

/-- The point of a left end of a cut strand starts a meeting segment. -/
theorem colPoint_left_meetPosition (hn : n ≤ m) (j : Fin n) :
    colPoint w (colIdx w (.left (meetPosition hn j))) = outPoint w hn (Sum.inl j) := by
  simp [colPoint, outPoint, height, position]

/-- The left ends of the cut strands give the circles of the meetings. -/
theorem map_span_left (hn : n ≤ m) :
    (Ideal.span {f : MvPolynomial (Fin (size w)) ℚ |
        ∃ k : Fin m, (k : ℕ) < n ∧ f = X (colIdx w (.left k))}).map (circleAlgHom w v s) =
      Ideal.span (Set.range fun j : Fin n => X (segmentCircle w v s hn (Sum.inl j))) := by
  have himage : ∀ j : Fin n, circleAlgHom w v s (X (colIdx w (.left (meetPosition hn j)))) =
      C (colSign w (colIdx w (.left (meetPosition hn j)))) *
        X (segmentCircle w v s hn (Sum.inl j)) := fun j => by
    rw [circleAlgHom_X, ← pointCircle_colPoint, colPoint_left_meetPosition hn j, segmentCircle]
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨j, rfl⟩ := exists_meetPosition_eq (hn := hn) hk
    rw [SetLike.mem_coe, Ideal.mem_comap, himage]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    have hmem := Ideal.mul_mem_left _ (C (colSign w (colIdx w (.left (meetPosition hn j)))))
      (Ideal.mem_map_of_mem (circleAlgHom w v s)
        (Ideal.subset_span (s := {f : MvPolynomial (Fin (size w)) ℚ |
          ∃ k : Fin m, (k : ℕ) < n ∧ f = X (colIdx w (.left k))})
          ⟨meetPosition hn j, meetPosition_lt j, rfl⟩))
    rwa [himage, ← mul_assoc, ← C_mul, colSign_mul_self, C_1, one_mul] at hmem

include hpos in
/-- The image of the top ideal in the circles: the squares and the meetings. -/
theorem map_rename_topIdeal (h : IsWordCode w hn S) (hn0 : 0 < n) {s' : Fin w.length → Bool}
    (hs : ∀ t, turned w n S s' t = !smoothingChoice w v hv s t) :
    (S.topIdeal ℚ s').map (rename (segmentCircle w v s hn)) =
      squareIdeal ℚ ((Braid.closureDiagram v).Circle s) ⊔
        Ideal.span (Set.range fun j : Fin n => X (segmentCircle w v s hn (Sum.inl j))) := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [Ideal.map_le_iff_le_comap, StrandCode.topIdeal, Ideal.span_le]
    rintro g ((⟨y, y', hy, rfl⟩ | ⟨y, rfl⟩) | ⟨j, rfl⟩) <;>
      simp only [SetLike.mem_coe, Ideal.mem_comap, map_sub, map_pow, rename_X]
    · rw [(segmentCircle_eq_iff v hv hpos s h hs y y').2 hy, sub_self]
      exact zero_mem _
    · rw [← sub_add_cancel (X (segmentCircle w v s hn y) ^ 2)
        (X (segmentCircle w v s hn (Sum.inl ⟨0, hn0⟩)) ^ 2)]
      exact add_mem (Ideal.mem_sup_left (sq_sub_sq_mem _ _)) (Ideal.mem_sup_right
        (Ideal.pow_mem_of_mem _ (Ideal.subset_span (s := Set.range fun j : Fin n =>
          X (segmentCircle w v s hn (Sum.inl j))) ⟨⟨0, hn0⟩, rfl⟩) 2 two_pos))
    · exact Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)
  · rw [squareIdeal, Ideal.span_le]
    rintro _ ⟨⟨a, c⟩, rfl⟩
    obtain ⟨p, rfl⟩ := segmentCircle_surjective v hv hpos s h a
    obtain ⟨q, rfl⟩ := segmentCircle_surjective v hv hpos s h c
    have hmem := Ideal.mem_map_of_mem (rename (segmentCircle w v s hn)) (sub_mem
      (show (X p ^ 2 : MvPolynomial _ ℚ) ∈ S.topIdeal ℚ s' from
        Ideal.subset_span (Or.inl (Or.inr ⟨p, rfl⟩)))
      (show (X q ^ 2 : MvPolynomial _ ℚ) ∈ S.topIdeal ℚ s' from
        Ideal.subset_span (Or.inl (Or.inr ⟨q, rfl⟩))))
    simpa only [map_sub, map_pow, rename_X, SetLike.mem_coe] using hmem
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    have hmem := Ideal.mem_map_of_mem (rename (segmentCircle w v s hn))
      (show (X (Sum.inl j) : MvPolynomial _ ℚ) ∈ S.topIdeal ℚ s' from
        Ideal.subset_span (Or.inr ⟨j, rfl⟩))
    simpa only [rename_X, SetLike.mem_coe] using hmem

include hpos in
/-- What the circles send to zero lies in the top ideal. -/
theorem mem_topIdeal_of_rename_eq_zero (h : IsWordCode w hn S) {s' : Fin w.length → Bool}
    (hs : ∀ t, turned w n S s' t = !smoothingChoice w v hv s t)
    {f : MvPolynomial (Node n w.length) ℚ} (hf : rename (segmentCircle w v s hn) f = 0) :
    f ∈ S.topIdeal ℚ s' := by
  let ρ := surjInv (segmentCircle_surjective v hv hpos s h)
  have hρ : (Ideal.Quotient.mkₐ ℚ (S.topIdeal ℚ s')).comp
      (rename (ρ ∘ segmentCircle w v s hn)) = Ideal.Quotient.mkₐ ℚ (S.topIdeal ℚ s') := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, rename_X, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inl (Or.inl ⟨_, _,
      (segmentCircle_eq_iff v hv hpos s h hs _ _).1 (surjInv_eq _ _), rfl⟩))
  have := (AlgHom.congr_fun hρ f).symm
  rwa [AlgHom.comp_apply, ← rename_rename, hf, map_zero, map_zero,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at this

include hpos in
/-- **The top ideal in the variables of the columns**: the kernel of the algebra of the circles,
with the cut left ends killed. -/
theorem comap_topIdeal (h : IsWordCode w hn S) (hn0 : 0 < n) (s' : Fin w.length → Bool)
    (hs : ∀ t, turned w n S s' t = !smoothingChoice w v hv s t) :
    (S.topIdeal ℚ s').comap (segmentHom h) =
      (squareIdeal ℚ ((Braid.closureDiagram v).Circle s)).comap (circleAlgHom w v s) ⊔
        Ideal.span {f | ∃ k : Fin m, (k : ℕ) < n ∧ f = X (colIdx w (.left k))} := by
  have hsurj := rename_surjective (R := ℚ) _ (segmentCircle_surjective v hv hpos s h)
  have hφ := circleAlgHom_surjective w v hv s
  have hJ : ((S.topIdeal ℚ s').map (rename (segmentCircle w v s hn))).comap
      (rename (segmentCircle w v s hn)) = S.topIdeal ℚ s' := by
    rw [Ideal.comap_map_of_surjective _ hsurj, sup_eq_left]
    exact fun f hf => mem_topIdeal_of_rename_eq_zero v hv hpos s h hs hf
  have hker : Ideal.comap (circleAlgHom w v s) ⊥ ≤
      (squareIdeal ℚ ((Braid.closureDiagram v).Circle s)).comap (circleAlgHom w v s) :=
    Ideal.comap_mono bot_le
  conv_lhs => rw [← hJ, map_rename_topIdeal v hv hpos s h hn0 hs, ← map_span_left v s hn,
    ← Ideal.map_comap_of_surjective (circleAlgHom w v s) hφ (squareIdeal ℚ _), ← Ideal.map_sup]
  ext f
  rw [Ideal.mem_comap, Ideal.mem_comap, ← AlgHom.comp_apply, rename_comp_segmentHom v hv hpos s h,
    ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ hφ,
    sup_eq_left.2 (hker.trans le_sup_left)]

end FloerLinks.GrigsbyNi.Braided

end
