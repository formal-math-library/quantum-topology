/-
The resolutions of two diagrams side by side.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Lemmas.FurtherProofs.SplitProduct.UnionBuild

/-!
# Joint states

A state of two uncoloured diagrams side by side is a pair of states; degree and shift add, the web
of the state is the union of the two webs, and the steps are those of one of the two with the
signs of the tensor product of complexes.

* `FurtherProofs.SplitProduct.Beside`: the bookkeeping of two diagrams side by side.
* `FurtherProofs.SplitProduct.Beside.joint`: the states of the whole are the pairs.
* `FurtherProofs.SplitProduct.Beside.webUnion`: their webs are the unions.
* `FurtherProofs.SplitProduct.Beside.isStepAt_left`, `Beside.isStepAt_right`: the steps.
-/

namespace FurtherProofs.SplitProduct

open GlFoam FoamCat

/-- The diagram `D''` consists of the uncoloured `D`, left of the axis, and `D'`, right of it, with
named bijections of segments and crossings. -/
structure Beside (D D' D'' : DrawnDiagram) where
  /-- The segments. -/
  edge : Fin D.numEdges ⊕ Fin D'.numEdges ≃ Fin D''.numEdges
  /-- The crossings. -/
  cross : Fin D.numCrossings ⊕ Fin D'.numCrossings ≃ Fin D''.numCrossings
  /-- The crossings of the first come first. -/
  cross_val : ∀ x, (cross x : ℕ) = joinedNumber D D' x
  /-- The segments start where they started. -/
  tail_eq : ∀ x, D''.tail (edge x) = Sum.elim D.tail D'.tail x
  /-- They end where they ended. -/
  head_eq : ∀ x, D''.head (edge x) = Sum.elim D.head D'.head x
  /-- The segments over are kept. -/
  over_eq : ∀ x, D''.overEdge (cross x) = edge (Sum.map D.overEdge D'.overEdge x)
  /-- The segments under are kept. -/
  under_eq : ∀ x, D''.underEdge (cross x) = edge (Sum.map D.underEdge D'.underEdge x)
  /-- The first diagram is left of the axis. -/
  left : ∀ e, (D.tail e).1 < 0 ∧ (D.head e).1 < 0
  /-- The second diagram is right of the axis. -/
  right : ∀ e, 0 < (D'.tail e).1 ∧ 0 < (D'.head e).1
  /-- The first diagram is uncoloured. -/
  uncolouredL : D.IsUncoloured
  /-- The second diagram is uncoloured. -/
  uncolouredR : D'.IsUncoloured
  /-- The whole is uncoloured. -/
  uncoloured : D''.IsUncoloured

theorem exists_beside {D D' D'' : DrawnDiagram} (hs : IsSideBySide D D' D'') (hD : D.IsUncoloured)
    (hD' : D'.IsUncoloured) (hD'' : D''.IsUncoloured) : Nonempty (Beside D D' D'') := by
  obtain ⟨hl, hr, hn, f, hf, hc⟩ := hs
  let cross := finSumFinEquiv.trans (finCongr hn)
  have hval : ∀ x, (cross x : ℕ) = joinedNumber D D' x := by rintro (c | c) <;> rfl
  refine ⟨⟨f, cross, hval, fun x => (hf x).1, fun x => (hf x).2,
    fun x => (hc x _ (hval x)).1, fun x => (hc x _ (hval x)).2, fun e => ⟨hl e, ?_⟩,
    fun e => ⟨hr e, ?_⟩, hD, hD', hD''⟩⟩
  · obtain ⟨e', he', -⟩ := D.existsUnique_next e
    rw [← he']; exact hl e'
  · obtain ⟨e', he', -⟩ := D'.existsUnique_next e
    rw [← he']; exact hr e'

theorem bound_eq {D : DrawnDiagram} (h : D.IsUncoloured) (c : Fin D.numCrossings) :
    min (D.leftColour c) (D.rightColour c) + 1 = 2 := by
  simp [DrawnDiagram.leftColour, DrawnDiagram.rightColour, h _]

/-- The pieces present in a resolution. -/
noncomputable def presentEquiv (D : DrawnDiagram) (r : D.State) :
    Fin (D.resolution r).numEdges ≃ {x : D.Piece // D.pieceThickness r x ≠ 0} :=
  Equiv.ofBijective (fun i => ⟨D.pieceAt r i, D.pieceThickness_pieceAt r i⟩)
    ⟨fun _ _ e => D.pieceAt_injective r (congrArg Subtype.val e), fun ⟨x, hx⟩ => by
      have hm : D.pieceNumber x ∈ D.present r := by simp [DrawnDiagram.present, hx]
      have hr : D.pieceNumber x ∈ Set.range ((D.present r).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hm
      obtain ⟨i, hi⟩ := hr
      exact ⟨i, Subtype.ext (by simp [DrawnDiagram.pieceAt, hi])⟩⟩

theorem pieceAt_symm {D : DrawnDiagram} {r : D.State}
    (z : {x : D.Piece // D.pieceThickness r x ≠ 0}) :
    D.pieceAt r ((presentEquiv D r).symm z) = z.1 :=
  congrArg Subtype.val ((presentEquiv D r).apply_symm_apply z)

namespace Beside

variable {D D' D'' : DrawnDiagram} (B : Beside D D' D'')

theorem isPositive_iff (x : Fin D.numCrossings ⊕ Fin D'.numCrossings) :
    D''.IsPositive (B.cross x) ↔ Sum.elim D.IsPositive D'.IsPositive x := by
  unfold DrawnDiagram.IsPositive
  rw [B.over_eq, B.under_eq, B.tail_eq, B.tail_eq, B.head_eq, B.head_eq]
  rcases x with c | c <;> rfl

theorem leftStrand_eq (x : Fin D.numCrossings ⊕ Fin D'.numCrossings) :
    D''.leftStrand (B.cross x) = B.edge (Sum.map D.leftStrand D'.leftStrand x) := by
  classical
  have h := B.isPositive_iff x
  unfold DrawnDiagram.leftStrand
  rw [B.over_eq, B.under_eq]
  rcases x with c | c <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr] at h ⊢ <;>
    simp only [propext h] <;> split <;> rfl

theorem rightStrand_eq (x : Fin D.numCrossings ⊕ Fin D'.numCrossings) :
    D''.rightStrand (B.cross x) = B.edge (Sum.map D.rightStrand D'.rightStrand x) := by
  classical
  have h := B.isPositive_iff x
  unfold DrawnDiagram.rightStrand
  rw [B.over_eq, B.under_eq]
  rcases x with c | c <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr] at h ⊢ <;>
    simp only [propext h] <;> split <;> rfl

theorem isPlain_iff (x : Fin D.numEdges ⊕ Fin D'.numEdges) :
    D''.IsPlain (B.edge x) ↔ Sum.elim D.IsPlain D'.IsPlain x := by
  constructor
  · intro h
    rcases x with e | e <;> intro c
    · exact ⟨fun he => (h (B.cross (.inl c))).1 (by rw [B.over_eq, Sum.map_inl, he]),
        fun he => (h (B.cross (.inl c))).2 (by rw [B.under_eq, Sum.map_inl, he])⟩
    · exact ⟨fun he => (h (B.cross (.inr c))).1 (by rw [B.over_eq, Sum.map_inr, he]),
        fun he => (h (B.cross (.inr c))).2 (by rw [B.under_eq, Sum.map_inr, he])⟩
  · intro h c
    obtain ⟨c | c, rfl⟩ := B.cross.surjective c <;> rw [B.over_eq, B.under_eq] <;>
      rcases x with e | e <;> simp [B.edge.injective.eq_iff] <;> exact h c

theorem node_eq (x : Fin D.numCrossings ⊕ Fin D'.numCrossings) (i : Fin 8) :
    D''.node (B.cross x) i = Sum.elim (fun c => D.node c i) (fun c => D'.node c i) x := by
  unfold DrawnDiagram.node
  rw [B.leftStrand_eq, B.rightStrand_eq, B.tail_eq, B.tail_eq, B.head_eq, B.head_eq]
  rcases x with c | c <;> rfl

/-! ### States -/

/-- The choices of two states as those of one. -/
noncomputable def joinState (r : D.State) (r' : D'.State) : D''.State := fun c =>
  Fin.cast (bound_eq B.uncoloured c).symm
    (Sum.elim (fun a => Fin.cast (bound_eq B.uncolouredL a) (r a))
      (fun b => Fin.cast (bound_eq B.uncolouredR b) (r' b)) (B.cross.symm c))

theorem joinState_val (r : D.State) (r' : D'.State) (x : Fin D.numCrossings ⊕ Fin D'.numCrossings) :
    (B.joinState r r' (B.cross x) : ℕ) =
      Sum.elim (fun a => (r a : ℕ)) (fun b => (r' b : ℕ)) x := by
  rcases x with a | a <;> simp [joinState]

/-- **The states of the whole are the pairs of states.** -/
noncomputable def joint : D.State × D'.State ≃ D''.State where
  toFun p := B.joinState p.1 p.2
  invFun t :=
    (fun a => Fin.cast (bound_eq B.uncolouredL a).symm
        (Fin.cast (bound_eq B.uncoloured _) (t (B.cross (.inl a)))),
      fun b => Fin.cast (bound_eq B.uncolouredR b).symm
        (Fin.cast (bound_eq B.uncoloured _) (t (B.cross (.inr b)))))
  left_inv p := by
    refine Prod.ext (funext fun a => Fin.ext ?_) (funext fun b => Fin.ext ?_)
    · simpa using B.joinState_val p.1 p.2 (.inl a)
    · simpa using B.joinState_val p.1 p.2 (.inr b)
  right_inv t := funext fun c => Fin.ext <| by
    obtain ⟨x, rfl⟩ := B.cross.surjective c
    rw [B.joinState_val]
    rcases x with a | a <;> rfl

theorem joint_val (r : D.State) (r' : D'.State) (x : Fin D.numCrossings ⊕ Fin D'.numCrossings) :
    (B.joint (r, r') (B.cross x) : ℕ) =
      Sum.elim (fun a => (r a : ℕ)) (fun b => (r' b : ℕ)) x :=
  B.joinState_val r r' x

theorem isJointState_iff (r : D.State) (r' : D'.State) (t : D''.State) :
    IsJointState r r' t ↔ t = B.joint (r, r') := by
  constructor
  · intro h
    funext c
    obtain ⟨x, rfl⟩ := B.cross.surjective c
    exact Fin.ext ((h x _ (B.cross_val x)).trans (B.joint_val r r' x).symm)
  · rintro rfl x c hc
    obtain rfl : c = B.cross x := Fin.ext (hc.trans (B.cross_val x).symm)
    exact B.joint_val r r' x

theorem sum_cross (g : Fin D''.numCrossings → ℤ) :
    ∑ c, g c = ∑ a, g (B.cross (.inl a)) + ∑ b, g (B.cross (.inr b)) := by
  rw [← B.cross.sum_comp, Fintype.sum_sum_type]

theorem crossingSign_eq (x : Fin D.numCrossings ⊕ Fin D'.numCrossings) :
    D''.crossingSign (B.cross x) = Sum.elim D.crossingSign D'.crossingSign x := by
  classical
  have h := B.isPositive_iff x
  unfold DrawnDiagram.crossingSign
  rcases x with c | c <;> simp only [Sum.elim_inl, Sum.elim_inr] at h ⊢ <;>
    exact if_congr h rfl rfl

theorem stateDegree_joint (r : D.State) (r' : D'.State) :
    D''.stateDegree (B.joint (r, r')) = D.stateDegree r + D'.stateDegree r' := by
  simp only [DrawnDiagram.stateDegree]
  rw [B.sum_cross]
  simp only [B.crossingSign_eq, B.joint_val, Sum.elim_inl, Sum.elim_inr]
  ring

theorem stateShift_joint (N : ℕ) (r : D.State) (r' : D'.State) :
    D''.stateShift N (B.joint (r, r')) = D.stateShift N r + D'.stateShift N r' := by
  have h : ∀ {E : DrawnDiagram}, E.IsUncoloured → ∀ c, E.baseShift N c = (N : ℤ) - 1 :=
    fun hE c => by
    simp [DrawnDiagram.baseShift, DrawnDiagram.leftColour, DrawnDiagram.rightColour, hE _]
  simp only [DrawnDiagram.stateShift]
  rw [B.sum_cross]
  simp only [B.crossingSign_eq, B.joint_val, h B.uncoloured, h B.uncolouredL, h B.uncolouredR,
    Sum.elim_inl, Sum.elim_inr]

/-! ### Webs -/

/-- The pieces of the whole are those of the two. -/
def pieceEquiv : D.Piece ⊕ D'.Piece ≃ D''.Piece :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr B.edge
    ((Equiv.sumProdDistrib _ _ _).symm.trans (Equiv.prodCongr B.cross (Equiv.refl _))))

theorem pieceTail_eq (x : D.Piece ⊕ D'.Piece) :
    D''.pieceTail (B.pieceEquiv x) = Sum.elim D.pieceTail D'.pieceTail x := by
  rcases x with (e | ⟨c, i⟩) | (e | ⟨c, i⟩)
  · exact B.tail_eq (.inl e)
  · exact B.node_eq (.inl c) _
  · exact B.tail_eq (.inr e)
  · exact B.node_eq (.inr c) _

theorem pieceHead_eq (x : D.Piece ⊕ D'.Piece) :
    D''.pieceHead (B.pieceEquiv x) = Sum.elim D.pieceHead D'.pieceHead x := by
  rcases x with (e | ⟨c, i⟩) | (e | ⟨c, i⟩)
  · exact B.head_eq (.inl e)
  · exact B.node_eq (.inl c) _
  · exact B.head_eq (.inr e)
  · exact B.node_eq (.inr c) _

theorem pieceThickness_eq (r : D.State) (r' : D'.State) (x : D.Piece ⊕ D'.Piece) :
    D''.pieceThickness (B.joint (r, r')) (B.pieceEquiv x) =
      Sum.elim (D.pieceThickness r) (D'.pieceThickness r') x := by
  classical
  rcases x with (e | ⟨c, i⟩) | (e | ⟨c, i⟩)
  · have h := B.isPlain_iff (.inl e)
    show (if D''.IsPlain (B.edge (.inl e)) then _ else 0) = if D.IsPlain e then _ else 0
    simp only [Sum.elim_inl] at h
    simp [h, B.uncoloured _, B.uncolouredL _]
  · show ladderLabel (D''.leftColour (B.cross (.inl c))) (D''.rightColour (B.cross (.inl c)))
        (D''.rung _ (B.cross (.inl c))) i = ladderLabel _ _ (D.rung r c) i
    simp [DrawnDiagram.rung, DrawnDiagram.leftColour, DrawnDiagram.rightColour, B.uncoloured _,
      B.uncolouredL _, B.joint_val r r' (.inl c)]
  · have h := B.isPlain_iff (.inr e)
    show (if D''.IsPlain (B.edge (.inr e)) then _ else 0) = if D'.IsPlain e then _ else 0
    simp only [Sum.elim_inr] at h
    simp [h, B.uncoloured _, B.uncolouredR _]
  · show ladderLabel (D''.leftColour (B.cross (.inr c))) (D''.rightColour (B.cross (.inr c)))
        (D''.rung _ (B.cross (.inr c))) i = ladderLabel _ _ (D'.rung r' c) i
    simp [DrawnDiagram.rung, DrawnDiagram.leftColour, DrawnDiagram.rightColour, B.uncoloured _,
      B.uncolouredR _, B.joint_val r r' (.inr c)]

/-- The points of the pieces of a diagram over a half plane lie over it. -/
theorem piece_half {E : DrawnDiagram} {σ : ℝ}
    (h : ∀ e, 0 < σ * (E.tail e).1 ∧ 0 < σ * (E.head e).1) (x : E.Piece) :
    0 < σ * (E.pieceTail x).1 ∧ 0 < σ * (E.pieceHead x).1 := by
  have hn : ∀ c k, 0 < σ * (E.node c k).1 := fun c k => by
    refine convexHull_min ?_ (convex_halfSpace_gt
      (σ • LinearMap.fst ℝ ℝ ℝ).isLinear 0) (E.node_mem_hull c k)
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨(h _).1, (h _).2, (h _).1, (h _).2⟩
  rcases x with e | ⟨c, i⟩
  exacts [h e, ⟨hn c _, hn c _⟩]

/-- **The web of a joint state is the union of the two webs.** -/
noncomputable def webUnion (r : D.State) (r' : D'.State) :
    WebUnion (D.resolution r) (D'.resolution r') (D''.resolution (B.joint (r, r'))) where
  edge := (((presentEquiv D r).sumCongr (presentEquiv D' r')).trans
    ((Equiv.subtypeSum (p := fun x =>
        Sum.elim (D.pieceThickness r) (D'.pieceThickness r') x ≠ 0)).symm.trans
      (B.pieceEquiv.subtypeEquiv fun x => by rw [B.pieceThickness_eq]))).trans
    (presentEquiv D'' (B.joint (r, r'))).symm
  tail_eq x := by
    rcases x with i | i <;>
      (refine (congrArg (D''.pieceTail) (pieceAt_symm _)).trans ?_; exact B.pieceTail_eq _)
  head_eq x := by
    rcases x with i | i <;>
      (refine (congrArg (D''.pieceHead) (pieceAt_symm _)).trans ?_; exact B.pieceHead_eq _)
  thickness_eq x := by
    rcases x with i | i <;>
      (refine (congrArg (D''.pieceThickness _) (pieceAt_symm _)).trans ?_
       exact B.pieceThickness_eq r r' _)
  left i := by
    have h := piece_half (σ := -1)
      (fun e => ⟨by linarith [(B.left e).1], by linarith [(B.left e).2]⟩)
      (D.pieceAt r i)
    exact ⟨show (D.pieceTail _).1 < 0 by linarith [h.1],
      show (D.pieceHead _).1 < 0 by linarith [h.2]⟩
  right i := by
    have h := piece_half (σ := 1)
      (fun e => ⟨by linarith [(B.right e).1], by linarith [(B.right e).2]⟩)
      (D'.pieceAt r' i)
    exact ⟨show 0 < (D'.pieceTail _).1 by linarith [h.1],
      show 0 < (D'.pieceHead _).1 by linarith [h.2]⟩

/-! ### Steps -/

theorem isStepAt_left (c : Fin D.numCrossings) (r u : D.State) (r' u' : D'.State) :
    D''.IsStepAt (B.cross (.inl c)) (B.joint (r, r')) (B.joint (u, u')) ↔
      D.IsStepAt c r u ∧ u' = r' := by
  have hp := B.isPositive_iff (.inl c)
  simp only [Sum.elim_inl] at hp
  classical
  unfold DrawnDiagram.IsStepAt
  simp only [B.joint_val, Sum.elim_inl]
  constructor
  · rintro ⟨h, hc⟩
    refine ⟨⟨fun d hd => Fin.ext ?_, Eq.mp (if_congr hp rfl rfl) hc⟩, funext fun b => Fin.ext ?_⟩
    · simpa [B.joint_val] using congrArg Fin.val (h (B.cross (.inl d)) (by simp [hd]))
    · simpa [B.joint_val] using congrArg Fin.val (h (B.cross (.inr b)) (by simp))
  · rintro ⟨⟨h, hc⟩, rfl⟩
    refine ⟨fun d hd => Fin.ext ?_, Eq.mpr (if_congr hp rfl rfl) hc⟩
    obtain ⟨a | b, rfl⟩ := B.cross.surjective d
    · simp only [B.joint_val, Sum.elim_inl]
      rw [h a fun e => hd (by rw [e])]
    · simp [B.joint_val]

theorem isStepAt_right (c : Fin D'.numCrossings) (r u : D.State) (r' u' : D'.State) :
    D''.IsStepAt (B.cross (.inr c)) (B.joint (r, r')) (B.joint (u, u')) ↔
      u = r ∧ D'.IsStepAt c r' u' := by
  have hp := B.isPositive_iff (.inr c)
  simp only [Sum.elim_inr] at hp
  classical
  unfold DrawnDiagram.IsStepAt
  simp only [B.joint_val, Sum.elim_inr]
  constructor
  · rintro ⟨h, hc⟩
    refine ⟨funext fun a => Fin.ext ?_, fun d hd => Fin.ext ?_, Eq.mp (if_congr hp rfl rfl) hc⟩
    · simpa [B.joint_val] using congrArg Fin.val (h (B.cross (.inl a)) (by simp))
    · simpa [B.joint_val] using congrArg Fin.val (h (B.cross (.inr d)) (by simp [hd]))
  · rintro ⟨rfl, h, hc⟩
    refine ⟨fun d hd => Fin.ext ?_, Eq.mpr (if_congr hp rfl rfl) hc⟩
    obtain ⟨a | b, rfl⟩ := B.cross.surjective d
    · simp [B.joint_val]
    · simp only [B.joint_val, Sum.elim_inr]
      rw [h b fun e => hd (by rw [e])]

theorem stepSign_left (c : Fin D.numCrossings) (r : D.State) (r' : D'.State) :
    D''.stepSign (B.cross (.inl c)) (B.joint (r, r')) = D.stepSign c r := by
  classical
  unfold DrawnDiagram.stepSign
  rw [Finset.sum_filter, Finset.sum_filter, B.sum_cross]
  simp only [B.joint_val, Sum.elim_inl, Sum.elim_inr, Fin.lt_def, B.cross_val, joinedNumber]
  congr 2
  refine add_eq_left.2 (Finset.sum_eq_zero fun b _ => if_neg ?_)
  omega

theorem stepSign_right (c : Fin D'.numCrossings) (r : D.State) (r' : D'.State) :
    D''.stepSign (B.cross (.inr c)) (B.joint (r, r')) =
      ((D.stateDegree r).negOnePow : ℤ) * D'.stepSign c r' := by
  classical
  unfold DrawnDiagram.stepSign DrawnDiagram.stateDegree
  rw [Finset.sum_filter, Finset.sum_filter, B.sum_cross]
  simp only [B.joint_val, Sum.elim_inl, Sum.elim_inr, Fin.lt_def, B.cross_val, joinedNumber]
  have e : ∀ a : Fin D.numCrossings, (a : ℕ) < D.numCrossings + c := fun a => by omega
  simp only [e, if_true, add_lt_add_iff_left, Int.negOnePow_add, Units.val_mul]
  congr 2
  rw [Int.negOnePow_eq_iff, sub_neg_eq_add, ← Finset.sum_add_distrib]
  refine Finset.even_sum _ fun a _ => ?_
  unfold DrawnDiagram.crossingSign
  split
  · exact ⟨(r a : ℕ), by ring⟩
  · exact ⟨0, by ring⟩

end Beside

end FurtherProofs.SplitProduct
