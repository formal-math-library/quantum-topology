import Canon.Lemmas.BarNatan.TangleAct
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CutDiagram.Join
import Canon.Published3.LongKnot.Join

/-!
# Knot diagrams cut open, and long knot diagrams

A knot diagram cut open at one place is a long knot diagram.  One record, `Canon.CutDiagram`, pairs
the slots of the crossings and the two ends, the slots `1` and `3` of a crossing being those of its
upper strand.  The other, `Published3.LongKnotDiagram`, is a virtual tangle diagram with two ends
and one strand, and says at each crossing which strand is above.

## Main results

* `Published3.Links.CutDiagram.longKnotEquiv`: the cut diagrams are the long knot diagrams in which
  the darts `1` and `3` of each crossing are those of the upper strand.
* `Published3.Links.CutDiagram.exists_isIso`: every long knot diagram has a record of this kind.
* `Published3.Links.CutDiagram.isIso_join`: joining cut diagrams in a row is the sum of long knot
  diagrams.
-/

namespace Published3.Links.CutDiagram

open BarNatan VirtualTangleDiagram

/-- The slots of `n` crossings and two ends, as ends of the arcs of a tangle diagram. -/
def pointEquiv (n : ℕ) : (Fin n × Fin 4) ⊕ Fin 2 ≃ ArcEnd (Fin n) (fun _ => 4) 2 :=
  (Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaEquivProd _ _).symm)

/-- The arcs of a diagram with `n` crossings, two ends and no circle apart from the crossings. -/
def arcs {n : ℕ} (f : (Fin n × Fin 4) ⊕ Fin 2 → (Fin n × Fin 4) ⊕ Fin 2) (hf : ∀ x, f (f x) = x)
    (hne : ∀ x, f x ≠ x) : ArcDiagram (Fin n) (fun _ => 4) 2 where
  pair x := pointEquiv n (f ((pointEquiv n).symm x))
  pair_pair x := by simp [hf]
  pair_ne x h := hne _ ((pointEquiv n).injective (h.trans ((pointEquiv n).apply_symm_apply x).symm))
  loops := 0

/-- The tangle diagram of a cut diagram. -/
def toTangle (K : Canon.CutDiagram) : VirtualTangleDiagram 2 where
  numCrossings := K.numCrossings
  arcs := arcs K.edge K.edge_edge K.edge_ne
  oddOver _ := true

/-- Going straight on at a crossing and along the next arc, in the two records. -/
theorem straightOn_pointEquiv (K : Canon.CutDiagram) (x) :
    (toTangle K).straightOn (pointEquiv _ x) = pointEquiv _ (K.edge (K.straight x)) := by
  rcases x with x | e <;> rfl

/-- Going straight on from any point of a cut diagram leads to an end. -/
theorem exists_iterate_eq_inr (K : Canon.CutDiagram) (x) :
    ∃ n q, (fun y => K.edge (K.straight y))^[n] x = Sum.inr q := by
  rcases K.tour_cases x with ⟨t, ht, rfl⟩ | rfl | ⟨t, -, rfl⟩
  · refine ⟨K.tourLength - t, 0, ?_⟩
    rw [Canon.CutDiagram.tour, ← Function.iterate_add_apply, Nat.sub_add_cancel ht]
    exact K.tour_tourLength
  · exact ⟨0, 1, rfl⟩
  · induction t with
    | zero => exact ⟨1, 1, by simp [K.straight_straight, Canon.CutDiagram.tour, K.edge_edge]⟩
    | succ t ih =>
      obtain ⟨n, q, h⟩ := ih
      refine ⟨n + 1, q, ?_⟩
      rw [Function.iterate_succ_apply, K.straight_straight, K.tour_succ, K.edge_edge, h]

/-- The long knot diagram of a cut diagram. -/
def toLongKnot (K : Canon.CutDiagram) : LongKnotDiagram where
  toVirtualTangleDiagram := toTangle K
  skeleton_loops := by
    refine (skeleton_loops_eq_zero_iff _).2 ⟨rfl, fun x => ?_⟩
    obtain ⟨x, rfl⟩ := (pointEquiv _).surjective x
    obtain ⟨n, q, h⟩ := exists_iterate_eq_inr K x
    refine ⟨n, q, ?_⟩
    have := (Function.Semiconj.iterate_right (f := pointEquiv _)
      (fun x => (straightOn_pointEquiv K x).symm) n x).symm
    exact this.trans (congrArg (pointEquiv _) h)

/-- The arcs of a long knot diagram, as an involution of the slots and the two ends. -/
def edge (K : LongKnotDiagram) : Equiv.Perm ((Fin K.numCrossings × Fin 4) ⊕ Fin 2) :=
  (pointEquiv _).symm.permCongr K.arcs.pairPerm

/-- The involution `edge K` joins the two ends of each arc. -/
theorem pointEquiv_edge (K : LongKnotDiagram) (x) :
    pointEquiv _ (edge K x) = K.arcs.pair (pointEquiv _ x) :=
  (pointEquiv _).apply_symm_apply _

/-- The cut diagram with the arcs of a long knot diagram, whose crossings are read as if the darts
`1` and `3` were those of the upper strand. -/
def ofLongKnot (K : LongKnotDiagram) : Canon.CutDiagram where
  numCrossings := K.numCrossings
  edge := edge K
  edge_edge x := (pointEquiv _).injective (by
    rw [pointEquiv_edge, pointEquiv_edge, K.arcs.pair_pair])
  edge_ne x h := K.arcs.pair_ne (pointEquiv _ x) (by rw [← pointEquiv_edge, h])
  connected x := by
    obtain ⟨-, h⟩ := (skeleton_loops_eq_zero_iff _).1 K.skeleton_loops
    obtain ⟨n, q, hn⟩ := h (pointEquiv _ x)
    have key : ∀ n x, K.straightOn^[n] (pointEquiv _ x) = Sum.inl q →
        Canon.generatedSetoid (edge K)
          (Sum.map (fun y : Fin K.numCrossings × Fin 4 => (y.1, y.2 + 2)) id) (.inr q) x := by
      intro n
      induction n with
      | zero =>
        intro x hx
        rw [show x = .inr q from (pointEquiv _).injective hx]
      | succ n ih =>
        intro x hx
        have h1 : K.straightOn (pointEquiv _ x) =
            pointEquiv _ (edge K (Sum.map (fun y => (y.1, y.2 + 2)) id x)) := by
          rw [pointEquiv_edge]
          rcases x with x | e <;> rfl
        rw [Function.iterate_succ_apply, h1] at hx
        exact .trans _ _ _ (ih _ hx)
          (.symm _ _ (.trans _ _ _ (.rel _ _ (.inr rfl)) (.rel _ _ (.inl rfl))))
    match q with
    | 0 => exact .inl (key n x hn)
    | 1 => exact .inr (key n x hn)

/-- **Cut diagrams are the long knot diagrams** in which the darts `1` and `3` of each crossing are
those of the upper strand. -/
def longKnotEquiv : Canon.CutDiagram ≃ {K : LongKnotDiagram // ∀ c, K.oddOver c = true} where
  toFun K := ⟨toLongKnot K, fun _ => rfl⟩
  invFun K := ofLongKnot K.1
  left_inv K := by
    have h : edge (toLongKnot K) = K.edge := Equiv.ext fun x => (pointEquiv _).injective (by
      rw [pointEquiv_edge]
      exact congrArg (fun y => pointEquiv _ (K.edge y)) ((pointEquiv _).symm_apply_apply x))
    obtain ⟨n, f, hf, hne, hc⟩ := K
    exact (Canon.CutDiagram.mk.injEq ..).mpr ⟨rfl, heq_of_eq h⟩
  right_inv := by
    rintro ⟨⟨⟨n, A, o⟩, hK⟩, ho⟩
    obtain rfl : o = fun _ => true := funext ho
    have h : (toLongKnot (ofLongKnot ⟨⟨n, A, fun _ => true⟩, hK⟩)).arcs = A :=
      ArcDiagram.ext (fun x => (pointEquiv_edge ⟨⟨n, A, fun _ => true⟩, hK⟩ _).trans
        (congrArg A.pair ((pointEquiv _).apply_symm_apply x)))
        ((skeleton_loops_eq_zero_iff _).1 hK).1.symm
    exact Subtype.ext ((LongKnotDiagram.mk.injEq ..).mpr
      ((VirtualTangleDiagram.mk.injEq ..).mpr ⟨rfl, heq_of_eq h, HEq.rfl⟩))

/-- Turning the numbering of the darts at the crossings of a diagram does not change where one comes
to by going straight on. -/
theorem straightOn_relabel {D D' : VirtualTangleDiagram 2}
    (e : Fin D.numCrossings ≃ Fin D'.numCrossings) (r : Fin D.numCrossings → Fin 4)
    (h : ∀ x, D'.arcs.pair (TangleDiagram.relabel e r x) =
      TangleDiagram.relabel e r (D.arcs.pair x)) (x) :
    D'.straightOn (TangleDiagram.relabel e r x) = TangleDiagram.relabel e r (D.straightOn x) := by
  refine Eq.trans (congrArg D'.arcs.pair ?_) (h _)
  rcases x with q | ⟨c, p⟩
  · rfl
  · exact congrArg (fun p' => (Sum.inr ⟨e c, p'⟩ : ArcEnd (Fin D'.numCrossings) (fun _ => 4) 2))
      (add_right_comm p (r c) 2)

/-- **Every long knot diagram is the diagram of a cut diagram**: one turns each crossing whose upper
strand passes through the darts `0` and `2` by a right angle. -/
theorem exists_isIso (K : LongKnotDiagram) :
    ∃ D : Canon.CutDiagram, K.IsIso (toLongKnot D).toVirtualTangleDiagram := by
  let r : Fin K.numCrossings → Fin 4 := fun c => if K.oddOver c then 0 else 1
  let φ := TangleDiagram.relabelEquiv (k := 2) (Equiv.refl _) r
  let T : VirtualTangleDiagram 2 :=
    { numCrossings := K.numCrossings
      arcs :=
        { pair := fun x => φ (K.arcs.pair (φ.symm x))
          pair_pair := fun x => by simp [K.arcs.pair_pair]
          pair_ne := fun x h => K.arcs.pair_ne _ ((Equiv.eq_symm_apply φ).2 h)
          loops := K.arcs.loops }
      oddOver := fun _ => true }
  have hφ (x) : T.arcs.pair (φ x) = φ (K.arcs.pair x) :=
    congrArg (fun y => φ (K.arcs.pair y)) (φ.symm_apply_apply x)
  obtain ⟨h0, h1⟩ := (skeleton_loops_eq_zero_iff _).1 K.skeleton_loops
  have hT : T.skeleton.loops = 0 := (skeleton_loops_eq_zero_iff _).2 ⟨h0, fun y => by
    obtain ⟨x, rfl⟩ := φ.surjective y
    obtain ⟨n, q, hn⟩ := h1 x
    have h2 := Function.Semiconj.iterate_right (f := φ)
      (fun x => (straightOn_relabel (D' := T) _ r hφ x).symm) n x
    exact ⟨n, q, h2.symm.trans (congrArg φ hn)⟩⟩
  refine ⟨longKnotEquiv.symm ⟨⟨T, hT⟩, fun _ => rfl⟩, ?_⟩
  rw [show toLongKnot (longKnotEquiv.symm ⟨⟨T, hT⟩, fun _ => rfl⟩) = ⟨T, hT⟩ from
    congrArg Subtype.val (longKnotEquiv.apply_symm_apply _)]
  exact ⟨rfl, Equiv.refl _, r, hφ, fun c => by cases h : K.oddOver c <;> simp [r, T, h]⟩

/-! ### Joining in a row -/

section Join

open Canon.CutDiagram Sum

variable (K₁ K₂ : Canon.CutDiagram)

/-- The diagrams of the two cut diagrams that are joined. -/
abbrev summand (i : Fin 2) : VirtualTangleDiagram 2 :=
  (![toLongKnot K₁, toLongKnot K₂] i).toVirtualTangleDiagram

/-- The crossings of the joined diagram are those of the two diagrams. -/
def crossingEquiv :
    (Σ i, Fin (summand K₁ K₂ i).numCrossings) ≃ Fin (K₁.numCrossings + K₂.numCrossings) where
  toFun
    | ⟨0, c⟩ => finSumFinEquiv (inl c)
    | ⟨1, c⟩ => finSumFinEquiv (inr c)
  invFun c := (finSumFinEquiv.symm c).elim (fun c => ⟨0, c⟩) fun c => ⟨1, c⟩
  left_inv := by
    rintro ⟨i, c⟩
    match i with
    | 0 => exact congrArg _ (finSumFinEquiv.symm_apply_apply (inl c))
    | 1 => exact congrArg _ (finSumFinEquiv.symm_apply_apply (inr c))
  right_inv c := by
    obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective c <;>
      simp only [Equiv.symm_apply_apply] <;> rfl

/-- The points of the two diagrams and of the wires between them. -/
abbrev RowPoint : Type :=
  ArcDiagram.SubstEnd (Fin 2) (fun _ => 2) 2 (fun i => Fin (summand K₁ K₂ i).numCrossings)
    fun _ _ => 4

/-- The points of the joined diagram among those of the two diagrams and of the wires. -/
def incl (z : (Fin (K₁.numCrossings + K₂.numCrossings) × Fin 4) ⊕ Fin 2) : RowPoint K₁ K₂ :=
  ArcDiagram.substIncl (ArcDiagram.reindexEndSymm (ks := fun _ => 4) (crossingEquiv K₁ K₂)
    (pointEquiv _ z))

/-- The points of the first diagram. -/
def leftIncl (x : (Fin K₁.numCrossings × Fin 4) ⊕ Fin 2) : RowPoint K₁ K₂ :=
  inr ⟨0, pointEquiv _ x⟩

/-- The points of the second diagram. -/
def rightIncl (x : (Fin K₂.numCrossings × Fin 4) ⊕ Fin 2) : RowPoint K₁ K₂ :=
  inr ⟨1, pointEquiv _ x⟩

/-- The arcs of the two diagrams and the wires. -/
abbrev rowArc : RowPoint K₁ K₂ → RowPoint K₁ K₂ :=
  ArcDiagram.substArc LongKnotDiagram.inARow fun i => (summand K₁ K₂ i).arcs

variable {K₁ K₂}

/-- The arcs of the first diagram. -/
theorem rowArc_leftIncl (x) : rowArc K₁ K₂ (leftIncl K₁ K₂ x) = leftIncl K₁ K₂ (K₁.edge x) :=
  congrArg (fun y => (inr ⟨0, pointEquiv _ (K₁.edge y)⟩ : RowPoint K₁ K₂))
    ((pointEquiv _).symm_apply_apply x)

/-- The arcs of the second diagram. -/
theorem rowArc_rightIncl (x) : rowArc K₁ K₂ (rightIncl K₁ K₂ x) = rightIncl K₁ K₂ (K₂.edge x) :=
  congrArg (fun y => (inr ⟨1, pointEquiv _ (K₂.edge y)⟩ : RowPoint K₁ K₂))
    ((pointEquiv _).symm_apply_apply x)

/-- The slots of the first diagram in the joined one. -/
theorem incl_rawLeft (x : Fin K₁.numCrossings × Fin 4) :
    incl K₁ K₂ (rawLeft K₁ K₂ (inl x)) = leftIncl K₁ K₂ (inl x) := by
  have h := (crossingEquiv K₁ K₂).symm_apply_apply ⟨0, x.1⟩
  exact congrArg (fun c : Σ i, Fin (summand K₁ K₂ i).numCrossings =>
    (inr ⟨c.1, inr ⟨c.2, x.2⟩⟩ : RowPoint K₁ K₂)) h

/-- The slots of the second diagram in the joined one. -/
theorem incl_rawRight (x : Fin K₂.numCrossings × Fin 4) :
    incl K₁ K₂ (rawRight K₁ K₂ (inl x)) = rightIncl K₁ K₂ (inl x) := by
  have h := (crossingEquiv K₁ K₂).symm_apply_apply ⟨1, x.1⟩
  exact congrArg (fun c : Σ i, Fin (summand K₁ K₂ i).numCrossings =>
    (inr ⟨c.1, inr ⟨c.2, x.2⟩⟩ : RowPoint K₁ K₂)) h

variable (K₁ K₂) in
/-- One step along a strand of the two diagrams in a row. -/
abbrev rowStep : RowPoint K₁ K₂ → RowPoint K₁ K₂ := throughStep (rowArc K₁ K₂) ArcDiagram.substSeam

/-- A strand that comes to a slot or to the first end of the first diagram stops there. -/
theorem exists_iterate_rawLeft {x} (hx : x ≠ inr 1) :
    ∃ m, (rowStep K₁ K₂)^[m] (leftIncl K₁ K₂ x) = incl K₁ K₂ (rawLeft K₁ K₂ x) := by
  rcases eq_inr_of_ne hx with ⟨x, rfl⟩ | rfl
  · exact ⟨0, (incl_rawLeft x).symm⟩
  · exact ⟨1, rfl⟩

/-- A strand that comes to a slot or to the second end of the second diagram stops there. -/
theorem exists_iterate_rawRight {x} (hx : x ≠ inr 0) :
    ∃ m, (rowStep K₁ K₂)^[m] (rightIncl K₁ K₂ x) = incl K₁ K₂ (rawRight K₁ K₂ x) := by
  rcases eq_inr_of_ne hx with ⟨x, rfl⟩ | rfl
  · exact ⟨0, (incl_rawRight x).symm⟩
  · exact ⟨1, rfl⟩

/-- Where a strand stops that comes to a point of the first diagram. -/
theorem exists_iterate_leftPoint (x) :
    ∃ m, (rowStep K₁ K₂)^[m] (leftIncl K₁ K₂ x) = incl K₁ K₂ (leftPoint K₁ K₂ x) := by
  unfold leftPoint
  split_ifs with h
  · subst h
    obtain ⟨m, hm⟩ := exists_iterate_rawRight (K₁ := K₁) (K₂.edge_ne (inr 0))
    refine ⟨m + 2, ?_⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← hm, ← rowArc_rightIncl]
    rfl
  · exact exists_iterate_rawLeft h

/-- Where a strand stops that comes to a point of the second diagram. -/
theorem exists_iterate_rightPoint (x) :
    ∃ m, (rowStep K₁ K₂)^[m] (rightIncl K₁ K₂ x) = incl K₁ K₂ (rightPoint K₁ K₂ x) := by
  unfold rightPoint
  split_ifs with h
  · subst h
    obtain ⟨m, hm⟩ := exists_iterate_rawLeft (K₂ := K₂) (K₁.edge_ne (inr 1))
    refine ⟨m + 2, ?_⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← hm, ← rowArc_leftIncl]
    rfl
  · exact exists_iterate_rawRight h

/-- The strand from a point of the joined diagram stops at the other end of its arc. -/
theorem exists_iterate_rowArc (z) :
    ∃ m, (rowStep K₁ K₂)^[m] (rowArc K₁ K₂ (incl K₁ K₂ z)) = incl K₁ K₂ (joinStep K₁ K₂ z) := by
  rcases z with ⟨c, s⟩ | e
  · obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective c
    · obtain ⟨m, hm⟩ := exists_iterate_leftPoint (K₂ := K₂) (K₁.edge (inl (c, s)))
      refine ⟨m, ?_⟩
      rw [← joinStep_rawLeft inl_ne_inr, ← rowArc_leftIncl, ← incl_rawLeft] at hm
      exact hm
    · obtain ⟨m, hm⟩ := exists_iterate_rightPoint (K₁ := K₁) (K₂.edge (inl (c, s)))
      refine ⟨m, ?_⟩
      rw [← joinStep_rawRight inl_ne_inr, ← rowArc_rightIncl, ← incl_rawRight] at hm
      exact hm
  · match e with
    | 0 =>
      obtain ⟨m, hm⟩ := exists_iterate_leftPoint (K₂ := K₂) (K₁.edge (inr 0))
      refine ⟨m + 1, ?_⟩
      rw [← rowArc_leftIncl] at hm
      exact hm
    | 1 =>
      obtain ⟨m, hm⟩ := exists_iterate_rightPoint (K₁ := K₁) (K₂.edge (inr 1))
      refine ⟨m + 1, ?_⟩
      rw [← rowArc_rightIncl] at hm
      exact hm

variable (K₁ K₂)

/-- The arcs of the joined diagram are those of the two diagrams wired together in a row. -/
theorem arcs_join : (toLongKnot (join K₁ K₂)).arcs =
    (LongKnotDiagram.inARow.subst fun i => (summand K₁ K₂ i).arcs).reindex
      (crossingEquiv K₁ K₂) := by
  refine ArcDiagram.ext (fun x => ?_) ?_
  · obtain ⟨z, rfl⟩ := (pointEquiv _).surjective x
    obtain ⟨m, hm⟩ := exists_iterate_rowArc z
    have h1 := through_eq_of_iterate (ArcDiagram.substArc_involutive _ _)
      ArcDiagram.substSeam_involutive (ArcDiagram.substSeam_substIncl _) m hm
      (ArcDiagram.substSeam_substIncl _)
    have h2 := (Function.LeftInverse.injective (ArcDiagram.substProj_substIncl (.inl 0)))
      ((ArcDiagram.substIncl_subst_pair _ _ _).trans h1)
    have h3 := congrArg (ArcDiagram.reindexEnd (crossingEquiv K₁ K₂)) h2
    rw [ArcDiagram.reindexEnd_reindexEndSymm] at h3
    refine Eq.trans ?_ h3.symm
    exact congrArg (fun z => pointEquiv _ (joinStep K₁ K₂ z)) ((pointEquiv _).symm_apply_apply z)
  · exact ((skeleton_loops_eq_zero_iff _).1
      ((toLongKnot K₁).join (toLongKnot K₂)).skeleton_loops).1.symm

/-- **Cut diagrams joined in a row** are records of the sum of the long knot diagrams. -/
theorem isIso_join : (toLongKnot (join K₁ K₂)).IsIso
    ((toLongKnot K₁).join (toLongKnot K₂)).toVirtualTangleDiagram := by
  have h : ∀ i c, (summand K₁ K₂ i).oddOver c = true := fun
    | 0, _ => rfl
    | 1, _ => rfl
  exact isIso_of_arcs_eq_reindex _ (crossingEquiv K₁ K₂) finSigmaFinEquiv (arcs_join K₁ K₂) rfl
    fun _ => h _ _

end Join

end Published3.Links.CutDiagram
