/-
The shaded faces of the upper polyhedron of an adequate diagram.
-/
import Canon.Diagram.UpperPolyhedron
import Canon.Lemmas.Diagram.Adequate
import Canon.Lemmas.Diagram.CheckerState
import Canon.Lemmas.Diagram.CutCrossing
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.BigonCount
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.PrimedSystem

/-!
# The shaded faces of the upper polyhedron of an adequate diagram

The undercrossing ends of a diagram with the walk round the white faces make a primed state system.
If the diagram is `A`-adequate, its clusters show that two different shaded faces meet at every
ideal vertex.

## Main results

* `FurtherTheory.isPrimed_of_reflTransGen`: the primed system of a diagram.
* `FurtherTheory.not_sameCycle_alongStrand`: the shaded faces at an ideal vertex are different.
-/

open Equiv Equiv.Perm CombinatorialMapB Diagram Relation
open SkeinStructure.Guts

namespace FurtherTheory

variable {P : PD}

/-- Two permutations have as many cycles together in either order. -/
theorem card_cycles_mul_comm {D : Type*} [Finite D] (f g : Perm D) :
    Nat.card (Quotient (SameCycle.setoid (f * g))) =
      Nat.card (Quotient (SameCycle.setoid (g * f))) := by
  classical
  have := Fintype.ofFinite D
  rw [← numOrbits_singleton, ← numOrbits_singleton, numOrbits_mul_comm]

/-- There are twice as many undercrossing ends as crossings. -/
theorem card_underEnd : Nat.card (UnderEnd P) = 2 * P.numCrossings := by
  have h₁ : Nat.card (UnderEnd P) = Nat.card {d // ¬P.isOver d = false} :=
    Nat.card_congr (P.rotPerm.subtypeEquiv fun d => by
      rw [show P.isOver (P.rotPerm d) = !P.isOver d from P.isOver_rot d.1 d.2]; simp)
  have h₂ : Nat.card P.Dart = Nat.card (UnderEnd P) + Nat.card {d // ¬P.isOver d = false} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl _).symm
  have h₃ := P.card_dart
  omega

/-- The all-`A` state circle along which a white face comes to the corner at an undercrossing
end. -/
def circleBefore (e : UnderEnd P) : P.Circle fun _ => false :=
  P.dartCircle (fun _ => false) (throughCrossing P e).1

/-- Passing along the other side of a state circle. -/
theorem dartCircle_throughCrossing_nextCorner (d : P.Dart) :
    P.dartCircle (fun _ => false) ((ofSubtype (throughCrossing P) * P.nextCorner) d) =
      P.dartCircle (fun _ => false) d := by
  show P.dartCircle _ ((ofSubtype (throughCrossing P) * P.rotPerm) (P.edge d)) = _
  rw [ofSubtype_throughCrossing_rotPerm, P.dartCircle_smooth, P.dartCircle_edge]

/-- The white face leaves a corner and comes to the next one along one circle. -/
theorem circleBefore_regionWalk (e : UnderEnd P) :
    circleBefore (regionWalk P e) = P.dartCircle (fun _ => false) e.1 := by
  have h := firstReturn_mul (p := fun d => P.isOver d = false) (t := ofSubtype (throughCrossing P))
    (fun d hd => ofSubtype_apply_of_not_mem _ hd) P.nextCorner
  rw [subtypePerm_ofSubtype] at h
  obtain ⟨j, hj, -⟩ := exists_firstReturn_eq (p := fun d => P.isOver d = false)
    (ofSubtype (throughCrossing P) * P.nextCorner) e
  rw [h] at hj
  rw [circleBefore, show throughCrossing P (regionWalk P e) = (throughCrossing P *
    firstReturn P.nextCorner fun d => P.isOver d = false) e from rfl, hj]
  generalize j + 1 = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', dartCircle_throughCrossing_nextCorner, ih]

/-- There are two undercrossing ends at a crossing. -/
theorem eq_or_eq_throughCrossing {e f : UnderEnd P} (h : f.1.1 = e.1.1) :
    f = e ∨ f = throughCrossing P e := by
  obtain ⟨⟨c, i⟩, hi⟩ := e
  obtain ⟨⟨c', k⟩, hk⟩ := f
  obtain rfl : c' = c := h
  have h' := hk.trans hi.symm
  rw [P.isOver_eq, P.isOver_eq] at h'
  have key : ∀ (b : Bool) (i k : ZMod 4), (decide (k = 1 ∨ k = 3) == b) =
      (decide (i = 1 ∨ i = 3) == b) → k = i ∨ k = i + 2 := by decide
  exact (key _ i k h').imp (fun h => Subtype.ext (congrArg (Prod.mk c') h)) fun h =>
    Subtype.ext (congrArg (Prod.mk c') h)

/-- An overcrossing end comes after an undercrossing end. -/
theorem exists_rot_eq {d : P.Dart} (hd : ¬P.isOver d = false) :
    ∃ e : UnderEnd P, P.rot e.1 = d := by
  obtain ⟨b, rfl⟩ := P.rotPerm.surjective d
  have h : P.isOver (P.rotPerm b) = !P.isOver b := P.isOver_rot b.1 b.2
  exact ⟨⟨b, by simpa [h] using hd⟩, rfl⟩

/-- The all-`A` state joins an undercrossing end to the next end. -/
theorem dartCircle_rot (e : UnderEnd P) :
    P.dartCircle (fun _ => false) (P.rot e.1) = P.dartCircle (fun _ => false) e.1 := by
  rw [← P.dartCircle_smooth _ e.1]
  exact congrArg _ (if_pos e.2).symm

/-- At the crossing of an end, there is an undercrossing end on the circle of the end. -/
theorem exists_underEnd (d : P.Dart) : ∃ e : UnderEnd P, e.1.1 = d.1 ∧
    P.dartCircle (fun _ => false) e.1 = P.dartCircle (fun _ => false) d := by
  by_cases h : P.isOver d = false
  · exact ⟨⟨d, h⟩, rfl, rfl⟩
  · obtain ⟨e, rfl⟩ := exists_rot_eq h
    exact ⟨e, rfl, (dartCircle_rot e).symm⟩

/-- Circles and balls below the plane join what the diagram joins. -/
theorem card_circleBefore_sup_le :
    Nat.card (Quotient (Setoid.ker (circleBefore (P := P)) ⊔
      pieces (regionWalk P) (throughCrossing P))) ≤
        Nat.card (Quotient (SameCycle.setoid P.rotPerm ⊔ SameCycle.setoid P.edgePerm)) := by
  set T := Setoid.ker (circleBefore (P := P)) ⊔ pieces (regionWalk P) (throughCrossing P)
  have hthrough (e : UnderEnd P) : T e (throughCrossing P e) :=
    (le_sup_right.trans le_sup_right : SameCycle.setoid (throughCrossing P) ≤ T) ⟨1, by simp⟩
  have hcircle (e f : UnderEnd P) (h : P.dartCircle (fun _ => false) e.1 =
      P.dartCircle (fun _ => false) f.1) : T e f := by
    refine T.trans' (hthrough e) (T.trans' ((le_sup_left : Setoid.ker _ ≤ T) ?_)
      (T.symm' (hthrough f)))
    rw [Setoid.ker_def, circleBefore, circleBefore, throughCrossing_throughCrossing,
      throughCrossing_throughCrossing, h]
  choose g hg hg' using exists_underEnd (P := P)
  have hone (e f : UnderEnd P) (h : e.1.1 = f.1.1) : T e f := by
    rcases eq_or_eq_throughCrossing h with rfl | rfl
    exacts [T.refl' _, T.symm' (hthrough f)]
  refine Nat.card_le_card_of_surjective (Quotient.lift (fun d => Quotient.mk T (g d)) fun d d' h =>
    ?_) fun q => ?_
  · have hle : SameCycle.setoid P.rotPerm ⊔ SameCycle.setoid P.edgePerm ≤
        Setoid.ker fun d => Quotient.mk T (g d) :=
      sup_le (sameCycle_setoid_le_of_step _ _ fun d => Quotient.sound (hone _ _ ((hg d).trans
        (hg (P.rotPerm d)).symm))) (sameCycle_setoid_le_of_step _ _ fun d => Quotient.sound
          (hcircle _ _ ((hg' d).trans ((P.dartCircle_edge _ d).symm.trans (hg' _).symm))))
    exact hle h
  · induction q using Quotient.inductionOn with
    | _ e => exact ⟨Quotient.mk _ e.1, Quotient.sound (hcircle _ _ (hg' e.1))⟩

/-- **The undercrossing ends of a diagram with its regions make a primed system.** -/
theorem isPrimed_regionWalk :
    IsPrimed (regionWalk P) (regionWalk P) (throughCrossing P) circleBefore := by
  classical
  refine .base_of_euler (fun e => circleBefore_regionWalk _) ?_
  set t : Perm P.Dart := ofSubtype (throughCrossing P)
  have ht : ∀ d, P.isOver d ≠ false → t d = d := fun d hd => ofSubtype_apply_of_not_mem _ hd
  have hfr := firstReturn_mul ht P.nextCorner
  rw [subtypePerm_ofSubtype] at hfr
  -- regions and sides of circles without undercrossing ends are the same
  have h₁ : Nat.card (Quotient (SameCycle.setoid P.nextCorner)) +
        Nat.card (Quotient (SameCycle.setoid (throughCrossing P * regionWalk P))) =
      Nat.card (Quotient (SameCycle.setoid (t * P.nextCorner))) +
        Nat.card (Quotient (SameCycle.setoid (regionWalk P))) := by
    rw [Setoid.card_quotient_eq_add_card_not_range (SameCycle.setoid P.nextCorner)
        (SameCycle.setoid (regionWalk P)) Subtype.val (sameCycle_firstReturn P.nextCorner),
      Setoid.card_quotient_eq_add_card_not_range (SameCycle.setoid (t * P.nextCorner))
        (SameCycle.setoid (throughCrossing P * regionWalk P)) Subtype.val (by
          rw [regionWalk, ← hfr]
          exact sameCycle_firstReturn _), add_right_comm,
      add_right_comm _ _ (Nat.card (Quotient (SameCycle.setoid (regionWalk P)))),
      add_comm (Nat.card (Quotient (SameCycle.setoid (regionWalk P))))]
    exact congrArg (_ + ·) (card_cycles_avoiding_eq (f := P.nextCorner) (g := t * P.nextCorner)
      (p := fun d => P.isOver d = false) (fun x hx => ht _ hx) fun x => apply_mem_iff_of_fix ht _)
  -- two sides of a circle
  have h₄ := card_cycles_add_le (t * P.rotPerm) P.edgePerm
  have h₅ : Nat.card (Quotient (SameCycle.setoid (t * P.rotPerm) ⊔ SameCycle.setoid P.edgePerm)) ≤
      Nat.card (Quotient (Setoid.ker (circleBefore (P := P)))) := by
    set T := SameCycle.setoid (t * P.rotPerm) ⊔ SameCycle.setoid P.edgePerm
    have hT (d d' : P.Dart) (h : P.dartCircle (fun _ => false) d =
        P.dartCircle (fun _ => false) d') : T d d' := by
      refine Setoid.eqvGen_le (fun x y hxy => ?_) ((P.dartCircle_eq_iff_circleSetoid _ _ _).1 h)
      rcases hxy with rfl | rfl
      · exact (le_sup_right : SameCycle.setoid P.edgePerm ≤ T) ⟨1, rfl⟩
      · refine (le_sup_left : SameCycle.setoid (t * P.rotPerm) ≤ T) ⟨1, ?_⟩
        exact ofSubtype_throughCrossing_rotPerm P x
    refine Nat.card_le_card_of_surjective (Quotient.lift (fun e => Quotient.mk T
      (throughCrossing P e).1) fun e f h => Quotient.sound (hT _ _ h)) fun q => ?_
    induction q using Quotient.inductionOn with
    | _ d =>
      obtain ⟨e, -, he⟩ := exists_underEnd d
      refine ⟨Quotient.mk _ (throughCrossing P e), Quotient.sound (hT _ _ ?_)⟩
      rw [throughCrossing_throughCrossing, he]
  have h₆ := (isGenusZero_iff _ _).1 P.isGenusZero
  have h₇ := card_circleBefore_sup_le (P := P)
  have h₈ := two_mul_card_cycles_involution (throughCrossing_throughCrossing P)
  have h₉ := two_mul_card_cycles_involution (t := t * P.rotPerm) fun d => by
    rw [ofSubtype_throughCrossing_rotPerm, ofSubtype_throughCrossing_rotPerm]
    exact P.smooth_involutive _ d
  rw [P.card_cycles_rotPerm] at h₆
  rw [P.card_cycles_edgePerm] at h₄ h₆
  rw [card_underEnd] at h₈ ⊢
  rw [P.card_dart] at h₄ h₆ h₉
  rw [mul_assoc] at h₄
  rw [card_cycles_mul_comm (regionWalk P)]
  change _ + _ + Nat.card (Quotient (SameCycle.setoid P.nextCorner)) = _ at h₆
  change _ + _ + Nat.card (Quotient (SameCycle.setoid (t * P.nextCorner))) ≤ _ at h₄
  omega

/-- The undercrossing ends still make a primed system after cuts along non-prime arcs. -/
theorem isPrimed_of_reflTransGen {w : Perm (UnderEnd P)}
    (h : ReflTransGen (IsArcCut P) (regionWalk P) w) :
    IsPrimed (regionWalk P) w (throughCrossing P) circleBefore := by
  classical
  induction h with
  | refl => exact isPrimed_regionWalk
  | tail _ h ih =>
    obtain ⟨e, f, hne, hef, hc, rfl⟩ := h
    rw [mul_swap_eq_swap_mul]
    refine (ih.swap (Equiv.injective _ |>.ne hne) ?_ ?_).1
    · exact sameCycle_apply_right.2 (sameCycle_apply_left.2 hef)
    · rw [ih.lo_next, ih.lo_next, circleBefore_regionWalk, circleBefore_regionWalk, hc]

/-- After the cuts a white face still leaves a corner and comes to the next one along one circle. -/
theorem circleBefore_apply {w : Perm (UnderEnd P)}
    (h : ReflTransGen (IsArcCut P) (regionWalk P) w) (e : UnderEnd P) :
    circleBefore (w e) = P.dartCircle (fun _ => false) e.1 := by
  rw [(isPrimed_of_reflTransGen h).lo_next, circleBefore_regionWalk]

/-- An end of the diagram is at a region, which lies before it, and at an all-`A` state circle. -/
def nodeAt (d : P.Dart) : Quotient (SameCycle.setoid P.nextCorner) × P.Circle fun _ => false :=
  (Quotient.mk _ d, P.dartCircle (fun _ => false) d)

/-- The corner at an undercrossing end, with the circle that comes to it. -/
def cornerNode (e : UnderEnd P) :
    Quotient (SameCycle.setoid P.nextCorner) × P.Circle fun _ => false :=
  (Quotient.mk _ e.1, circleBefore e)

/-- The regions beside a diagram and its all-`A` state circles are the nodes of the upper ball. -/
theorem exists_isUpperNodes (hA : P.IsAAdequate) : ∃ nodeSide, IsUpperNodes (regionWalk P)
    (throughCrossing P) circleBefore cornerNode (fun e => nodeAt (P.edge e.1)) Prod.snd
      nodeSide := by
  obtain ⟨χ, h₁, h₂⟩ := P.isPlanar.exists_checkerboard
  have hχ {d d' : P.Dart} (h : P.nextCorner.SameCycle d d') : χ d = χ d' :=
    SameCycle.rel_of_forall_rel_apply (Setoid.ker χ).iseqv (fun d => (h₁ d).symm) h
  refine ⟨fun x => Quotient.lift χ (fun _ _ h => hχ h) x.1, ⟨fun a b => ?_, fun _ => rfl,
    fun a => ?_, fun a b _ h => ?_, fun a => ?_, fun a => ?_⟩⟩
  · rw [regionWalk, sameCycle_firstReturn]
    exact Prod.mk_inj.trans (and_congr_left' Quotient.eq)
  · rw [circleBefore_regionWalk]
    exact P.dartCircle_edge _ _
  · have hle : pieces (regionWalk P) (throughCrossing P) ≤
        Setoid.ker fun e : UnderEnd P => χ e.1 :=
      sup_le (fun _ _ h => hχ ((sameCycle_firstReturn _ _ _).1 h))
        (sameCycle_setoid_le_of_step _ _ fun e => (P.checkerboard_opp h₁ h₂ e.1).symm)
    exact hle h
  · refine (h₂ a.1).trans (congrArg (!·) (hχ ((sameCycle_firstReturn _ _ _).1 ?_)))
    exact sameCycle_apply_right.2 .rfl
  · rw [circleBefore_regionWalk]
    have h := P.isAAdequate_iff_dartCircle_ne.1 hA a.1.1
    obtain ⟨e, he, he'⟩ := exists_underEnd (P := P) (a.1.1, 0)
    obtain ⟨f, hf, hf'⟩ := exists_underEnd (P := P) (a.1.1, 2)
    rw [← he', ← hf'] at h
    rcases eq_or_eq_throughCrossing he with rfl | rfl <;>
      rcases eq_or_eq_throughCrossing hf with rfl | rfl
    exacts [absurd rfl h, h, h.symm, absurd rfl h]

/-- The region and the circle at the far end of an arc. -/
theorem nodeAt_edge (d : P.Dart) :
    nodeAt (P.edge d) = (Quotient.mk _ (P.rot d), P.dartCircle (fun _ => false) d) := by
  refine Prod.ext (Quotient.sound ⟨1, ?_⟩) (P.dartCircle_edge _ d)
  exact congrArg P.rot (P.edge_edge d)

/-- The upper ball joins the nodes at the two ends of a strand. -/
theorem rel_alongStrand {r : Setoid (Quotient (SameCycle.setoid P.nextCorner) ×
    P.Circle fun _ => false)} (hr : ∀ e : UnderEnd P, r (cornerNode e) (nodeAt (P.edge e.1)))
    (e : UnderEnd P) : r (cornerNode e) (nodeAt (alongStrand P e).1) := by
  -- one step over a crossing
  have hstep (d : P.Dart) (hd : ¬P.isOver d = false) :
      r (nodeAt d) (nodeAt ((P.edgePerm * P.oppPerm) d)) := by
    obtain ⟨b, rfl⟩ := exists_rot_eq hd
    have hopp : P.opp (P.rot b.1) = P.rot (P.opp b.1) := Prod.ext rfl (add_right_comm _ _ _)
    have h₁ : nodeAt (P.rot b.1) = nodeAt (P.edge b.1) := by
      rw [nodeAt_edge, nodeAt, dartCircle_rot]
    have h₂ : nodeAt (P.edge (P.opp (P.rot b.1))) = cornerNode b := by
      rw [nodeAt_edge, hopp, P.rot_rot, P.opp_opp]
      exact congrArg (Prod.mk _) (dartCircle_rot (throughCrossing P b))
    change r (nodeAt (P.rot b.1)) (nodeAt (P.edge (P.opp (P.rot b.1))))
    rw [h₁, h₂]
    exact r.symm' (hr b)
  obtain ⟨j, hj, hj'⟩ := exists_firstReturn_eq (p := fun d => P.isOver d = false)
    (P.edgePerm * P.oppPerm) (throughCrossing P e)
  have key : ∀ i ≤ j, r (cornerNode e)
      (nodeAt ((P.edgePerm * P.oppPerm)^[i + 1] (throughCrossing P e).1)) := fun i => by
    induction i with
    | zero =>
      intro _
      rw [show (P.edgePerm * P.oppPerm)^[0 + 1] (throughCrossing P e).1 = P.edge e.1 from
        congrArg P.edge (P.opp_opp e.1)]
      exact hr e
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply']
      exact r.trans' (ih (by omega)) (hstep _ (hj' i (by omega)))
  exact hj ▸ key j le_rfl

/-- The clusters of the white faces of an `A`-adequate diagram. -/
noncomputable def whiteFaceClusters (hA : P.IsAAdequate) {w : Perm (UnderEnd P)}
    (hw : IsWhiteFaceWalk P w) : Clusters (UnderEnd P) (Quotient (SameCycle.setoid w))
      (Quotient (pieces w (throughCrossing P))) (P.Circle fun _ => false)
      (Quotient (SameCycle.setoid P.nextCorner) × P.Circle fun _ => false) :=
  (isPrimed_of_reflTransGen hw.1).clusters (exists_isUpperNodes hA).choose_spec fun a b hab hc => by
    by_contra hne
    refine hw.2 _ ⟨w.symm a, w.symm b, w.symm.injective.ne hne, ?_, ?_, rfl⟩
    · exact sameCycle_symm_apply_right.2 (sameCycle_symm_apply_left.2 hab)
    · rw [← circleBefore_apply hw.1, ← circleBefore_apply hw.1, w.apply_symm_apply,
        w.apply_symm_apply, hc]

/-- The node of the corner to which an ideal edge leads. -/
theorem cornerNode_apply {w : Perm (UnderEnd P)} (hw : ReflTransGen (IsArcCut P) (regionWalk P) w)
    (e : UnderEnd P) : cornerNode (w e) = nodeAt e.1 :=
  Prod.ext (Quotient.sound ((sameCycle_firstReturn _ _ _).1 ((isPrimed_of_reflTransGen hw).faces.le
    (sameCycle_apply_left.2 .rfl)).1)) (circleBefore_apply hw e)

/-- **The shaded faces at an ideal vertex are different** if the diagram is `A`-adequate. -/
theorem not_sameCycle_alongStrand (hA : P.IsAAdequate) {w : Perm (UnderEnd P)}
    (hw : IsWhiteFaceWalk P w) (e : UnderEnd P) :
    ¬(alongStrand P * w).SameCycle e (alongStrand P e) := by
  let C := whiteFaceClusters hA hw
  let r := (C.upper ∅).reachableSetoid
  have hr (e : UnderEnd P) : r (cornerNode e) (cornerNode (w (alongStrand P e))) := by
    rw [cornerNode_apply hw.1]
    exact rel_alongStrand (r := r) (fun e =>
      (C.adj_node_parent (a := e) (Set.notMem_empty _)).reachable) e
  intro hs
  have h₁ : r (cornerNode (w e)) (cornerNode (w (alongStrand P e))) :=
    SameCycle.rel_of_forall_rel_apply (r.comap fun e => cornerNode (w e)).iseqv
      (fun e => hr (w e)) hs
  exact C.lo_succ_ne (w e) (C.next_eq_of_upRel (a := w e) (b := e) (C.block_succ e)
    (r.trans' h₁ (r.symm' (hr e))))

end FurtherTheory
