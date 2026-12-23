/-
The circle of a mutation added to a knot diagram code, on top of everything.
-/
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.LinkPoly.Mutation.BracketPlanar
import Canon.Lemmas.LinkPoly.Mutation.Disc
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Marked

/-!
# The circle of a mutation in the code

A turn of a disc records the circle of the disc by the eight ends of the four arcs through it.
For a knot code the circle itself can be drawn, on top of everything: the four points become four
crossings.  The code so obtained is planar: the knot diagram cut along the circle, with a new
vertex on either side, satisfies Euler's formula (`CombinatorialMapB.CircleCut.euler`), and the
potentials of a flow on the two halves fit along the circle after adding a constant to one half.

## Main definitions

* `Diagram.PD.DiscMutation.circled`: the code with the circle, a marked code with four marks.

## Main statements

* `Diagram.PD.DiscMutation.isPlanarPairing_circledEdge`: its arcs are planar.
-/

namespace Diagram

namespace PD

open CombinatorialMapB CombinatorialMapB.CircleArcs StateCircles LinkPoly.Mutation

/-- The darts of a knot code are joined by turns and arcs. -/
theorem eqvGen_rotPerm_edgePerm {D : PD} (h1 : D.numComponentsB = 1) (d d' : D.Dart) :
    Relation.EqvGen (fun x y => y = D.rotPerm x ∨ y = D.edgePerm x) d d' := by
  set S := Relation.EqvGen fun x y => y = D.rotPerm x ∨ y = D.edgePerm x
  have hrot : ∀ (c : D.Crossing) (i : ZMod 4), S (c, i) (c, i + 1) := fun c i =>
    Relation.EqvGen.rel _ _ (Or.inl rfl)
  have hfib : ∀ (c : D.Crossing) (i : ZMod 4), S (c, 0) (c, i) := fun c i => by
    have key : ∀ j : ZMod 4, j = 0 ∨ j = 0 + 1 ∨ j = 0 + 1 + 1 ∨ j = 0 + 1 + 1 + 1 := by decide
    rcases key i with rfl | rfl | rfl | rfl
    · exact Relation.EqvGen.refl _
    · exact hrot c 0
    · exact Relation.EqvGen.trans _ _ _ (hrot c 0) (hrot c _)
    · exact Relation.EqvGen.trans _ _ _ (hrot c 0)
        (Relation.EqvGen.trans _ _ _ (hrot c _) (hrot c _))
  have hc : ∀ c c', Relation.ReflTransGen (fun x y : D.Crossing => ∃ i, (D.edge (x, i)).1 = y)
      c c' → S (c, 0) (c', 0) := by
    intro c c' h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hbc ih =>
      obtain ⟨i, rfl⟩ := hbc
      refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.trans _ _ _ (hfib _ i) ?_)
      refine Relation.EqvGen.trans _ (D.edge (_, i)) _ (Relation.EqvGen.rel _ _ (Or.inr rfl)) ?_
      exact Relation.EqvGen.symm _ _ (hfib _ _)
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hfib d.1 d.2))
    (Relation.EqvGen.trans _ _ _ (hc _ _ (reflTransGen_edge_of_numComponents_eq_one h1 _ _))
      (hfib d'.1 d'.2))

/-- Euler's formula of a knot code, for the orbits of the turns and the arcs. -/
theorem euler_of_numComponents_eq_one {D : PD} (h1 : D.numComponentsB = 1) [Nonempty D.Dart] :
    numOrbits ({D.rotPerm} : Set (Equiv.Perm D.Dart)) +
      numOrbits ({D.rotPerm * D.edgePerm} : Set (Equiv.Perm D.Dart)) =
      numOrbits ({D.edgePerm} : Set (Equiv.Perm D.Dart)) + 2 := by
  have hone : numOrbits ({D.rotPerm, D.edgePerm} : Set (Equiv.Perm D.Dart)) = 1 := by
    rw [numOrbits_pair]
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun u v => Quotient.inductionOn₂ u v fun d d' =>
      Quotient.sound ?_⟩, ⟨Quotient.mk _ (Classical.arbitrary _)⟩⟩
    refine Setoid.eqvGen_le (s := Equiv.Perm.SameCycle.setoid D.rotPerm ⊔
      Equiv.Perm.SameCycle.setoid D.edgePerm) ?_ (eqvGen_rotPerm_edgePerm h1 d d')
    rintro x y (rfl | rfl)
    · exact Setoid.le_def.1 le_sup_left
        (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ x))
    · exact Setoid.le_def.1 le_sup_right
        (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ x))
  rw [D.numOrbits_rotPerm_edgePerm] at hone
  rw [D.numOrbits_rotPerm, D.numOrbits_edgePerm, ← Diagram.numCycles_eq_numOrbits]
  have h : D.numFaces = D.numCrossings + 2 * D.numPieces := D.isPlanar
  unfold Diagram.PD.numFaces at h
  omega

namespace DiscMutation

variable {D D' : PD} (M : DiscMutation D D')

/-- The circle as a cut of the combinatorial map of the code. -/
def circleCut (h1 : D.numComponentsB = 1) : CircleCut D.rotPerm D.edgePerm 4 where
  inside d := M.inside d.1
  innerEnd := M.innerEnd
  innerEnd_injective := M.innerEnd_injective
  inside_rot _ := rfl
  inside_innerEnd := M.inside_innerEnd
  inside_edge_innerEnd k := (congrArg (fun e : D.Dart => M.inside e.1) (M.edge_innerEnd k)).trans
    (M.inside_outerEnd k)
  edge_crossing d h := by
    obtain ⟨k, e | e⟩ := M.edge_crossing d h
    · exact ⟨k, Or.inl e⟩
    · exact ⟨k, Or.inr (e.trans (M.edge_innerEnd k).symm)⟩
  sameFace k := by
    have h := (M.sameFace k).resolve_right
      (not_not.2 (reflTransGen_edge_of_numComponents_eq_one h1 _ _))
    exact (congr_arg₂ (D.rotPerm * D.edgePerm).SameCycle (M.edge_innerEnd k).symm
      (congrArg M.innerEnd (finRotate_apply k).symm)).mp h
  not_three i j k hij hjk hik h h' := by
    have he : Cable.baseFacePerm D.isBase = D.rotPerm * D.edgePerm := Equiv.ext fun d => by
      rw [Cable.baseFacePerm_apply]
      show _ = D.rot (D.edge d)
      rw [rot_eq_ite_smooth]
      unfold Cable.baseRot
      cases h : D.isOver (D.edge d) <;> simp [h]
    have e : ∀ l, D.edgePerm (M.innerEnd l) = M.outerEnd l := M.edge_innerEnd
    exact M.not_three_corners h1 hij hjk hik
      ((congr_arg₂ (Cable.baseFacePerm D.isBase).SameCycle (e i) (e j)).mp (he ▸ h))
      ((congr_arg₂ (Cable.baseFacePerm D.isBase).SameCycle (e j) (e k)).mp (he ▸ h'))

/-! ### The arcs -/

/-- The crossings of the code with the circle. -/
abbrev CircleCrossing (D : PD) : Type := D.Crossing ⊕ ZMod 4

/-- A dart of the code, as a dart of the code with the circle. -/
def liftDart (d : D.Dart) : CircleCrossing D × ZMod 4 := (.inl d.1, d.2)

/-- The arcs of the code with the circle: the arcs through the circle are cut in two by the four
new crossings, whose darts `0` point inside, and the circle runs counterclockwise from the dart
`3` of one to the dart `1` of the next. -/
noncomputable def circleArc : CircleCrossing D × ZMod 4 → CircleCrossing D × ZMod 4
  | (.inl c, i) =>
      if h : ∃ k, (c, i) = M.innerEnd k then (.inr h.choose, 0)
      else if h' : ∃ k, (c, i) = M.outerEnd k then (.inr h'.choose, 2)
      else liftDart (D.edge (c, i))
  | (.inr k, i) =>
      if i = 0 then liftDart (M.innerEnd k) else if i = 2 then liftDart (M.outerEnd k)
      else if i = 3 then (.inr (k + 1), 1) else (.inr (k - 1), 3)

/-- An inner end is no outer end. -/
theorem innerEnd_ne_outerEnd (k l : ZMod 4) : M.innerEnd k ≠ M.outerEnd l := fun h => by
  have := M.inside_innerEnd k
  rw [h, M.inside_outerEnd] at this
  exact Bool.false_ne_true this

/-- The arc at an inner end. -/
theorem circleArc_innerEnd (k : ZMod 4) :
    M.circleArc (liftDart (M.innerEnd k)) = (.inr k, 0) := by
  have h : ∃ l, ((M.innerEnd k).1, (M.innerEnd k).2) = M.innerEnd l := ⟨k, rfl⟩
  simp only [circleArc, liftDart, dif_pos h, Prod.mk.injEq, Sum.inr.injEq, and_true]
  exact (M.innerEnd_injective h.choose_spec).symm

/-- The arc at an outer end. -/
theorem circleArc_outerEnd (k : ZMod 4) :
    M.circleArc (liftDart (M.outerEnd k)) = (.inr k, 2) := by
  have h : ¬ ∃ l, ((M.outerEnd k).1, (M.outerEnd k).2) = M.innerEnd l :=
    fun ⟨l, e⟩ => M.innerEnd_ne_outerEnd l k e.symm
  have h' : ∃ l, ((M.outerEnd k).1, (M.outerEnd k).2) = M.outerEnd l := ⟨k, rfl⟩
  simp only [circleArc, liftDart, dif_neg h, dif_pos h', Prod.mk.injEq, Sum.inr.injEq, and_true]
  exact (M.cutDisc.outerEnd_injective h'.choose_spec).symm

/-- The arc at any other dart of the code. -/
theorem circleArc_of_ne {d : D.Dart} (h : ∀ k, d ≠ M.innerEnd k ∧ d ≠ M.outerEnd k) :
    M.circleArc (liftDart d) = liftDart (D.edge d) := by
  have h₁ : ¬ ∃ l, (d.1, d.2) = M.innerEnd l := fun ⟨l, e⟩ => (h l).1 e
  have h₂ : ¬ ∃ l, (d.1, d.2) = M.outerEnd l := fun ⟨l, e⟩ => (h l).2 e
  simp only [circleArc, liftDart, dif_neg h₁, dif_neg h₂]

/-- The arcs at a crossing of the circle. -/
theorem circleArc_inr (k : ZMod 4) :
    M.circleArc (.inr k, 0) = liftDart (M.innerEnd k) ∧
      M.circleArc (.inr k, 1) = (.inr (k - 1), 3) ∧
      M.circleArc (.inr k, 2) = liftDart (M.outerEnd k) ∧
      M.circleArc (.inr k, 3) = (.inr (k + 1), 1) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The other end of an arc off the circle is off the circle. -/
theorem edge_ne_ends {d : D.Dart} (h : ∀ k, d ≠ M.innerEnd k ∧ d ≠ M.outerEnd k) (k : ZMod 4) :
    D.edge d ≠ M.innerEnd k ∧ D.edge d ≠ M.outerEnd k :=
  ⟨fun e => (h k).2 (by rw [← D.edge_edge d, e, M.edge_innerEnd]),
    fun e => (h k).1 (by rw [← D.edge_edge d, e, M.cutDisc.edge_outerEnd])⟩

/-- The darts of the code with the circle. -/
theorem circle_cases (x : CircleCrossing D × ZMod 4) :
    (∃ k, x = liftDart (M.innerEnd k)) ∨ (∃ k, x = liftDart (M.outerEnd k)) ∨
      (∃ d, (∀ k, d ≠ M.innerEnd k ∧ d ≠ M.outerEnd k) ∧ x = liftDart d) ∨
      ∃ k, x = (.inr k, 0) ∨ x = (.inr k, 1) ∨ x = (.inr k, 2) ∨ x = (.inr k, 3) := by
  obtain ⟨c | k, i⟩ := x
  · by_cases h : ∃ k, (c, i) = M.innerEnd k
    · obtain ⟨k, hk⟩ := h
      exact Or.inl ⟨k, by rw [← hk]; rfl⟩
    by_cases h' : ∃ k, (c, i) = M.outerEnd k
    · obtain ⟨k, hk⟩ := h'
      exact Or.inr (Or.inl ⟨k, by rw [← hk]; rfl⟩)
    exact Or.inr (Or.inr (Or.inl ⟨(c, i), fun k => ⟨fun e => h ⟨k, e⟩, fun e => h' ⟨k, e⟩⟩, rfl⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨k, ?_⟩))
    have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    simpa only [Prod.mk.injEq, true_and] using key i

/-- The arcs pair the darts. -/
theorem circleArc_circleArc (x : CircleCrossing D × ZMod 4) :
    M.circleArc (M.circleArc x) = x := by
  rcases M.circle_cases x with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨k, rfl | rfl | rfl | rfl⟩
  · rw [M.circleArc_innerEnd, (M.circleArc_inr k).1]
  · rw [M.circleArc_outerEnd, (M.circleArc_inr k).2.2.1]
  · rw [M.circleArc_of_ne hd, M.circleArc_of_ne (M.edge_ne_ends hd), D.edge_edge]
  · rw [(M.circleArc_inr k).1, M.circleArc_innerEnd]
  · rw [(M.circleArc_inr k).2.1, (M.circleArc_inr _).2.2.2, sub_add_cancel]
  · rw [(M.circleArc_inr k).2.2.1, M.circleArc_outerEnd]
  · rw [(M.circleArc_inr k).2.2.2, (M.circleArc_inr _).2.1, add_sub_cancel_right]

/-- The arcs have two ends. -/
theorem circleArc_ne (x : CircleCrossing D × ZMod 4) : M.circleArc x ≠ x := by
  rcases M.circle_cases x with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨k, rfl | rfl | rfl | rfl⟩
  · rw [M.circleArc_innerEnd]
    simp [liftDart]
  · rw [M.circleArc_outerEnd]
    simp [liftDart]
  · rw [M.circleArc_of_ne hd]
    intro e
    have e' := congrArg (fun y : CircleCrossing D × ZMod 4 => (y.1.getLeft?, y.2)) e
    exact D.edge_ne d (Prod.ext (by simpa [liftDart] using (Prod.mk.inj e').1)
      (by simpa [liftDart] using (Prod.mk.inj e').2))
  · simp [(M.circleArc_inr k).1, liftDart]
  · simp +decide [(M.circleArc_inr k).2.1]
  · simp [(M.circleArc_inr k).2.2.1, liftDart]
  · simp +decide [(M.circleArc_inr k).2.2.2]

/-- The crossings of the code with the circle, numbered: those of the code first. -/
def circleNumber (D : PD) : CircleCrossing D ≃ Fin (D.numCrossings + 4) := finSumFinEquiv

/-- The darts of the code with the circle, numbered. -/
def circleEquiv (D : PD) : Fin (D.numCrossings + 4) × ZMod 4 ≃ CircleCrossing D × ZMod 4 :=
  Equiv.prodCongr (circleNumber D).symm (Equiv.refl _)

/-- The arcs of the code with the circle, numbered. -/
noncomputable def circledEdge (x : Fin (D.numCrossings + 4) × ZMod 4) :
    Fin (D.numCrossings + 4) × ZMod 4 :=
  (circleEquiv D).symm (M.circleArc (circleEquiv D x))

/-! ### Planarity -/

/-- The flow values at the four inner ends have sum zero, and so have those at the outer ends. -/
theorem sum_ends_eq_zero (b : Bool) (z : D.Dart → ℤ) (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0)
    (hz : ∀ d, (∀ k, d ≠ M.innerEnd k ∧ d ≠ M.outerEnd k) → z (D.edge d) = -z d) :
    ∑ k, z (if b then M.innerEnd k else M.outerEnd k) = 0 := by
  let F : D.Dart → ℤ := fun d => if M.inside d.1 = b then z d else 0
  have hF : ∑ d, F d = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h : M.inside c = b
    · simpa [F, h] using hc c
    · simp [F, h]
  let G : D.Dart → ℤ := fun d => F d + F (D.edge d)
  have hG : ∑ d, G d = 0 := by
    simp only [G, Finset.sum_add_distrib]
    rw [hF, show ∑ d, F (D.edge d) = ∑ d, F d from Equiv.sum_comp D.edgePerm F, hF, add_zero]
  have hoff : ∀ d, (∀ k, d ≠ M.innerEnd k ∧ d ≠ M.outerEnd k) → G d = 0 := fun d hd => by
    have hs : M.inside (D.edge d).1 = M.inside d.1 := M.cutDisc.inside_edge hd
    simp only [G, F, hs, hz d hd]
    split_ifs <;> omega
  have hin : ∀ k, G (M.innerEnd k) = z (if b then M.innerEnd k else M.outerEnd k) := fun k => by
    cases b <;> simp [G, F, M.inside_innerEnd, M.edge_innerEnd, M.inside_outerEnd]
  have hout : ∀ k, G (M.outerEnd k) = z (if b then M.innerEnd k else M.outerEnd k) := fun k => by
    cases b <;>
      simp [G, F, M.inside_innerEnd, M.cutDisc.edge_outerEnd, M.inside_outerEnd]
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.image M.innerEnd ∪ Finset.univ.image M.outerEnd)) fun d _ hd => hoff d fun k =>
      ⟨fun e => hd (Finset.mem_union_left _ (by simp [e])),
        fun e => hd (Finset.mem_union_right _ (by simp [e]))⟩] at hG
  rw [Finset.sum_union, Finset.sum_image fun _ _ _ _ h => M.innerEnd_injective h,
    Finset.sum_image fun _ _ _ _ h => M.cutDisc.outerEnd_injective h,
    Finset.sum_congr rfl fun k _ => hin k, Finset.sum_congr rfl fun k _ => hout k] at hG
  · omega
  · rw [Finset.disjoint_left]
    intro d h h'
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨l, -, e⟩ := Finset.mem_image.1 h'
    exact M.innerEnd_ne_outerEnd k l e.symm

/-- Every flow on the code with the circle has a potential. -/
theorem exists_potential_circleArc (h1 : D.numComponentsB = 1)
    (z : CircleCrossing D × ZMod 4 → ℤ) (hz : ∀ x, z (M.circleArc x) = -z x)
    (hc : ∀ w, ∑ i : ZMod 4, z (w, i) = 0) :
    ∃ G : CircleCrossing D × ZMod 4 → ℚ,
      (∀ x, G ((M.circleArc x).1, (M.circleArc x).2 + 1) = G x) ∧
      ∀ x, (z x : ℚ) = G x - G (M.circleArc x) := by
  classical
  have : Nonempty D.Dart := ⟨M.innerEnd 0⟩
  let K := M.circleCut h1
  let zd : D.Dart → ℤ := fun d => z (liftDart d)
  have hzd : ∀ d, (∀ k, d ≠ M.innerEnd k ∧ d ≠ M.outerEnd k) → zd (D.edge d) = -zd d :=
    fun d hd => by
    simp only [zd, ← M.circleArc_of_ne hd, hz]
  have hcd : ∀ c, ∑ i : ZMod 4, zd (c, i) = 0 := fun c => hc (.inl c)
  have hends : ∀ q : Bool × Fin 4,
      K.ends q = if q.1 then M.innerEnd q.2 else M.outerEnd q.2 := by
    rintro ⟨_ | _, k⟩
    · exact M.edge_innerEnd k
    · rfl
  have hnone : ∀ {d : D.Dart}, (∀ q, K.ends q ≠ d) →
      ∀ k, d ≠ M.innerEnd k ∧ d ≠ M.outerEnd k := fun hd k =>
    ⟨fun e => hd (true, k) (by rw [hends, e]; rfl), fun e => hd (false, k) (by rw [hends, e]; rfl)⟩
  let w : D.Dart ⊕ (Bool × Fin 4) → ℚ :=
    Sum.elim (fun d => (zd d : ℚ)) fun q => -(zd (K.ends q) : ℚ)
  have hw1 : ∀ e, w (K.cutPerm D.edge_edge e) = -w e := by
    rintro (d | q)
    · show w (K.cutMap (Sum.inl d)) = _
      by_cases h : ∃ q, K.ends q = d
      · obtain ⟨q, rfl⟩ := h
        rw [K.cutMap_ends]
        rfl
      · have h' : ∀ q, K.ends q ≠ d := fun q hq => h ⟨q, hq⟩
        rw [K.cutMap_of_ne h']
        show (zd (D.edge d) : ℚ) = -(zd d : ℚ)
        rw [hzd d (hnone h')]
        push_cast
        ring
    · exact (neg_neg _).symm
  have hw2 : ∀ u : D.Dart ⊕ (Bool × Fin 4) → ℚ, (∀ e, u (cutRot D.rotPerm 4 e) = u e) →
      ∑ e, u e * w e = 0 := by
    intro u hu
    rw [Fintype.sum_sum_type]
    have e₁ : ∑ d, u (Sum.inl d) * w (Sum.inl d) = 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun c _ => ?_
      have hu' : ∀ i, u (Sum.inl ((c, i) : D.Dart)) = u (Sum.inl (c, 0)) := fun i => by
        refine (eq_of_sameCycle (θ := D.rotPerm) (o := fun d => u (Sum.inl d))
          (fun d => hu (Sum.inl d)) (D.sameCycle_rotPerm c i)).symm
      simp only [hu', w, Sum.elim_inl]
      rw [← Finset.mul_sum, ← Int.cast_sum, hcd, Int.cast_zero, mul_zero]
    have e₂ : ∑ q, u (Sum.inr q) * w (Sum.inr q) = 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Finset.sum_congr rfl fun k _ => show u (Sum.inr (b, k)) * w (Sum.inr (b, k)) =
        u (Sum.inr (b, 0)) * w (Sum.inr (b, k)) by rw [apply_inr_eq u hu b k 0], ← Finset.mul_sum]
      simp only [w, Sum.elim_inr, Finset.sum_neg_distrib, hends]
      rw [← Int.cast_sum, show ∑ k : Fin 4, zd (if b then M.innerEnd k else M.outerEnd k) = 0 from
        M.sum_ends_eq_zero b zd hcd hzd]
      simp
    rw [e₁, e₂, add_zero]
  obtain ⟨g, hg1, hg2⟩ := exists_face_potential (cutRot D.rotPerm 4) (K.cutPerm D.edge_edge)
    (K.cutPerm_cutPerm D.edge_edge) (K.cutPerm_ne D.edge_edge D.edge_ne)
    (K.euler (by norm_num) D.edge_edge D.edge_ne (eqvGen_rotPerm_edgePerm h1)
      (euler_of_numComponents_eq_one h1))
    w hw1 hw2
  have hrot : ∀ e, g (cutRot D.rotPerm 4 e) = g e - w e := fun e => by
    have h := hg1 (K.cutPerm D.edge_edge e)
    rw [K.cutPerm_cutPerm D.edge_edge] at h
    rw [h, hg2 e]
    ring
  let A : ZMod 4 → ℚ := fun k => g (Sum.inr (true, k))
  let B : ZMod 4 → ℚ := fun k => g (Sum.inr (false, k))
  let a : ZMod 4 → ℤ := fun k => zd (M.innerEnd k)
  let b : ZMod 4 → ℤ := fun k => zd (M.outerEnd k)
  let s : ZMod 4 → ℤ := fun k => z (.inr k, 3)
  have hA : ∀ k, A (k - 1) = A k + a k := fun k => by
    have h := hrot (Sum.inr (true, k))
    have e : cutRot D.rotPerm 4 (Sum.inr (true, k)) = Sum.inr (true, (k - 1 : ZMod 4)) := by
      refine congrArg Sum.inr (Prod.ext rfl ?_)
      show (finRotate 4).symm k = (k - 1 : ZMod 4)
      exact (Equiv.symm_apply_eq _).2 ((sub_add_cancel k 1).symm.trans (finRotate_apply _).symm)
    rw [e, show w (Sum.inr (true, k)) = -(zd (K.ends (true, k)) : ℚ) from rfl, hends,
      sub_neg_eq_add] at h
    exact h
  have hB : ∀ k, B (k + 1) = B k + b k := fun k => by
    have h := hrot (Sum.inr (false, k))
    have e : cutRot D.rotPerm 4 (Sum.inr (false, k)) = Sum.inr (false, k + 1) :=
      congrArg Sum.inr (Prod.ext rfl (finRotate_apply k))
    rw [e, show w (Sum.inr (false, k)) = -(zd (K.ends (false, k)) : ℚ) from rfl, hends,
      sub_neg_eq_add] at h
    exact h
  have hend : ∀ q : Bool × Fin 4, g (Sum.inl (K.ends q)) = g (Sum.inr q) + zd (K.ends q) :=
    fun q => by
      have h : (zd (K.ends q) : ℚ) = g (Sum.inl (K.ends q)) -
          g (K.cutMap (Sum.inl (K.ends q))) := hg2 (Sum.inl (K.ends q))
      rw [K.cutMap_ends] at h
      linarith
  have hgin : ∀ k, g (Sum.inl (M.innerEnd k)) = A k + a k := fun k => by
    have h := hend (true, k)
    rw [hends] at h
    exact h
  have hgout : ∀ k, g (Sum.inl (M.outerEnd k)) = B k + b k := fun k => by
    have h := hend (false, k)
    rw [hends] at h
    exact h
  have hz1 : ∀ k, z (.inr k, 1) = -s (k - 1) := fun k => by
    have e := (M.circleArc_inr (k - 1)).2.2.2
    rw [sub_add_cancel] at e
    rw [← e, hz]
  have hz0 : ∀ k, z (.inr k, 0) = -a k := fun k => by
    rw [← M.circleArc_innerEnd k, hz]
  have hz2 : ∀ k, z (.inr k, 2) = -b k := fun k => by
    rw [← M.circleArc_outerEnd k, hz]
  have hΦ : ∀ k, B (k + 1) - A k - s k = B k - A (k - 1) - s (k - 1) := fun k => by
    have h4 : ∀ f : ZMod 4 → ℤ, ∑ i, f i = f 0 + f 1 + f 2 + f 3 := fun f => Fin.sum_univ_four f
    have h : -a k + -s (k - 1) + -b k + s k = 0 := by
      rw [← hz0, ← hz1, ← hz2]
      exact (h4 fun i => z (.inr k, i)).symm.trans (hc _)
    have hq : -(a k : ℚ) + -(s (k - 1) : ℚ) + -(b k : ℚ) + s k = 0 := by exact_mod_cast h
    rw [hA, hB]
    linarith
  let t : ℚ := -(B (0 + 1) - A 0 - s 0)
  have hconst : ∀ k, B (k + 1) - A k - s k + t = 0 := by
    have key : ∀ k : ZMod 4, k = 0 ∨ k = 0 + 1 ∨ k = 0 + 1 + 1 ∨ k = 0 + 1 + 1 + 1 := by decide
    have step : ∀ k, B (k + 1) - A k - s k + t = 0 →
        B (k + 1 + 1) - A (k + 1) - s (k + 1) + t = 0 := fun k h => by
      have := hΦ (k + 1)
      rw [add_sub_cancel_right] at this
      linarith
    have h0 : B ((0 : ZMod 4) + 1) - A 0 - s 0 + t = 0 := by simp [t]
    intro k
    rcases key k with rfl | rfl | rfl | rfl
    exacts [h0, step _ h0, step _ (step _ h0), step _ (step _ (step _ h0))]
  let sh : Bool → ℚ := fun u => if u then 0 else t
  let G : CircleCrossing D × ZMod 4 → ℚ := fun x => Sum.elim
    (fun c => g (Sum.inl (c, x.2)) + sh (M.inside c))
    (fun k => if x.2 = 0 then A k else if x.2 = 1 then A (k - 1)
      else if x.2 = 2 then B k + t else B (k + 1) + t) x.1
  have hG : ∀ (k : ZMod 4), G (.inr k, 0) = A k ∧ G (.inr k, 1) = A (k - 1) ∧
      G (.inr k, 2) = B k + t ∧ G (.inr k, 3) = B (k + 1) + t :=
    fun k => ⟨rfl, rfl, rfl, rfl⟩
  have hGl : ∀ d : D.Dart, G (liftDart d) = g (Sum.inl d) + sh (M.inside d.1) := fun d => rfl
  have harc : ∀ x, G (M.circleArc x) = G x - z x := by
    intro x
    rcases M.circle_cases x with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨k, rfl | rfl | rfl | rfl⟩
    · rw [M.circleArc_innerEnd, (hG k).1, hGl, hgin, M.inside_innerEnd]
      show A k = A k + a k + 0 - a k
      ring
    · rw [M.circleArc_outerEnd, (hG k).2.2.1, hGl, hgout, M.inside_outerEnd]
      show B k + t = B k + b k + t - b k
      ring
    · have hs : M.inside (D.edge d).1 = M.inside d.1 := M.cutDisc.inside_edge hd
      rw [M.circleArc_of_ne hd, hGl, hGl, hs]
      have h : (zd d : ℚ) = g (Sum.inl d) - g (K.cutMap (Sum.inl d)) := hg2 (Sum.inl d)
      rw [K.cutMap_of_ne (fun q e => by
        have e' := hends q
        rw [e] at e'
        split at e'
        exacts [(hd q.2).1 e', (hd q.2).2 e'])] at h
      show g (Sum.inl (D.edgePerm d)) + _ = g (Sum.inl d) + _ - (zd d : ℚ)
      linarith
    · rw [(M.circleArc_inr k).1, hGl, (hG k).1, hgin, M.inside_innerEnd, hz0]
      show A k + a k + 0 = A k - ((-a k : ℤ) : ℚ)
      push_cast
      ring
    · rw [(M.circleArc_inr k).2.1, (hG k).2.1, (hG _).2.2.2, hz1]
      have := hconst (k - 1)
      push_cast
      linarith
    · rw [(M.circleArc_inr k).2.2.1, hGl, (hG k).2.2.1, hgout, M.inside_outerEnd, hz2]
      show B k + b k + t = B k + t - ((-b k : ℤ) : ℚ)
      push_cast
      ring
    · rw [(M.circleArc_inr k).2.2.2, (hG k).2.2.2, (hG _).2.1, add_sub_cancel_right]
      have := hconst k
      linarith
  have hturn : ∀ x : CircleCrossing D × ZMod 4, G (x.1, x.2 + 1) = G x - z x := by
    rintro ⟨c | k, i⟩
    · show g (cutRot D.rotPerm 4 (Sum.inl (c, i))) + sh _ =
        g (Sum.inl (c, i)) + sh _ - (zd (c, i) : ℚ)
      rw [hrot]
      show g (Sum.inl (c, i)) - (zd (c, i) : ℚ) + _ = _
      ring
    · have key : ∀ u : ZMod 4, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by decide
      have hcst := hconst k
      have hA' := hA k
      have hB' := hB k
      have hp := hconst (k - 1)
      rw [sub_add_cancel] at hp
      rcases key i with rfl | rfl | rfl | rfl
      · show G (.inr k, 1) = _
        rw [(hG k).1, (hG k).2.1, hz0]
        push_cast
        linarith
      · show G (.inr k, 2) = _
        rw [(hG k).2.1, (hG k).2.2.1, hz1]
        push_cast
        linarith
      · show G (.inr k, 3) = _
        rw [(hG k).2.2.1, (hG k).2.2.2, hz2]
        push_cast
        linarith
      · show G (.inr k, 0) = _
        rw [(hG k).2.2.2, (hG k).1]
        linarith
  refine ⟨G, fun x => ?_, fun x => ?_⟩
  · rw [hturn, harc, hz]
    push_cast
    ring
  · rw [harc]
    ring

/-- **The code with the circle is planar.** -/
theorem isPlanarPairing_circledEdge (h1 : D.numComponentsB = 1) :
    IsPlanarPairing M.circledEdge := by
  have hinv : ∀ x, M.circledEdge (M.circledEdge x) = x := fun x => by
    simp [circledEdge, M.circleArc_circleArc]
  have hne : ∀ x, M.circledEdge x ≠ x := fun x e => M.circleArc_ne (circleEquiv D x) <| by
    simpa [circledEdge, Equiv.symm_apply_eq] using e
  refine ⟨hinv, faceCount_eq_of_flows _ _ hne fun z hz hc => ?_⟩
  obtain ⟨G, hG1, hG2⟩ := M.exists_potential_circleArc h1 (fun x => z ((circleEquiv D).symm x))
    (fun x => by
      have := hz ((circleEquiv D).symm x)
      simpa [circledEdge] using this)
    fun w => hc (circleNumber D w)
  refine ⟨fun x => G (circleEquiv D x), fun x => ?_, fun x => ?_⟩
  · show G ((circleNumber D).symm (circleNumber D (M.circleArc (circleEquiv D x)).1),
      (M.circleArc (circleEquiv D x)).2 + 1) = _
    rw [Equiv.symm_apply_apply]
    exact hG1 (circleEquiv D x)
  · have := hG2 (circleEquiv D x)
    simpa [circledEdge] using this

/-! ### The marked code -/

/-- The region of a dart of the code with the circle. -/
def circleRegion : CircleCrossing D × ZMod 4 → Option Bool
  | (.inl c, _) => some (M.inside c)
  | (.inr _, i) => if i = 0 then some true else if i = 2 then some false else none

/-- An arc keeps the region. -/
theorem circleRegion_circleArc (x : CircleCrossing D × ZMod 4) :
    M.circleRegion (M.circleArc x) = M.circleRegion x := by
  rcases M.circle_cases x with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨k, rfl | rfl | rfl | rfl⟩
  · rw [M.circleArc_innerEnd]
    simp [circleRegion, liftDart, M.inside_innerEnd]
  · rw [M.circleArc_outerEnd]
    simp +decide [circleRegion, liftDart, M.inside_outerEnd]
  · rw [M.circleArc_of_ne hd]
    exact congrArg some (M.cutDisc.inside_edge hd)
  · simp [(M.circleArc_inr k).1, circleRegion, liftDart, M.inside_innerEnd]
  · simp +decide [(M.circleArc_inr k).2.1, circleRegion]
  · simp +decide [(M.circleArc_inr k).2.2.1, circleRegion, liftDart, M.inside_outerEnd]
  · simp +decide [(M.circleArc_inr k).2.2.2, circleRegion]

/-- The over strands: those of the code, and the circle. -/
def circleOver : CircleCrossing D × ZMod 4 → Bool
  | (.inl c, i) => D.isOver (c, i)
  | (.inr _, i) => decide (i = 1 ∨ i = 3)

/-- The directions: those of the code, and the circle counterclockwise. -/
def circleOut (o : D.Orientation) : CircleCrossing D × ZMod 4 → Bool
  | (.inl c, i) => o.out (c, i)
  | (.inr k, i) =>
      if i = 0 then !o.out (M.innerEnd k) else if i = 2 then o.out (M.innerEnd k)
      else decide (i = 3)

/-- An arc joins a leaving dart with an arriving one. -/
theorem circleOut_circleArc (o : D.Orientation) (x : CircleCrossing D × ZMod 4) :
    M.circleOut o (M.circleArc x) = !M.circleOut o x := by
  rcases M.circle_cases x with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨k, rfl | rfl | rfl | rfl⟩
  · rw [M.circleArc_innerEnd]
    simp [circleOut, liftDart]
  · rw [M.circleArc_outerEnd]
    simp +decide [circleOut, liftDart, ← M.edge_innerEnd, o.out_edge]
  · rw [M.circleArc_of_ne hd]
    exact o.out_edge d
  · simp [(M.circleArc_inr k).1, circleOut, liftDart]
  · simp +decide [(M.circleArc_inr k).2.1, circleOut]
  · simp +decide [(M.circleArc_inr k).2.2.1, circleOut, liftDart, ← M.edge_innerEnd, o.out_edge]
  · simp +decide [(M.circleArc_inr k).2.2.2, circleOut]

/-- **The code with the circle of the disc on top.** -/
@[reducible]
noncomputable def circled (h1 : D.numComponentsB = 1) (o : D.Orientation) : MarkedCode 4 where
  code :=
    { numCrossings := D.numCrossings + 4
      edge := M.circledEdge
      edge_edge := (M.isPlanarPairing_circledEdge h1).1
      edge_ne := fun x e => M.circleArc_ne (circleEquiv D x) <| by
        simpa [circledEdge, Equiv.symm_apply_eq] using e
      isOver := fun x => circleOver (circleEquiv D x)
      isOver_rot := fun c i => by
        show circleOver ((circleNumber D).symm c, i + 1) = !circleOver ((circleNumber D).symm c, i)
        rcases (circleNumber D).symm c with c' | k
        · exact D.isOver_rot c' i
        · show decide (i + 1 = 1 ∨ i + 1 = 3) = !decide (i = 1 ∨ i = 3)
          revert i
          decide
      loops := D.loops
      planar := ⟨M.isPlanarPairing_circledEdge h1⟩ }
  ori :=
    { out := fun x => M.circleOut o (circleEquiv D x)
      out_edge := fun x => by
        show M.circleOut o (circleEquiv D (M.circledEdge x)) = _
        rw [circledEdge, Equiv.apply_symm_apply, M.circleOut_circleArc]
      out_opp := fun x => by
        obtain ⟨c, i⟩ := x
        show M.circleOut o ((circleNumber D).symm c, i + 2) =
          !M.circleOut o ((circleNumber D).symm c, i)
        rcases (circleNumber D).symm c with c' | k
        · exact o.out_opp (c', i)
        · simp only [circleOut]
          cases o.out (M.innerEnd k) <;> revert i <;> decide
      loopDir := o.loopDir }
  mark k := circleNumber D (.inr k)
  inner c := Sum.elim M.inside (fun _ => true) ((circleNumber D).symm c)
  mark_injective _ _ h := Sum.inr_injective ((circleNumber D).injective h)
  edge_circle k := by
    show (circleEquiv D).symm (M.circleArc ((circleNumber D).symm (circleNumber D (.inr k)), 3)) = _
    rw [Equiv.symm_apply_apply, (M.circleArc_inr k).2.2.2]
    rfl
  edge_region x := by
    have key : ∀ (c : Fin (D.numCrossings + 4)) (i : ZMod 4),
        (if ∃ p : ZMod 4, circleNumber D (.inr p) = c then
          if i = 0 then some true else if i = 2 then some false else none
        else some (Sum.elim M.inside (fun _ => true) ((circleNumber D).symm c))) =
        M.circleRegion (circleEquiv D (c, i)) := by
      intro c i
      show _ = M.circleRegion ((circleNumber D).symm c, i)
      obtain ⟨c', rfl⟩ := (circleNumber D).surjective c
      rw [Equiv.symm_apply_apply]
      rcases c' with c' | k
      · rw [if_neg (fun ⟨k, hk⟩ => Sum.inr_ne_inl ((circleNumber D).injective hk))]
        rfl
      · rw [if_pos ⟨k, rfl⟩]
        rfl
    refine ((key (M.circledEdge x).1 (M.circledEdge x).2).trans ?_).trans (key x.1 x.2).symm
    show M.circleRegion (circleEquiv D (M.circledEdge x)) = _
    rw [circledEdge, Equiv.apply_symm_apply, M.circleRegion_circleArc]
  circle_over k := by
    show circleOver ((circleNumber D).symm (circleNumber D (.inr k)), (1 : ZMod 4)) = true
    rw [Equiv.symm_apply_apply]
    rfl
  circle_out k := by
    show M.circleOut o ((circleNumber D).symm (circleNumber D (.inr k)), (3 : ZMod 4)) = true
    rw [Equiv.symm_apply_apply]
    rfl

end DiscMutation

end PD

end Diagram
