/-
The plaquettes of the resolved cubic lattice as they are drawn.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.Loop

/-!
# The plaquettes of the resolved cubic lattice

Away from the boundary plane every plaquette of every lattice has ten edges. In the figures of the
source its loop passes under one of the legs and over another one. There is a lattice where all
three kinds of plaquette look so.

## Main results

* `HigherFusion.WalkerWang.HalfSpaceLattice.loopLength_eq_ten`: the number of edges.
* `HigherFusion.WalkerWang.exists_one_under_one_over`: the crossings.
-/

namespace HigherFusion.WalkerWang

section Ranks

variable {w : Fin 3 × Bool → ℝ}

/-- Opposite directions have ranks that add up to five. -/
theorem rank_add_rank (hw : Function.Injective w) (hn : ∀ d, w (d.1, !d.2) = -w d)
    (d : Fin 3 × Bool) :
    (Finset.univ.filter fun e => w e < w d).card +
      (Finset.univ.filter fun e => w e < w (d.1, !d.2)).card = 5 := by
  classical
  have h : (Finset.univ.filter fun e => w e < w (d.1, !d.2)).card =
      (Finset.univ.filter fun e => w d < w e).card :=
    Finset.card_nbij' (fun e => (e.1, !e.2)) (fun e => (e.1, !e.2))
      (fun e he => by simpa [hn] using lt_neg.1 (by simpa [hn] using he))
      (fun e he => by simpa [hn] using he)
      (fun e _ => by simp) fun e _ => by simp
  rw [h, ← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun e _ h1 h2 => lt_asymm h1 h2),
    show (Finset.univ.filter fun e => w e < w d) ∪ (Finset.univ.filter fun e => w d < w e) =
      Finset.univ.erase d by ext e; simp [← hw.ne_iff, lt_or_lt_iff_ne],
    Finset.card_erase_of_mem (Finset.mem_univ d)]
  rfl

/-- Different directions have different ranks. -/
theorem rank_injective (hw : Function.Injective w) :
    Function.Injective fun d => (Finset.univ.filter fun e => w e < w d).card := by
  have h : ∀ {d d'}, w d < w d' → (Finset.univ.filter fun e => w e < w d).card <
      (Finset.univ.filter fun e => w e < w d').card := fun {d _} h =>
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun e he => by
      simp only [Finset.mem_filter_univ] at he ⊢
      exact he.trans h).2 ⟨d, by simpa, by simp⟩)
  intro d d' e
  by_contra hne
  rcases lt_or_gt_of_ne (hw.ne hne) with h' | h'
  exacts [(h h').ne e, (h h').ne e.symm]

end Ranks

/-- Away from the boundary plane every plaquette has ten edges. -/
theorem HalfSpaceLattice.loopLength_eq_ten (S : HalfSpaceLattice) (P : Plaquette)
    (hP : P.1.2.2 ≠ 0) : loopLength S P = 10 := by
  classical
  let w : Fin 3 × Bool → ℝ := fun d => if d.2 then S.f d.1 else -S.f d.1
  have hn : ∀ d, w (d.1, !d.2) = -w d := by rintro ⟨i, _ | _⟩ <;> simp [w]
  have hw : Function.Injective w := by
    have h : ∀ d, |w d| = |S.f d.1| := by rintro ⟨i, _ | _⟩ <;> simp [w]
    rintro ⟨i, s⟩ ⟨j, t⟩ e
    obtain rfl : i = j := S.f_abs_injective (by simpa [h] using congrArg abs e)
    have := S.f_ne_zero i
    cases s <;> cases t <;> simp_all [w, eq_neg_iff_add_eq_zero, neg_eq_iff_add_eq_zero]
  have hnode : ∀ q : Point, q.2.2 ≠ 0 → ∀ d, (S.nodeOf q d : ℕ) =
      min ((Finset.univ.filter fun e => w e < w d).card - 1) 3 := fun q hq d => by
    have h : ∀ d, ∑ i, S.endVec (Sum.inl d) i * S.f i = w d := by
      rintro ⟨i, _ | _⟩ <;> simp [endVec, axisVec, w]
    simp [nodeOf, HasAxis, nodeCount, hq, h]
  have hstep : ∀ (q : Point) (i : Fin 3), q.2.2 ≠ 0 → (step q i).2.2 ≠ 0 := fun q i hq => by
    simp only [step]
    split_ifs <;> omega
  obtain ⟨p, k⟩ := P
  have h1 := rank_add_rank hw hn (k + 1, true)
  have h2 := rank_add_rank hw hn (k + 2, true)
  have hne : k + 1 ≠ k + 2 := by fin_cases k <;> decide
  have h3 := (rank_injective hw).ne (a₁ := (k + 1, true)) (a₂ := (k + 2, true)) (by simp [hne])
  have h4 := (rank_injective hw).ne (a₁ := (k + 1, true)) (a₂ := (k + 2, false)) (by simp [hne])
  simp only [Bool.not_true] at h1 h2
  simp only [loopLength, visits, cornerVisits, List.length_append, List.length_map,
    List.length_range, hnode _ hP, hnode _ (hstep _ _ hP), hnode _ (hstep _ _ (hstep _ _ hP))]
  omega

namespace HalfSpaceLattice

/-- At the visit `v` the loop of a plaquette passes over the leg: the leg lies in one of the two
triangles swept from the loop away from the viewer. -/
def PassesOverLeg (S : HalfSpaceLattice) (v : Visit) : Prop :=
  InCone (S.endVec (S.leg v)) (S.endVec v.back) v.inward S.n ∨
    InCone (S.endVec (S.leg v)) v.inward (S.endVec v.forth) S.n

end HalfSpaceLattice

section Crossings

variable {f : Fin 3 → ℤ} {a b : ℤ} {h : IsGoodDirection f a b}

/-- Whether `q` lies in the cone of `x`, `y` and the direction away from the viewer. -/
def intBehind (a b : ℤ) (q x y : Fin 3 → ℤ) : Bool :=
  decide (quadSign (viewDet a b q y) * quadSign (viewDet a b x y) = 1 ∧
    quadSign (viewDet a b x q) * quadSign (viewDet a b x y) = 1 ∧
    quadSign (intDet y x q) * quadSign (viewDet a b x y) = 1)

/-- Membership in that cone, by signs. -/
theorem inCone_iff_intBehind {q x y : Fin 3 → ℤ}
    (hd : ∀ r ∈ intDet y x q :: coneNumbers a b q x y, QuadDecided r) :
    HalfSpaceLattice.InCone (fun i => q i) (fun i => x i) (fun i => y i) (latticeAlong f a b h).n ↔
      intBehind a b q x y = true := by
  simp only [coneNumbers, List.forall_mem_cons] at hd
  obtain ⟨h0, h1, h2, -, h4, -⟩ := hd
  rw [intBehind, decide_eq_true_iff, ← quadValue_mul_pos_iff h1 h4, ← quadValue_mul_pos_iff h2 h4,
    ← quadValue_mul_pos_iff h0 h4, quadValue_viewDet, quadValue_viewDet, quadValue_viewDet]
  have e : ∀ u v c : Fin 3 → ℝ, det3 u v (-c) = -det3 u v c ∧ det3 u v c = -det3 v u c :=
    fun u v c => by constructor <;> simp [det3] <;> ring
  have e' : quadValue (intDet y x q) =
      det3 (fun i => (y i : ℝ)) (fun i => (x i : ℝ)) (fun i => (q i : ℝ)) := by
    simp [quadValue, intDet, det3]
  simp only [HalfSpaceLattice.InCone, latticeAlong, e', (e _ _ _).1, neg_mul_neg]
  rw [(e (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) fun i => (q i : ℝ)).2, neg_mul_comm]

/-- The leg at a visit, and with it the line of the visit in the table of its loop. -/
def lineAt (f : Fin 3 → ℤ) (a b : ℤ) (v : IntVisit) : LoopLine :=
  let l := ([.inl (0, true), .inl (0, false), .inl (1, true), .inl (1, false), .inl (2, true),
    .inl (2, false), .inr true, .inr false] : List End).find? fun e =>
      e ∈ intEnds f (decide (v.1.1.2.2 = 0)) v.1.2 \ {v.2.1, v.2.2.1}
  let c := intEndVec f (l.getD v.2.1)
  (l.getD v.2.1, intCounterclockwise a b (intEndVec f v.2.1) (intEndVec f v.2.2.1) c,
    intRoute a b (intEndVec f v.2.1) (intEndVec f v.2.2.1) c v.2.2.2)

/-- A property of exactly one visit, checked on integers. -/
theorem existsUnique_visit {p : Visit → Prop} {q : IntVisit → Bool} {P : Plaquette}
    (hpq : ∀ v ∈ intVisits f P, p v.toVisit ↔ q v = true)
    (hq : ∃ i, q ((intVisits f P).get i) = true ∧ ∀ j, q ((intVisits f P).get j) = true → j = i) :
    ∃! i, p (visit (latticeAlong f a b h) P i) :=
  ((finCongr (loopLength_latticeAlong P)).existsUnique_congr fun i => by
    rw [visit_latticeAlong P i (i.2.trans_eq (loopLength_latticeAlong P))]
    exact hpq _ (List.getElem_mem _)).2 hq

/-- Whether the loop passes over the leg at a visit, computed from integers. -/
def intPassesOverLeg (f : Fin 3 → ℤ) (a b : ℤ) (v : IntVisit) : Bool :=
  let c := intEndVec f (lineAt f a b v).1
  intBehind a b c (intEndVec f v.2.1) v.2.2.2 || intBehind a b c v.2.2.2 (intEndVec f v.2.2.1)

/-- **The crossings of the figures.** There is a lattice where the loop of each of the three kinds
of plaquette passes under an edge at exactly one node and over the leg at exactly one node. -/
theorem exists_one_under_one_over : ∃ S : HalfSpaceLattice, ∀ k : Fin 3,
    (∃! i, S.route (visit S ((0, 0, 1), k) i) ≠ none) ∧
      ∃! i, S.PassesOverLeg (visit S ((0, 0, 1), k) i) := by
  let f : Fin 3 → ℤ := ![1, 2, 3]
  have hl : ∀ k : Fin 3, ∀ v ∈ intVisits f ((0, 0, 1), k),
      lineRight f 1 1 v (lineAt f 1 1 v) = true ∧
      let c := intEndVec f (lineAt f 1 1 v).1
      (∀ r ∈ intDet v.2.2.2 (intEndVec f v.2.1) c ::
        coneNumbers 1 1 c (intEndVec f v.2.1) v.2.2.2, QuadDecided r) ∧
      ∀ r ∈ intDet (intEndVec f v.2.2.1) v.2.2.2 c ::
        coneNumbers 1 1 c v.2.2.2 (intEndVec f v.2.2.1), QuadDecided r := by decide +kernel
  refine ⟨latticeAlong f 1 1 isGoodDirection_example, fun k => ⟨?_, ?_⟩⟩
  · refine existsUnique_visit (q := fun v => (lineAt f 1 1 v).2.2.isSome)
      (p := fun v => HalfSpaceLattice.route _ v ≠ none) (fun v hv => ?_) ?_
    · rw [(line_eq (hl k v hv).1).2.2, Option.isSome_iff_ne_none]
    · revert k
      decide +kernel
  · refine existsUnique_visit (q := intPassesOverLeg f 1 1)
      (p := fun v => HalfSpaceLattice.PassesOverLeg _ v) (fun v hv => ?_) ?_
    · obtain ⟨h0, h1, h2⟩ := hl k v hv
      rw [HalfSpaceLattice.PassesOverLeg, (line_eq h0).1, endVec_latticeAlong, endVec_latticeAlong,
        endVec_latticeAlong, intPassesOverLeg, Bool.or_eq_true]
      exact or_congr (inCone_iff_intBehind h1) (inCone_iff_intBehind h2)
    · revert k
      decide +kernel

end Crossings

end HigherFusion.WalkerWang
