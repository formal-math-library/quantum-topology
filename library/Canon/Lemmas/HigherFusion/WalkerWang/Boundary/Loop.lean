/-
The loop of a plaquette of a lattice of the half space split along an integer vector.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.Ends

/-!
# The loop of a plaquette in a lattice split along an integer vector

The visits of the loop, the leg, the cyclic order at each visit and what the loop passes under are
computed from integers and from the signs of numbers `u √2 + v √3 + w`.

## Main results

* `HigherFusion.WalkerWang.visits_latticeAlong`: the visits.
* `HigherFusion.WalkerWang.loopTable_eq`: the leg, the order and the route at each of them.
-/

namespace HigherFusion.WalkerWang

/-- A visit with an integer vector into the plaquette: node, back, forth and that vector. -/
abbrev IntVisit : Type := Node × End × End × (Fin 3 → ℤ)

/-- The visit of an integer visit. -/
def IntVisit.toVisit (v : IntVisit) : Visit := (v.1, v.2.1, v.2.2.1, fun i => (v.2.2.2 i : ℝ))

/-- The corner of a plaquette, computed from integers. -/
def intCorner (f : Fin 3 → ℤ) (p : Point) (u w : Fin 3 × Bool) : List IntVisit :=
  let i := intNodeOf f (decide (p.2.2 = 0)) u
  let j := intNodeOf f (decide (p.2.2 = 0)) w
  (List.range ((i - j) + (j - i) + 1)).map fun t =>
    let q := if i ≤ j then i + t else i - t
    (⟨p, ⟨min q (nodeCount p - 1), by have := two_lt_nodeCount p; omega⟩⟩,
      if q = i then Sum.inl u else Sum.inr (!decide (i ≤ j)),
      if q = j then Sum.inl w else Sum.inr (decide (i ≤ j)),
      fun l => axisVec u l + axisVec w l)

/-- The visits of the loop of a plaquette, computed from integers. -/
def intVisits (f : Fin 3 → ℤ) (P : Plaquette) : List IntVisit :=
  let i := P.2 + 1
  let j := P.2 + 2
  intCorner f P.1 (j, true) (i, true) ++
    intCorner f (HalfSpaceLattice.step P.1 i) (i, false) (j, true) ++
    intCorner f (HalfSpaceLattice.step (HalfSpaceLattice.step P.1 i) j) (j, false) (i, false) ++
    intCorner f (HalfSpaceLattice.step P.1 j) (i, true) (j, false)

/-- Whether three integer vectors follow each other counterclockwise as seen by the viewer. -/
def intCounterclockwise (a b : ℤ) (x y z : Fin 3 → ℤ) : Bool :=
  let s := fun x y => decide (quadSign (viewDet a b x y) = 1)
  (s x y && s y z) || (s y z && s z x) || (s z x && s x y)

/-- The numbers whose signs the cyclic order needs. -/
def orderNumbers (a b : ℤ) (x y z : Fin 3 → ℤ) : List (ℤ × ℤ × ℤ) :=
  [viewDet a b x y, viewDet a b y z, viewDet a b z x]

/-- The determinant of three integer vectors, in the form `u √2 + v √3 + w`. -/
def intDet (x y z : Fin 3 → ℤ) : ℤ × ℤ × ℤ :=
  (0, 0, x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) +
    x 2 * (y 0 * z 1 - y 1 * z 0))

/-- Whether an integer vector lies in the cone of two others and the direction to the viewer. -/
def intInCone (a b : ℤ) (q x y : Fin 3 → ℤ) : Bool :=
  decide (quadSign (viewDet a b q y) * quadSign (viewDet a b x y) = 1) &&
    decide (quadSign (viewDet a b x q) * quadSign (viewDet a b x y) = 1) &&
    decide (quadSign (intDet x y q) * quadSign (viewDet a b x y) = 1)

/-- The numbers whose signs membership in such a cone needs. -/
def coneNumbers (a b : ℤ) (q x y : Fin 3 → ℤ) : List (ℤ × ℤ × ℤ) :=
  [viewDet a b q y, viewDet a b x q, intDet x y q, viewDet a b x y]

/-- What the loop passes under, from the vectors back, forth, leg and into the plaquette. -/
def intRoute (a b : ℤ) (u w l m : Fin 3 → ℤ) : Option (Fin 3 × Bool) :=
  let c := decide (quadSign (viewDet a b u m) = 1)
  let c' := decide (quadSign (viewDet a b m w) = 1)
  if intInCone a b w u m && intInCone a b l u m then some (0, !c)
  else if intInCone a b w u m then some (1, c)
  else if intInCone a b l u m then some (2, c)
  else if intInCone a b u m w && intInCone a b l m w then some (1, !c')
  else if intInCone a b u m w then some (0, c')
  else if intInCone a b l m w then some (2, c')
  else none

/-- All numbers whose signs a visit needs. -/
def visitNumbers (a b : ℤ) (u w l m : Fin 3 → ℤ) : List (ℤ × ℤ × ℤ) :=
  orderNumbers a b u w l ++ coneNumbers a b w u m ++ coneNumbers a b l u m ++
    coneNumbers a b u m w ++ coneNumbers a b l m w

/-- At a visit with the leg `l`: whether that end is the leg and all signs are decided. -/
def visitChecked (f : Fin 3 → ℤ) (a b : ℤ) (v : IntVisit) (l : End) : Bool :=
  decide (intEnds f (decide (v.1.1.2.2 = 0)) v.1.2 \ {v.2.1, v.2.2.1} = {l}) &&
    (visitNumbers a b (intEndVec f v.2.1) (intEndVec f v.2.2.1) (intEndVec f l) v.2.2.2).all
      fun q => decide (QuadDecided q)

/-- One line of the table of a loop: leg, order and route. -/
abbrev LoopLine : Type := End × Bool × Option (Fin 3 × Bool)

/-- Whether a line is right for a visit. -/
def lineRight (f : Fin 3 → ℤ) (a b : ℤ) (v : IntVisit) (r : LoopLine) : Bool :=
  visitChecked f a b v r.1 &&
    decide (intCounterclockwise a b (intEndVec f v.2.1) (intEndVec f v.2.2.1) (intEndVec f r.1) =
        r.2.1) &&
    decide (intRoute a b (intEndVec f v.2.1) (intEndVec f v.2.2.1) (intEndVec f r.1) v.2.2.2 =
        r.2.2)

variable {f : Fin 3 → ℤ} {a b : ℤ} {h : IsGoodDirection f a b}

/-- The visits of the loop of a plaquette. -/
theorem visits_latticeAlong (P : Plaquette) :
    (latticeAlong f a b h).visits P = (intVisits f P).map IntVisit.toVisit := by
  have key : ∀ p u w, (latticeAlong f a b h).cornerVisits p u w =
      (intCorner f p u w).map IntVisit.toVisit := fun p u w => by
    simp only [HalfSpaceLattice.cornerVisits, intCorner, nodeOf_latticeAlong, List.map_map]
    exact List.map_congr_left fun t _ => by simp [IntVisit.toVisit, Function.comp]
  simp only [HalfSpaceLattice.visits, intVisits, key, List.map_append]

/-- The cyclic order, by signs. -/
theorem isCounterclockwise_iff {x y z : Fin 3 → ℤ}
    (hd : ∀ q ∈ orderNumbers a b x y z, QuadDecided q) :
    (latticeAlong f a b h).IsCounterclockwise (fun i => x i) (fun i => y i) (fun i => z i) ↔
      intCounterclockwise a b x y z = true := by
  simp only [orderNumbers, List.forall_mem_cons] at hd
  simp only [HalfSpaceLattice.IsCounterclockwise, latticeAlong, intCounterclockwise,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ← quadValue_pos_iff hd.1,
    ← quadValue_pos_iff hd.2.1, ← quadValue_pos_iff hd.2.2.1, quadValue_viewDet, or_assoc]

/-- Membership in a cone, by signs. -/
theorem inCone_iff {q x y : Fin 3 → ℤ} (hd : ∀ r ∈ coneNumbers a b q x y, QuadDecided r) :
    HalfSpaceLattice.InCone (fun i => q i) (fun i => x i) (fun i => y i)
      (-(latticeAlong f a b h).n) ↔ intInCone a b q x y = true := by
  simp only [coneNumbers, List.forall_mem_cons] at hd
  have hi : quadValue (intDet x y q) =
      det3 (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) (fun i => (q i : ℝ)) := by
    simp [quadValue, intDet, det3]
  simp only [HalfSpaceLattice.InCone, latticeAlong, intInCone, Bool.and_eq_true,
    decide_eq_true_eq, ← quadValue_mul_pos_iff hd.1 hd.2.2.2.1,
    ← quadValue_mul_pos_iff hd.2.1 hd.2.2.2.1, ← quadValue_mul_pos_iff hd.2.2.1 hd.2.2.2.1,
    quadValue_viewDet, hi, and_assoc]

/-- Leg, order and route at a visit, from a right line. -/
theorem line_eq {v : IntVisit} {r : LoopLine} (hr : lineRight f a b v r = true) :
    (latticeAlong f a b h).leg v.toVisit = r.1 ∧
      ((latticeAlong f a b h).IsCounterclockwise ((latticeAlong f a b h).endVec v.toVisit.back)
          ((latticeAlong f a b h).endVec v.toVisit.forth)
          ((latticeAlong f a b h).endVec ((latticeAlong f a b h).leg v.toVisit)) ↔ r.2.1 = true) ∧
      (latticeAlong f a b h).route v.toVisit = r.2.2 := by
  obtain ⟨x, u, w, m⟩ := v
  obtain ⟨l, o, t⟩ := r
  simp only [lineRight, visitChecked, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr
  obtain ⟨⟨⟨hl, hall⟩, ho⟩, ht⟩ := hr
  set S := latticeAlong f a b h with hS
  have hmem : ∀ e, (e ∈ S.ends x ∧ e ≠ u ∧ e ≠ w) ↔ e = l := fun e => by
    rw [ends_latticeAlong]
    have := Finset.ext_iff.1 hl e
    simpa [and_assoc] using this
  have hleg : S.leg (IntVisit.toVisit (x, u, w, m)) = l := by
    unfold HalfSpaceLattice.leg
    split_ifs with hex
    · exact (hmem _).1 hex.choose_spec
    · exact absurd ⟨l, (hmem l).2 rfl⟩ hex
  have hq : ∀ q ∈ visitNumbers a b (intEndVec f u) (intEndVec f w) (intEndVec f l) m,
      QuadDecided q := hall
  simp only [visitNumbers, List.forall_mem_append, and_assoc] at hq
  obtain ⟨h0, h1, h2, h3, h4⟩ := hq
  refine ⟨hleg, ?_, ?_⟩
  · simp only [S, IntVisit.toVisit] at hleg ⊢
    rw [hleg]
    simp only [endVec_latticeAlong]
    rw [isCounterclockwise_iff h0, ho]
  · have hc : ∀ {y z : Fin 3 → ℤ}, QuadDecided (viewDet a b y z) →
        (0 < det3 (fun i => (y i : ℝ)) (fun i => (z i : ℝ)) (-S.n) ↔
          quadSign (viewDet a b y z) = 1) := fun hd => by
      rw [← quadValue_pos_iff hd, quadValue_viewDet]
      rfl
    simp only [S, IntVisit.toVisit] at hleg ⊢
    simp only [HalfSpaceLattice.route, hleg, endVec_latticeAlong, inCone_iff h1, inCone_iff h2,
      inCone_iff h3, inCone_iff h4]
    rw [← ht, intRoute]
    have hc1 := hc (y := intEndVec f u) (z := m) (h1 _ (by simp [coneNumbers]))
    have hc2 := hc (y := m) (z := intEndVec f w) (h3 _ (by simp [coneNumbers]))
    simp only [S] at hc1 hc2
    simp only [hc1, hc2, Bool.and_eq_true]

/-- A visit is the visit of the integer visit with the same number. -/
theorem visit_latticeAlong (P : Plaquette) (i : Fin (loopLength (latticeAlong f a b h) P))
    (hi : (i : ℕ) < (intVisits f P).length) :
    visit (latticeAlong f a b h) P i = IntVisit.toVisit ((intVisits f P)[(i : ℕ)]) := by
  have key : ∀ (L : List Visit) (hL : L = (intVisits f P).map IntVisit.toVisit)
      (j : Fin L.length) (hj : (j : ℕ) < (intVisits f P).length),
      L.get j = IntVisit.toVisit ((intVisits f P)[(j : ℕ)]) := by
    rintro L rfl j hj
    simp
  exact key _ (visits_latticeAlong P) i hi

/-- The length of a loop. -/
theorem loopLength_latticeAlong (P : Plaquette) :
    loopLength (latticeAlong f a b h) P = (intVisits f P).length := by
  rw [loopLength, visits_latticeAlong, List.length_map]

/-- The table of a loop: leg, order and route at each visit. -/
theorem loopTable_eq (P : Plaquette) (L : List LoopLine)
    (hlen : (intVisits f P).length = L.length)
    (hL : ∀ p ∈ (intVisits f P).zip L, lineRight f a b p.1 p.2 = true)
    (i : Fin (loopLength (latticeAlong f a b h) P)) :
    ∃ hi : (i : ℕ) < L.length,
      (latticeAlong f a b h).leg (visit (latticeAlong f a b h) P i) = L[(i : ℕ)].1 ∧
        visitOri (latticeAlong f a b h) P i = L[(i : ℕ)].2.1 ∧
        (latticeAlong f a b h).route (visit (latticeAlong f a b h) P i) = L[(i : ℕ)].2.2 := by
  have hi : (i : ℕ) < (intVisits f P).length := i.isLt.trans_eq (loopLength_latticeAlong P)
  have hiL : (i : ℕ) < L.length := hi.trans_eq hlen
  have hz : ((intVisits f P)[(i : ℕ)], L[(i : ℕ)]) ∈ (intVisits f P).zip L :=
    List.mem_iff_getElem.2 ⟨i, by rw [List.length_zip, ← hlen, min_self]; exact hi,
      List.getElem_zip⟩
  have hline := hL _ hz
  simp only at hline
  obtain ⟨h1, h2, h3⟩ := line_eq (h := h) hline
  have hv := visit_latticeAlong (h := h) P i hi
  refine ⟨hiL, ?_, ?_, ?_⟩
  · rw [hv, h1]
  · simp only [visitOri]
    classical
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hv]
    exact h2
  · rw [hv, h3]

end HigherFusion.WalkerWang
