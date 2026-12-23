/-
Finite charts of the links of vertices in space.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.RightHanded
import Canon.Lemmas.LinkPoly.FoamEvaluation.FiniteCheck
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# Link charts

The link of a vertex is a finite graph, and the cyclic orders make it a drawn one.  A chart of it
lists its points, its arcs and, at every point, the turn from one arc end to the next.  When a
triangulation in space follows the right-hand rule, a chart that reproduces the right-hand order
at every point with three arcs computes both laws of a foam at the vertex.

* `GlFoam.LinkChart`, `GlFoam.LinkChart.graph`, `GlFoam.LinkChart.Region`: charts, their graphs
  and their regions.
* `GlFoam.LinkChart.IsSound`: the turn runs once round the arc ends at every point.
* `GlFoam.LinkChart.RegionCheck`, `GlFoam.LinkChart.InteriorCheck`: criteria that are quick to
  decide, found by going along the borders of the regions.
* `GlFoam.LinkChart.IsChartAt`: the chart is one of the link of a vertex.
* `GlFoam.LinkChart.IsChartAt.isInteriorLink`, `GlFoam.LinkChart.IsChartAt.isBoundaryLink`,
  `GlFoam.LinkChart.IsChartAt.isCompatibleAt`: the laws read off the chart.
* `GlFoam.LinkChart.IsChartAt.isCompatibleAt_of_apex`: the same for orders read at other points.
-/

namespace GlFoam

open Triangulation

/-- The points and arcs of a drawn graph: the point of each arc end and the arc end met next at
the same point. -/
structure LinkChart (N A : Type) where
  /-- The point of an arc end. -/
  node : A × Bool → N
  /-- The next arc end at the same point. -/
  turn : A × Bool → A × Bool

namespace LinkChart

variable {N A : Type} (C : LinkChart N A)

/-- The other end of an arc. -/
def opposite (x : A × Bool) : A × Bool := (x.1, !x.2)

/-- The graph of a chart. -/
def graph : SimpleGraph N :=
  SimpleGraph.fromRel fun m n => ∃ a, C.node (a, true) = m ∧ C.node (a, false) = n

/-- Along the border of a region: across an arc and on to the next one. -/
def Step (x y : A × Bool) : Prop := y = C.turn (opposite x)

/-- The regions cut out by the graph of a chart. -/
abbrev Region : Type := Quot C.Step

variable [Fintype A] [DecidableEq N] [DecidableEq A]

/-- The arc ends at the point of a given one. -/
def endsWith (x : A × Bool) : Finset (A × Bool) :=
  Finset.univ.filter fun y => C.node y = C.node x

instance : DecidableRel C.Step := fun x y => inferInstanceAs (Decidable (y = C.turn (opposite x)))

instance : DecidableRel C.graph.Adj := fun m n =>
  inferInstanceAs (Decidable (m ≠ n ∧ ((∃ a, C.node (a, true) = m ∧ C.node (a, false) = n) ∨
    ∃ a, C.node (a, true) = n ∧ C.node (a, false) = m)))

/-- An arc joins two points, no point has more than three arc ends and the turn runs once round
those at each point. -/
def IsSound : Prop :=
  ∀ x, C.node (opposite x) ≠ C.node x ∧
    C.endsWith x = {x, C.turn x, C.turn (C.turn x)} ∧
    ((C.endsWith x).card = 1 ∨
      C.turn x ≠ x ∧ ((C.endsWith x).card = 2 ∨ (C.endsWith x).card = 3))

instance : Decidable C.IsSound :=
  inferInstanceAs (Decidable (∀ x, C.node (opposite x) ≠ C.node x ∧
    C.endsWith x = {x, C.turn x, C.turn (C.turn x)} ∧
    ((C.endsWith x).card = 1 ∨
      C.turn x ≠ x ∧ ((C.endsWith x).card = 2 ∨ (C.endsWith x).card = 3))))

/-- The successor of an arc end along the border of its region. -/
def next (x : A × Bool) : A × Bool := C.turn (opposite x)

/-- The least code on the border from an arc end on for `k` steps. -/
def least (code : A × Bool → ℕ) : ℕ → A × Bool → ℕ
  | 0, x => code x
  | k + 1, x => min (code x) (least code k (C.next x))

/-- The least code is taken on the border and there is an arc end of that code in the region. -/
theorem exists_least (code : A × Bool → ℕ) (k : ℕ) (x : A × Bool) :
    ∃ y, code y = C.least code k x ∧ Quot.mk C.Step x = Quot.mk C.Step y := by
  induction k generalizing x with
  | zero => exact ⟨x, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨y, hy, hq⟩ := ih (C.next x)
    rcases le_total (code x) (C.least code k (C.next x)) with hle | hle
    · exact ⟨x, (min_eq_left hle).symm, rfl⟩
    · exact ⟨y, hy.trans (min_eq_right hle).symm,
        (Quot.sound (r := C.Step) (a := x) (b := C.next x) rfl).trans hq⟩

/-- A count of the regions by the least codes on their borders. -/
def RegionCheck [Fintype N] (code : A × Bool → ℕ) (k : ℕ) : Prop :=
  (∀ x, C.least code k (C.next x) = C.least code k x) ∧
    (Finset.univ.filter fun x => code x = C.least code k x).card + Fintype.card N =
      Fintype.card A + 2

instance [Fintype N] (code : A × Bool → ℕ) (k : ℕ) : Decidable (C.RegionCheck code k) :=
  inferInstanceAs (Decidable ((∀ x, C.least code k (C.next x) = C.least code k x) ∧
    (Finset.univ.filter fun x => code x = C.least code k x).card + Fintype.card N =
      Fintype.card A + 2))

/-- The count of regions of the check is right. -/
theorem RegionCheck.count [Fintype N] {code : A × Bool → ℕ} {k : ℕ}
    (hcode : Function.Injective code) (h : C.RegionCheck code k) :
    Nat.card C.Region + Fintype.card N = Fintype.card A + 2 := by
  obtain ⟨hinv, hcount⟩ := h
  have hlow : ∀ x y, C.Step x y → C.least code k x = C.least code k y := fun x y hxy => by
    rw [hxy]
    exact (hinv x).symm
  let f : C.Region → {x // code x = C.least code k x} := Quot.lift
    (fun x => ⟨(C.exists_least code k x).choose, by
      obtain ⟨h1, h2⟩ := (C.exists_least code k x).choose_spec
      rw [h1]
      exact congrArg (Quot.lift (C.least code k) hlow) h2⟩)
    fun x y hxy => Subtype.ext (hcode (by
      rw [(C.exists_least code k x).choose_spec.1, (C.exists_least code k y).choose_spec.1,
        hlow x y hxy]))
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x⟩ ⟨y⟩ hxy
      have := congrArg Subtype.val hxy
      exact (C.exists_least code k x).choose_spec.2.trans
        ((congrArg (Quot.mk C.Step) this).trans (C.exists_least code k y).choose_spec.2.symm)
    · rintro ⟨x, hx⟩
      exact ⟨Quot.mk _ x,
        Subtype.ext (hcode ((C.exists_least code k x).choose_spec.1.trans hx.symm))⟩
  rw [Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_subtype, hcount]

/-- Whether the border of a region runs from `y` to `x` within `k` steps without meeting the arc of
`x` before. -/
def returns : ℕ → A × Bool → A × Bool → Bool
  | 0, _, _ => false
  | k + 1, x, y => decide (y = x) || (!decide (y.1 = x.1) && returns k x (C.next y))

omit [Fintype A] [DecidableEq N] in
/-- A border that returns comes back after some number of steps. -/
theorem exists_iterate_of_returns {k : ℕ} {x y : A × Bool} (h : C.returns k x y = true) :
    ∃ j < k, C.next^[j] y = x ∧ ∀ i < j, (C.next^[i] y).1 ≠ x.1 := by
  induction k generalizing y with
  | zero => cases h
  | succ k ih =>
    simp only [returns, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    rcases h with h | ⟨hne, h⟩
    · exact ⟨0, k.succ_pos, h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · obtain ⟨j, hj, he, hi⟩ := ih h
      refine ⟨j + 1, Nat.succ_lt_succ hj, he, fun i hlt => ?_⟩
      cases i with
      | zero => exact hne
      | succ i => exact hi i (Nat.lt_of_succ_lt_succ hlt)

/-- The point where the straight run from an arc end first meets a third arc end, within `k`
steps. -/
def runEnd : ℕ → A × Bool → N
  | 0, z => C.node (opposite z)
  | k + 1, z =>
    if C.turn (C.turn (opposite z)) = opposite z then runEnd k (C.next z) else C.node (opposite z)

omit [Fintype A] [DecidableEq N] in
/-- A straight run passes through points with two arc ends only. -/
theorem exists_iterate_runEnd (k : ℕ) (z : A × Bool) :
    ∃ j ≤ k, C.node (opposite (C.next^[j] z)) = C.runEnd k z ∧
      ∀ i < j, C.turn (C.turn (opposite (C.next^[i] z))) = opposite (C.next^[i] z) := by
  induction k generalizing z with
  | zero => exact ⟨0, le_rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    by_cases h : C.turn (C.turn (opposite z)) = opposite z
    · obtain ⟨j, hj, he, hi⟩ := ih (C.next z)
      refine ⟨j + 1, Nat.succ_le_succ hj, by rw [runEnd, if_pos h]; exact he, fun i hlt => ?_⟩
      cases i with
      | zero => exact h
      | succ i => exact hi i (Nat.lt_of_succ_lt_succ hlt)
    · exact ⟨0, Nat.zero_le _, by rw [runEnd, if_neg h]; rfl,
        fun i hi => absurd hi (Nat.not_lt_zero i)⟩

/-- Whether the border from an arc end on passes a point within `k` steps. -/
def meets (n : N) : ℕ → A × Bool → Bool
  | 0, _ => false
  | k + 1, x => decide (C.node x = n) || meets n k (C.next x)

/-- A criterion for an interior link, for a chart with an arc at every point: the turn runs once
round the arc ends at each point, each arc borders a region with the root on its border, the graph
is simple with two or three arc ends at each point, each arc has two regions beside it, there are
no, two or four branch points, and between any two of them there is a straight run through points
with two arc ends. -/
def InteriorCheck (root : N) (m : ℕ) : Prop :=
  C.IsSound ∧ (∀ x, C.meets root m x = true ∨ C.meets root m (opposite x) = true) ∧
    (∀ x, C.turn x ≠ x ∧ (C.turn (C.turn x) = x ∨ C.turn (C.turn (C.turn x)) = x) ∧
      C.node (opposite (C.turn x)) ≠ C.node (opposite x)) ∧
    (∀ x, C.returns m x (C.next x) = true) ∧
    ((Finset.univ.filter fun x => C.turn (C.turn x) ≠ x).image C.node).card ∈ [0, 2, 4] ∧
    ∀ n ∈ (Finset.univ.filter fun x => C.turn (C.turn x) ≠ x).image C.node,
      ∀ x, C.turn (C.turn x) ≠ x → n = C.node x ∨ n = C.runEnd m x ∨
        n = C.runEnd m (C.turn x) ∨ n = C.runEnd m (C.turn (C.turn x))

instance (root : N) (m : ℕ) : Decidable (C.InteriorCheck root m) :=
  inferInstanceAs (Decidable (_ ∧ _))

omit [Fintype A] [DecidableEq N] [DecidableEq A] in
/-- The two points of an arc are joined. -/
theorem graph_adj (x : A × Bool) (hne : C.node (opposite x) ≠ C.node x) :
    C.graph.Adj (C.node x) (C.node (opposite x)) := by
  obtain ⟨a, _ | _⟩ := x
  · exact ⟨hne.symm, Or.inr ⟨a, rfl, rfl⟩⟩
  · exact ⟨hne.symm, Or.inl ⟨a, rfl, rfl⟩⟩

omit [Fintype A] [DecidableEq N] [DecidableEq A] in
/-- An arc is the one between its points. -/
theorem exists_end_of_adj {m n : N} (h : C.graph.Adj m n) :
    ∃ x, C.node x = m ∧ C.node (opposite x) = n := by
  rcases h.2 with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
  · exact ⟨(a, true), h1, h2⟩
  · exact ⟨(a, false), h2, h1⟩

/-- The check gives an interior link. -/
theorem InteriorCheck.isInteriorLink {root : N} {m : ℕ} (hsurj : ∀ n, ∃ x, C.node x = n)
    (h : C.InteriorCheck root m) : IsInteriorLink C.graph := by
  classical
  obtain ⟨hC, hconn, hturn, hloop, hbr, hrun⟩ := h
  have hmem : ∀ x y, C.node y = C.node x ↔ y = x ∨ y = C.turn x ∨ y = C.turn (C.turn x) := by
    intro x y
    have := congrArg (y ∈ ·) (hC x).2.1
    simpa [endsWith] using this
  have hcard : ∀ x, (C.endsWith x).card = if C.turn (C.turn x) = x then 2 else 3 := by
    intro x
    rw [(hC x).2.1]
    split_ifs with h
    · rw [h, Finset.pair_comm, Finset.insert_eq_of_mem (by simp),
        Finset.card_pair (hturn x).1.symm]
    · rw [Finset.card_insert_of_notMem (by simp [Ne.symm (hturn x).1, Ne.symm h]),
        Finset.card_pair (hturn (C.turn x)).1.symm]
  have hthree : ∀ x y, C.node x = C.node y → C.turn (C.turn x) = x → C.turn (C.turn y) = y := by
    intro x y h hx
    have := hcard y
    rw [← show C.endsWith x = C.endsWith y by simp [endsWith, h], hcard, if_pos hx] at this
    exact of_not_not fun hy => by simp [hy] at this
  have hsimple : ∀ x y, C.node x = C.node y → C.node (opposite x) = C.node (opposite y) →
      x = y := by
    intro x y h1 h2
    rcases (hmem x y).1 h1.symm with rfl | rfl | rfl
    · rfl
    · exact absurd h2.symm (hturn x).2.2
    · refine (hturn x).2.1.elim Eq.symm fun h3 => absurd h2 ?_
      have := (hturn (C.turn (C.turn x))).2.2
      rwa [h3] at this
  have hnode : ∀ x, C.node (C.next x) = C.node (opposite x) := fun x =>
    (hmem _ _).2 (Or.inr (Or.inl rfl))
  have hnb : ∀ x, (C.graph.neighborSet (C.node x)).ncard = (C.endsWith x).card := by
    intro x
    rw [← Set.ncard_coe_finset]
    refine (Set.ncard_congr (fun y _ => C.node (opposite y)) ?_ ?_ ?_).symm
    · intro y hy
      simp only [endsWith, Finset.coe_filter, Finset.mem_univ, true_and] at hy
      rw [SimpleGraph.mem_neighborSet, ← show C.node y = C.node x from hy]
      exact C.graph_adj y (hC y).1
    · intro y z hy hz e
      simp only [endsWith, Finset.coe_filter, Finset.mem_univ, true_and] at hy hz
      exact hsimple y z (hy.trans hz.symm) e
    · intro n hn
      obtain ⟨y, h1, h2⟩ := C.exists_end_of_adj hn
      exact ⟨y, by simp [endsWith, h1], h2⟩
  have hbranch : branchPoints C.graph =
      ↑((Finset.univ.filter fun x => C.turn (C.turn x) ≠ x).image C.node) := by
    ext n
    obtain ⟨x, rfl⟩ := hsurj n
    simp only [branchPoints, Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter,
      Finset.mem_univ, true_and, Set.mem_image, hnb, hcard]
    refine ⟨fun h => ⟨x, fun hx => by simp [hx] at h, rfl⟩, ?_⟩
    rintro ⟨y, hy, h⟩
    exact if_neg fun hx => hy (hthree x y h.symm hx)
  refine ⟨?_, fun n => ?_, ?_, ?_, ?_⟩
  · have hmeets : ∀ k x, C.meets root k x = true → C.graph.Reachable (C.node x) root := by
      intro k
      induction k with
      | zero => exact fun x h => nomatch h
      | succ k ih =>
        intro x h
        rcases Bool.or_eq_true _ _ ▸ h with h | h
        · exact of_decide_eq_true h ▸ SimpleGraph.Reachable.refl _
        · exact (C.graph_adj x (hC x).1).reachable.trans (hnode x ▸ ih _ h)
    have hroot : ∀ n, C.graph.Reachable n root := by
      intro n
      obtain ⟨x, rfl⟩ := hsurj n
      exact (hconn x).elim (hmeets m x) fun h =>
        (C.graph_adj x (hC x).1).reachable.trans (hmeets m _ h)
    have : Nonempty N := ⟨root⟩
    exact SimpleGraph.Connected.mk fun a b => (hroot a).trans (hroot b).symm
  · obtain ⟨x, rfl⟩ := hsurj n
    rw [hnb, hcard]
    exact (ite_eq_or_eq _ _ _)
  · intro e he
    induction e with
    | h p q =>
      obtain ⟨x, rfl, rfl⟩ := C.exists_end_of_adj he
      rw [SimpleGraph.isBridge_iff, not_not]
      obtain ⟨j, -, hj, hne⟩ := C.exists_iterate_of_returns (hloop x)
      suffices ∀ i ≤ j, (C.graph.deleteEdges {s(C.node x, C.node (opposite x))}).Reachable
          (C.node (C.next x)) (C.node (C.next^[i] (C.next x))) by
        have := this j le_rfl
        rw [hj, hnode] at this
        exact this.symm
      intro i hi
      induction i with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ i ih =>
        refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
        rw [Function.iterate_succ_apply' C.next i, hnode]
        set y := C.next^[i] (C.next x) with hy
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨C.graph_adj y (hC y).1, fun hc => hne i hi ?_⟩
        change y.1 = x.1
        rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hc) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hsimple y x h1 h2]
        · have hop : opposite (opposite x) = x := by simp [opposite]
          rw [hsimple y (opposite x) h1 (by rw [hop]; exact h2)]
          rfl
  · rw [hbranch, Set.ncard_coe_finset]
    simpa using hbr
  · rw [hbranch]
    intro u hu w hw huw
    simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image] at hu
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨z, hz, hend⟩ : ∃ z, C.node z = C.node x ∧ C.runEnd m z = w := by
      rcases hrun w hw x hx with h | h | h | h
      exacts [absurd h.symm huw, ⟨x, rfl, h.symm⟩, ⟨_, (hmem x _).2 (by simp), h.symm⟩,
        ⟨_, (hmem x _).2 (by simp), h.symm⟩]
    obtain ⟨j, -, hj, hmid⟩ := C.exists_iterate_runEnd m z
    rw [hend] at hj
    have key : ∀ i ≤ j, ∃ p : C.graph.Walk (C.node x) (C.node (opposite (C.next^[i] z))),
        ∀ n ∈ p.support, (∃ q, C.turn (C.turn q) ≠ q ∧ C.node q = n) →
          n = C.node x ∨ n = C.node (opposite (C.next^[i] z)) := by
      intro i hi
      induction i with
      | zero =>
        refine ⟨((C.graph_adj z (hC z).1).toWalk).copy hz rfl, fun n hn _ => ?_⟩
        simpa [hz] using hn
      | succ i ih =>
        obtain ⟨p, hp⟩ := ih (by omega)
        have hadj : C.graph.Adj (C.node (opposite (C.next^[i] z)))
            (C.node (opposite (C.next^[i + 1] z))) := by
          rw [Function.iterate_succ_apply' C.next i, ← hnode (C.next^[i] z)]
          exact C.graph_adj _ (hC _).1
        refine ⟨p.concat hadj, fun n hn hb => ?_⟩
        rw [SimpleGraph.Walk.support_concat] at hn
        simp only [List.mem_append, List.mem_singleton] at hn
        rcases hn with hn | hn
        · refine (hp n hn hb).imp_right fun e => absurd hb ?_
          rintro ⟨q, hq, h3⟩
          exact hq (hthree _ q (e.symm.trans h3.symm) (hmid i hi))
        · exact Or.inr hn
    obtain ⟨p, hp⟩ := key j le_rfl
    refine ⟨p.copy rfl hj, fun n hn hb => ?_⟩
    rw [SimpleGraph.Walk.support_copy] at hn
    simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image] at hb
    exact hj ▸ hp n hn hb

variable {T : ℕ}

/-- The chart is one of the link of the vertex `v`: `place` puts its points at the neighbours and
`tri` its arcs at the triangles at `v`. -/
structure IsChartAt (vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ) (v : (ℝ × ℝ) × ℝ)
    (place : N → (ℝ × ℝ) × ℝ) (tri : A → Fin T) : Prop where
  node_surjective : Function.Surjective C.node
  place_injective : Function.Injective place
  place_ne : ∀ n, place n ≠ v
  tri_injective : Function.Injective tri
  range_tri : ∀ a, Set.range (vertex (tri a)) =
    {v, place (C.node (a, true)), place (C.node (a, false))}
  exhaust : ∀ t, v ∈ Set.range (vertex t) → t ∈ Set.range tri

namespace IsChartAt

variable {C} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ} {v : (ℝ × ℝ) × ℝ}
  {place : N → (ℝ × ℝ) × ℝ} {tri : A → Fin T} (h : C.IsChartAt vertex v place tri)

include h

omit [Fintype A] [DecidableEq N] [DecidableEq A] in
/-- An arc end is a point of its triangle. -/
theorem mem_range (x : A × Bool) :
    v ∈ Set.range (vertex (tri x.1)) ∧ place (C.node x) ∈ Set.range (vertex (tri x.1)) := by
  obtain ⟨a, _ | _⟩ := x <;> rw [h.range_tri] <;> simp

omit [Fintype A] [DecidableEq N] [DecidableEq A] in
/-- The points of the triangle of an arc among the neighbours. -/
theorem node_of_mem {a : A} {n : N} (hn : place n ∈ Set.range (vertex (tri a))) :
    ∃ b, C.node (a, b) = n := by
  rw [h.range_tri] at hn
  rcases hn with hn | hn | hn
  · exact absurd hn (h.place_ne n)
  · exact ⟨true, (h.place_injective hn).symm⟩
  · exact ⟨false, (h.place_injective hn).symm⟩

omit [Fintype A] [DecidableEq N] [DecidableEq A] in
/-- The neighbours of the vertex. -/
theorem neighbours_eq (hinj : ∀ t, Function.Injective (vertex t)) :
    neighbours vertex v = Set.range place := by
  ext w
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨hv, hw⟩ := mem_range_of_edge hs
    have hne : w ≠ v := by
      intro e
      subst e
      rcases Sym2.eq_iff.1 hs with ⟨p, q⟩ | ⟨p, q⟩ <;>
        exact absurd (hinj s.1 (p.trans q.symm)) (by omega)
    obtain ⟨a, ha⟩ := h.exhaust s.1 hv
    rw [← ha, h.range_tri] at hw
    rcases hw with hw | hw | hw
    · exact absurd hw hne
    · exact ⟨_, hw.symm⟩
    · exact ⟨_, hw.symm⟩
  · rintro ⟨n, rfl⟩
    obtain ⟨x, rfl⟩ := h.node_surjective n
    obtain ⟨hv, hw⟩ := h.mem_range x
    obtain ⟨k, hk⟩ := exists_side hv hw (h.place_ne _).symm
    exact ⟨(_, k), hk⟩

omit [Fintype A] [DecidableEq N] [DecidableEq A] in
/-- The link of the vertex is the graph of the chart. -/
theorem exists_link_iso (hinj : ∀ t, Function.Injective (vertex t)) :
    Nonempty (C.graph ≃g linkGraph vertex v) := by
  let f : N ≃ neighbours vertex v :=
    (Equiv.ofInjective place h.place_injective).trans
      (Equiv.setCongr (h.neighbours_eq hinj).symm)
  have hf : ∀ n, (f n : (ℝ × ℝ) × ℝ) = place n := fun n => rfl
  refine ⟨⟨f, fun {m n} => ?_⟩⟩
  show (f m ≠ f n ∧ _) ↔ C.graph.Adj m n
  rw [f.injective.ne_iff, graph, SimpleGraph.fromRel_adj, hf, hf]
  refine and_congr_right fun hne => ⟨?_, ?_⟩
  · rintro ⟨t, hv, hm, hn⟩
    obtain ⟨a, rfl⟩ := h.exhaust t hv
    obtain ⟨b, rfl⟩ := h.node_of_mem hm
    obtain ⟨b', rfl⟩ := h.node_of_mem hn
    cases b <;> cases b'
    · exact absurd rfl hne
    · exact Or.inr ⟨a, rfl, rfl⟩
    · exact Or.inl ⟨a, rfl, rfl⟩
    · exact absurd rfl hne
  · rintro (⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩)
    · exact ⟨tri a, (h.mem_range (a, true)).1, (h.mem_range (a, true)).2,
        (h.mem_range (a, false)).2⟩
    · exact ⟨tri a, (h.mem_range (a, true)).1, (h.mem_range (a, false)).2,
        (h.mem_range (a, true)).2⟩

omit [Fintype A] [DecidableEq N] [DecidableEq A] in
/-- An interior link read off a chart. -/
theorem isInteriorLink (hinj : ∀ t, Function.Injective (vertex t))
    (hC : IsInteriorLink C.graph) : IsInteriorLink (linkGraph vertex v) := by
  obtain ⟨f⟩ := h.exists_link_iso hinj
  exact hC.of_iso f

omit [Fintype A] [DecidableEq N] [DecidableEq A] in
/-- A boundary link read off a chart. -/
theorem isBoundaryLink (hinj : ∀ t, Function.Injective (vertex t))
    (hC : IsBoundaryLink C.graph) : IsBoundaryLink (linkGraph vertex v) := by
  obtain ⟨f⟩ := h.exists_link_iso hinj
  exact hC.of_iso f

/-- Compatibility read off a chart that shows the cyclic order at every point with three arc ends;
`apexAt` reads the points of the order off the arc ends. -/
theorem isCompatibleAt_of_apex [Fintype N] {next : Fin T × Fin 3 → Fin T × Fin 3}
    {apex : Fin T × Fin 3 → (ℝ × ℝ) × ℝ} (hnext : IsOrdered vertex apex next) (hC : C.IsSound)
    (hcount : Nat.card C.Region + Fintype.card N = Fintype.card A + 2)
    (apexAt : A × Bool → (ℝ × ℝ) × ℝ)
    (hapexAt : ∀ x s, (C.endsWith x).card = 3 → s.1 = tri x.1 →
      edge vertex s = s(v, place (C.node x)) →
      vertex s.1 (s.2 + 2) = place (C.node (opposite x)) → apex s = apexAt x)
    (horder : ∀ x, (C.endsWith x).card = 3 →
      RightHandOrder (place (C.node x) - v) (apexAt x - v) (apexAt (C.turn x) - v)
        (apexAt (C.turn (C.turn x)) - v)) :
    IsCompatibleAt vertex next v := by
  classical
  have hinj := hnext.vertex_injective
  have hop : ∀ x : A × Bool, opposite (opposite x) = x := fun ⟨a, b⟩ => by simp [opposite]
  choose D hD1 hD2 hD3 using fun x : A × Bool =>
    exists_dart (h.mem_range x).1 (h.mem_range x).2 (h.place_ne _).symm
  let ψ : A × Bool → {d : (Fin T × Fin 3) × Bool // dartPoint vertex d = v} :=
    fun x => ⟨D x, hD2 x⟩
  have hDinj : Function.Injective D := by
    intro x y e
    have ea : x.1 = y.1 := h.tri_injective (by rw [← hD1 x, e, hD1 y])
    have en : C.node x = C.node y := h.place_injective
      (Sym2.congr_right.1 ((hD3 x).symm.trans (e ▸ hD3 y)))
    by_contra hne
    have : y = opposite x := by
      obtain ⟨a, b⟩ := x
      obtain ⟨a', b'⟩ := y
      obtain rfl : a = a' := ea
      cases b <;> cases b' <;> simp_all [opposite]
    exact (hC x).1 (by rw [← this, en])
  have hψ : Function.Bijective ψ := by
    refine ⟨fun x y e => hDinj (congrArg Subtype.val e), ?_⟩
    rintro ⟨⟨s, b⟩, hd⟩
    obtain ⟨w, hw⟩ : ∃ w, edge vertex s = s(v, w) := by
      cases b
      · exact ⟨_, by rw [← hd]; exact Sym2.eq_swap⟩
      · exact ⟨_, by rw [← hd]; rfl⟩
    obtain ⟨hv, hwr⟩ := mem_range_of_edge hw
    obtain ⟨a, ha⟩ := h.exhaust s.1 hv
    obtain ⟨n, rfl⟩ : w ∈ Set.range place := h.neighbours_eq hinj ▸ ⟨s, hw⟩
    rw [← ha] at hwr
    obtain ⟨b', rfl⟩ := h.node_of_mem hwr
    exact ⟨(a, b'), Subtype.ext (dart_unique hinj ((hD1 _).trans ha)
      ((hD2 _).trans hd.symm) ((hD3 _).trans hw.symm))⟩
  have hrange : ∀ x, Set.range (vertex (tri x.1)) =
      {v, place (C.node x), place (C.node (opposite x))} := by
    rintro ⟨a, _ | _⟩
    · rw [h.range_tri, Set.pair_comm]; rfl
    · rw [h.range_tri]; rfl
  have hoc : ∀ x, otherCorner (D x) = D (opposite x) := by
    intro x
    obtain ⟨o1, o2, o3⟩ := edge_otherCorner hinj (hD2 x) (hD3 x)
      ((congrArg (fun t => Set.range (vertex t)) (hD1 x)).trans (hrange x))
    refine dart_unique hinj (o1.trans ((hD1 x).trans (hD1 (opposite x)).symm))
      (o2.trans (hD2 _).symm) (o3.trans (hD3 _).symm)
  have hapex : ∀ x, vertex (D x).1.1 ((D x).1.2 + 2) = place (C.node (opposite x)) := by
    intro x
    have hm : vertex (D x).1.1 ((D x).1.2 + 2) ∈ Set.range (vertex (tri x.1)) :=
      ⟨(D x).1.2 + 2, by rw [hD1 x]⟩
    rw [hrange] at hm
    rcases Sym2.eq_iff.1 (hD3 x) with ⟨p, q⟩ | ⟨p, q⟩
    all_goals
      rcases hm with hm | hm | hm
      · first
          | exact absurd (hinj _ (p.trans hm.symm)) (by omega)
          | exact absurd (hinj _ (q.trans hm.symm)) (by omega)
      · first
          | exact absurd (hinj _ (q.trans hm.symm)) (by omega)
          | exact absurd (hinj _ (p.trans hm.symm)) (by omega)
      · exact hm
  have hmem : ∀ {x y : A × Bool}, y ∈ C.endsWith x ↔ C.node y = C.node x := by
    intro x y
    simp [endsWith]
  have hedge : ∀ x y, C.node y = C.node x → edge vertex (D y).1 = s(v, place (C.node x)) :=
    fun x y e => (hD3 y).trans (by rw [e])
  have hside : ∀ x y, C.node y = C.node x → y ≠ x → (D y).1 ≠ (D x).1 := fun x y e hne es =>
    hne (hDinj (hnext.dart_eq es ((hD2 y).trans (hD2 x).symm)))
  have hsides : ∀ x, (sidesAlong vertex (D x).1).card = (C.endsWith x).card := by
    intro x
    refine (Finset.card_bij (fun y _ => (D y).1) ?_ ?_ ?_).symm
    · intro y hy
      simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hedge x y (hmem.1 hy)).trans (hD3 x).symm
    · intro y hy z hz e
      by_contra hne
      exact hside z y ((hmem.1 hy).trans (hmem.1 hz).symm) hne e
    · intro s hs
      simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hs' := hs.trans (hD3 x)
      obtain ⟨hv, hw⟩ := mem_range_of_edge hs'
      obtain ⟨a, ha⟩ := h.exhaust s.1 hv
      rw [← ha] at hw
      obtain ⟨b, hb⟩ := h.node_of_mem hw
      exact ⟨(a, b), hmem.2 hb, Prod.ext ((hD1 _).trans ha) (side_unique hinj
        (t := s.1) (by rw [show ((s.1, (D (a, b)).1.2) : Fin T × Fin 3) = (D (a, b)).1 from
          Prod.ext ((hD1 _).trans ha).symm rfl]; exact (hedge x _ hb).trans hs'.symm))⟩
  have hself : ∀ x, C.node (C.turn x) = C.node x ∧ C.node (C.turn (C.turn x)) = C.node x := by
    intro x
    constructor <;> apply hmem.1 <;> rw [(hC x).2.1] <;> simp
  have hstep : ∀ x y, TurnsTo vertex next (D x) (D y) ↔ y = C.turn x := by
    intro x y
    obtain ⟨-, hfib, hcard⟩ := hC x
    obtain ⟨n1, n2⟩ := hself x
    have hlt : TurnsTo vertex next (D x) (D y) → y ∈ C.endsWith x := fun hy =>
      hmem.2 (h.place_injective (Sym2.congr_right.1
        ((hD3 y).symm.trans (hy.2.1.trans (hD3 x)))))
    rcases hcard with h1 | ⟨hne, h2 | h3⟩
    · have hall : ∀ z ∈ C.endsWith x, z = x := fun z hz =>
        Finset.card_le_one.1 h1.le z hz x (hmem.2 rfl)
      have ht : C.turn x = x := hall _ (hmem.2 n1)
      rw [ht]
      refine ⟨fun hy => hall y (hlt hy), ?_⟩
      intro e
      rw [e]
      refine ⟨rfl, rfl, fun hb => ?_, fun _ => Or.inr ?_⟩
      · exact absurd (show (sidesAlong vertex (D x).1).card = 3 from hb) (by rw [hsides, h1]; omega)
      · exact (hsides x).trans h1
    · have hall : ∀ z ∈ C.endsWith x, z = x ∨ z = C.turn x := by
        intro z hz
        have := Finset.eq_of_subset_of_card_le (s := {x, C.turn x}) (t := C.endsWith x)
          (by intro u hu; simp at hu; rcases hu with rfl | rfl <;> simp [hmem, n1])
          (by rw [h2, Finset.card_pair hne.symm])
        rw [← this] at hz
        simpa using hz
      have hnb : ¬ IsBinding vertex (D x).1 := fun hb =>
        absurd (show (sidesAlong vertex (D x).1).card = 3 from hb) (by rw [hsides, h2]; omega)
      have hnd : ¬ IsBoundary vertex (D x).1 := fun hb =>
        absurd (show (sidesAlong vertex (D x).1).card = 1 from hb) (by rw [hsides, h2]; omega)
      constructor
      · intro hy
        refine (hall y (hlt hy)).resolve_left fun e => ?_
        exact (hy.2.2.2 hnb).elim (fun hh => hh (by rw [e])) hnd
      · rintro rfl
        exact ⟨(hD2 _).trans (hD2 x).symm, (hedge x _ n1).trans (hD3 x).symm,
          fun hb => absurd hb hnb, fun _ => Or.inl (hside x _ n1 hne)⟩
    · have hne2 : C.turn (C.turn x) ≠ x ∧ C.turn (C.turn x) ≠ C.turn x := by
        constructor <;> intro e <;>
        · rw [hfib, e] at h3
          have hsub : ({x, C.turn x, x} : Finset (A × Bool)) ⊆ {x, C.turn x} := by
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
            tauto
          have hsub' : ({x, C.turn x, C.turn x} : Finset (A × Bool)) ⊆ {x, C.turn x} := by
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
            tauto
          have := Finset.card_le_two (a := x) (b := C.turn x)
          have := Finset.card_le_card hsub
          have := Finset.card_le_card hsub'
          omega
      rw [hnext.turnsTo_iff (hD2 x) (hD2 (C.turn x)) (hD3 x) (hedge x _ n1) (hedge x _ n2)
        (hside x _ n1 hne) (hside x _ n2 hne2.1)
        (hside _ _ (n2.trans n1.symm) hne2.2) ((hsides x).trans h3)
        (by
          have hx' : ∀ y, C.node y = C.node x → apex (D y).1 = apexAt y := fun y hy =>
            hapexAt y _ (by rwa [show C.endsWith y = C.endsWith x by simp [endsWith, hy]]) (hD1 y)
              (hD3 y) (hapex y)
          rw [hx' x rfl, hx' _ n1, hx' _ n2]
          exact horder x h3)]
      exact hDinj.eq_iff
  have hface : Nat.card (LinkFace vertex next v) = Nat.card C.Region := by
    refine (Nat.card_congr (Quot.congr (Equiv.ofBijective ψ hψ) fun x y => ?_)).symm
    show _ ↔ TurnsTo vertex next (otherCorner (D x)) (D y)
    rw [hoc, hstep]
    rfl
  have htri : (Finset.univ.filter fun t => ∃ k, vertex t k = v).card = Fintype.card A := by
    rw [← Finset.card_univ]
    refine (Finset.card_bij (fun a _ => tri a) ?_ (fun _ _ _ _ e => h.tri_injective e) ?_).symm
    · intro a _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (h.mem_range (a, true)).1
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      obtain ⟨a, ha⟩ := h.exhaust t ht
      exact ⟨a, Finset.mem_univ _, ha⟩
  have hnode : Nat.card (neighbours vertex v) = Fintype.card N := by
    rw [h.neighbours_eq hinj, ← Nat.card_congr (Equiv.ofInjective place h.place_injective),
      Nat.card_eq_fintype_card]
  unfold IsCompatibleAt
  rw [hface, htri, hnode, hcount]

/-- Compatibility read off a chart that shows the right-hand order at every point with three arc
ends. -/
theorem isCompatibleAt [Fintype N] {next : Fin T × Fin 3 → Fin T × Fin 3}
    (hnext : IsRightHanded vertex next) (hC : C.IsSound)
    (hcount : Nat.card C.Region + Fintype.card N = Fintype.card A + 2)
    (horder : ∀ x, (C.endsWith x).card = 3 →
      RightHandOrder (place (C.node x) - v) (place (C.node (opposite x)) - v)
        (place (C.node (opposite (C.turn x))) - v)
        (place (C.node (opposite (C.turn (C.turn x)))) - v)) :
    IsCompatibleAt vertex next v := by
  refine h.isCompatibleAt_of_apex hnext hC hcount (fun x => place (C.node (opposite x)))
    (fun x s _ _ _ he => he) horder

end IsChartAt

end LinkChart

end GlFoam
