import Canon.Jacobi.TreeDiagram
import Canon.Lemmas.Algebra.Lie.RootTensor
import Canon.Lemmas.Jacobi.Linked
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Multiset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Canon.Lemmas.Jacobi.TreeIso

/-!
# Lie words of a graph without cycles

The Lie word seen through a half-edge of a finite graph without cycles does not depend on the
depth of reading once the depth is the number of half-edges; it satisfies the expected recursion,
depends only on the part of the graph behind the half-edge, and, for a connected graph, the sum
`∑_v a_{c(v)} ⊗ T_v` over the legs can be computed by cutting the graph at any edge.
-/

noncomputable section

open TensorProduct

namespace Jacobi

namespace Diagram

variable {V L : Type*}

/-! ### Walks -/

/-- A chain of `n` steps from `x` to `z`. -/
inductive StepN (D : Diagram V L) : ℕ → HalfEdge V L → HalfEdge V L → Prop
  | zero (x : HalfEdge V L) : StepN D 0 x x
  | succ {n : ℕ} {x y z : HalfEdge V L} : D.Step x y → StepN D n y z → StepN D (n + 1) x z

/-- A chain of steps can be prolonged at its end. -/
theorem StepN.tail {D : Diagram V L} {n : ℕ} {x y z : HalfEdge V L} (h : D.StepN n x y)
    (hyz : D.Step y z) : D.StepN (n + 1) x z := by
  induction h with
  | zero x => exact StepN.succ hyz (StepN.zero _)
  | succ hxy _ ih => exact StepN.succ hxy (ih hyz)

/-- The last step of a chain of at least one step. -/
theorem StepN.exists_tail {D : Diagram V L} {n : ℕ} {x z : HalfEdge V L}
    (h : D.StepN (n + 1) x z) : ∃ y, D.StepN n x y ∧ D.Step y z := by
  induction n generalizing x with
  | zero =>
    cases h with
    | succ hxy hyz =>
      cases hyz
      exact ⟨x, StepN.zero _, hxy⟩
  | succ n ih =>
    cases h with
    | succ hxy hyz =>
      obtain ⟨y', hy', hy'z⟩ := ih hyz
      exact ⟨y', StepN.succ hxy hy', hy'z⟩

/-- A chain of steps is a walk. -/
theorem StepN.reflTransGen {D : Diagram V L} {n : ℕ} {x z : HalfEdge V L} (h : D.StepN n x z) :
    Relation.ReflTransGen D.Step x z := by
  induction h with
  | zero x => exact Relation.ReflTransGen.refl
  | succ hxy _ ih => exact Relation.ReflTransGen.head hxy ih

/-- A chain of at least one step is a walk of at least one step. -/
theorem StepN.transGen {D : Diagram V L} {n : ℕ} {x z : HalfEdge V L}
    (h : D.StepN (n + 1) x z) : Relation.TransGen D.Step x z := by
  cases h with
  | succ hxy hyz => exact Relation.TransGen.head' hxy hyz.reflTransGen

/-- Every walk is a chain of some number of steps. -/
theorem exists_stepN {D : Diagram V L} {x z : HalfEdge V L}
    (h : Relation.ReflTransGen D.Step x z) : ∃ n, D.StepN n x z := by
  induction h with
  | refl => exact ⟨0, StepN.zero _⟩
  | tail _ hyz ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, hn.tail hyz⟩

/-- A chain of steps that returns through the edge through which it left gives a cycle. -/
theorem HasCycle.of_stepN_of_pair_eq (D : Diagram V L) :
    ∀ (n : ℕ) {x z : HalfEdge V L}, D.StepN n x z → D.pair z = x → D.HasCycle := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x z h hz
    match n, h with
    | 0, h =>
      cases h
      exact absurd hz (D.pair_ne x)
    | 1, h =>
      cases h with
      | succ hxy hyz =>
        cases hyz
        exact absurd ((D.pair_eq_iff).mp hz) hxy.2
    | n + 2, h =>
      cases h with
      | succ hxy hyz =>
        rename_i y
        obtain ⟨y', hy', hy'z⟩ := hyz.exists_tail
        have hzx : D.pair x = z := (D.pair_eq_iff).mpr hz.symm
        by_cases hyy : D.pair y' = y
        · exact ih n (by omega) hy' hyy
        · have hstep : D.Step y' y := by
            refine ⟨?_, fun e => hyy e.symm⟩
            rw [hxy.1, hzx, hy'z.1]
          exact ⟨y, Relation.TransGen.tail' hy'.reflTransGen hstep⟩

/-- A walk that returns through the edge through which it left gives a cycle. -/
theorem HasCycle.of_reflTransGen_of_pair_eq (D : Diagram V L) {x z : HalfEdge V L}
    (h : Relation.ReflTransGen D.Step x z) (hz : D.pair z = x) : D.HasCycle := by
  obtain ⟨n, hn⟩ := exists_stepN h
  exact HasCycle.of_stepN_of_pair_eq D n hn hz

/-- In a graph without cycles a walk that leaves a vertex never comes back to it. -/
theorem vertexOf_ne_of_transGen_step {D : Diagram V L} (hD : ¬ D.HasCycle)
    {x y : HalfEdge V L} (h : Relation.TransGen D.Step x y) : vertexOf y ≠ vertexOf x := by
  intro hxy
  obtain ⟨z, hxz, hzy⟩ := Relation.TransGen.tail'_iff.mp h
  by_cases hz : D.pair z = x
  · exact hD (HasCycle.of_reflTransGen_of_pair_eq D hxz hz)
  · have hstep : D.Step z x := ⟨by rw [← hxy, hzy.1], fun e => hz e.symm⟩
    exact hD ⟨x, Relation.TransGen.tail' hxz hstep⟩

/-! ### Slots -/

theorem slot_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

theorem slot_add_one_ne (i : Fin 3) : i + 1 ≠ i := by revert i; decide

theorem slot_add_two_ne (i : Fin 3) : i + 2 ≠ i := by revert i; decide

theorem slot_add_one_add_one (i : Fin 3) : i + 1 + 1 = i + 2 := by revert i; decide

theorem slot_add_one_add_two (i : Fin 3) : i + 1 + 2 = i := by revert i; decide

theorem slot_add_two_add_one (i : Fin 3) : i + 2 + 1 = i := by revert i; decide

theorem slot_add_two_add_two (i : Fin 3) : i + 2 + 2 = i + 1 := by revert i; decide

/-- From a half-edge whose edge ends at slot `i` of a trivalent vertex the walk goes on through
slot `i + 1`. -/
theorem step_add_one {D : Diagram V L} {x : HalfEdge V L} {v : V} {i : Fin 3}
    (h : D.pair x = Sum.inl (v, i)) : D.Step x (Sum.inl (v, i + 1)) := by
  refine ⟨by rw [h]; rfl, ?_⟩
  rw [h]
  intro e
  exact slot_add_one_ne i (congrArg Prod.snd (Sum.inl.inj e))

/-- From a half-edge whose edge ends at slot `i` of a trivalent vertex the walk goes on through
slot `i + 2`. -/
theorem step_add_two {D : Diagram V L} {x : HalfEdge V L} {v : V} {i : Fin 3}
    (h : D.pair x = Sum.inl (v, i)) : D.Step x (Sum.inl (v, i + 2)) := by
  refine ⟨by rw [h]; rfl, ?_⟩
  rw [h]
  intro e
  exact slot_add_two_ne i (congrArg Prod.snd (Sum.inl.inj e))

/-! ### Depth of reading -/

/-- The reading through `x` is complete at depth `n`: every branch has ended at a leg. -/
def Reads (D : Diagram V L) : ℕ → HalfEdge V L → Prop
  | 0, _ => False
  | n + 1, x =>
    match D.pair x with
    | Sum.inr _ => True
    | Sum.inl (v, i) => Reads D n (Sum.inl (v, i + 1)) ∧ Reads D n (Sum.inl (v, i + 2))

theorem reads_succ_of_inr {D : Diagram V L} {x : HalfEdge V L} {l : L} (n : ℕ)
    (h : D.pair x = Sum.inr l) : D.Reads (n + 1) x := by
  unfold Reads
  rw [h]
  trivial

theorem reads_succ_iff_of_inl {D : Diagram V L} {x : HalfEdge V L} {v : V} {i : Fin 3} (n : ℕ)
    (h : D.pair x = Sum.inl (v, i)) :
    D.Reads (n + 1) x ↔ D.Reads n (Sum.inl (v, i + 1)) ∧ D.Reads n (Sum.inl (v, i + 2)) := by
  conv_lhs => unfold Reads
  rw [h]

/-- A complete reading stays complete at greater depth. -/
theorem Reads.mono {D : Diagram V L} {n m : ℕ} {x : HalfEdge V L} (h : D.Reads n x)
    (hnm : n ≤ m) : D.Reads m x := by
  induction n generalizing m x with
  | zero => exact absurd h (by unfold Reads; exact not_false)
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rcases hx : D.pair x with ⟨v, i⟩ | l
    · rw [reads_succ_iff_of_inl _ hx] at h ⊢
      exact ⟨ih h.1 (by omega), ih h.2 (by omega)⟩
    · exact reads_succ_of_inr _ hx

variable {R : Type*} [CommRing R] {X : Type*}

theorem lieWord_succ_of_inr (D : Diagram V L) (c : L → X) {x : HalfEdge V L} {l : L} (n : ℕ)
    (h : D.pair x = Sum.inr l) : D.lieWord R c (n + 1) x = FreeLieAlgebra.of R (c l) := by
  unfold lieWord
  rw [h]

theorem lieWord_succ_of_inl (D : Diagram V L) (c : L → X) {x : HalfEdge V L} {v : V}
    {i : Fin 3} (n : ℕ) (h : D.pair x = Sum.inl (v, i)) :
    D.lieWord R c (n + 1) x =
      ⁅D.lieWord R c n (Sum.inl (v, i + 2)), D.lieWord R c n (Sum.inl (v, i + 1))⁆ := by
  conv_lhs => unfold lieWord
  rw [h]

/-- Once the reading is complete, the word does not change with the depth. -/
theorem lieWord_eq_of_reads (D : Diagram V L) (c : L → X) {n m : ℕ} {x : HalfEdge V L}
    (h : D.Reads n x) (hnm : n ≤ m) : D.lieWord R c m x = D.lieWord R c n x := by
  induction n generalizing m x with
  | zero => exact absurd h (by unfold Reads; exact not_false)
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rcases hx : D.pair x with ⟨v, i⟩ | l
    · rw [reads_succ_iff_of_inl _ hx] at h
      rw [lieWord_succ_of_inl D c m hx, lieWord_succ_of_inl D c n hx, ih h.1 (by omega),
        ih h.2 (by omega)]
    · rw [lieWord_succ_of_inr D c m hx, lieWord_succ_of_inr D c n hx]

/-- Two complete readings give the same word. -/
theorem lieWord_eq_of_reads_of_reads (D : Diagram V L) (c : L → X) {n m : ℕ} {x : HalfEdge V L}
    (h : D.Reads n x) (h' : D.Reads m x) : D.lieWord R c n x = D.lieWord R c m x := by
  rcases le_total n m with hnm | hmn
  · exact (lieWord_eq_of_reads D c h hnm).symm
  · exact lieWord_eq_of_reads D c h' hmn

/-- The word read through `x` depends only on the edges met by the walks that start with `x`. -/
theorem lieWord_congr {D D' : Diagram V L} (c : L → X) (n : ℕ) {x : HalfEdge V L}
    (h : ∀ y, Relation.ReflTransGen D.Step x y → D'.pair y = D.pair y) :
    D'.lieWord R c n x = D.lieWord R c n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hx' : D'.pair x = D.pair x := h x Relation.ReflTransGen.refl
    rcases hx : D.pair x with ⟨v, i⟩ | l
    · rw [lieWord_succ_of_inl D' c n (hx'.trans hx), lieWord_succ_of_inl D c n hx,
        ih fun y hy => h y (Relation.ReflTransGen.head (step_add_one hx) hy),
        ih fun y hy => h y (Relation.ReflTransGen.head (step_add_two hx) hy)]
    · rw [lieWord_succ_of_inr D' c n (hx'.trans hx), lieWord_succ_of_inr D c n hx]

/-! ### Graphs without cycles -/

section Finite

variable [Fintype V] [Fintype L]

open Classical in
/-- The half-edges that the walks starting with `x` reach after at least one step. -/
def reach (D : Diagram V L) (x : HalfEdge V L) : Finset (HalfEdge V L) :=
  Finset.univ.filter fun y => Relation.TransGen D.Step x y

theorem mem_reach {D : Diagram V L} {x y : HalfEdge V L} :
    y ∈ D.reach x ↔ Relation.TransGen D.Step x y := by
  classical
  simp [reach]

/-- In a graph without cycles a step makes the set of reachable half-edges strictly smaller. -/
theorem card_reach_lt {D : Diagram V L} (hD : ¬ D.HasCycle) {x y : HalfEdge V L}
    (h : D.Step x y) : (D.reach y).card < (D.reach x).card := by
  refine Finset.card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
  · exact mem_reach.mpr (Relation.TransGen.head h (mem_reach.mp hz))
  · exact hD ⟨y, mem_reach.mp (hsub (mem_reach.mpr (Relation.TransGen.single h)))⟩

/-- In a graph without cycles fewer half-edges are reachable than there are half-edges. -/
theorem card_reach_lt_card {D : Diagram V L} (hD : ¬ D.HasCycle) (x : HalfEdge V L) :
    (D.reach x).card < Fintype.card (HalfEdge V L) := by
  refine Finset.card_lt_univ_of_notMem (x := x) fun hx => ?_
  exact hD ⟨x, mem_reach.mp hx⟩

/-- In a graph without cycles the reading through `x` is complete at a depth one more than the
number of reachable half-edges. -/
theorem reads_card_reach {D : Diagram V L} (hD : ¬ D.HasCycle) (x : HalfEdge V L) :
    D.Reads ((D.reach x).card + 1) x := by
  induction hn : (D.reach x).card using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst hn
    rcases hx : D.pair x with ⟨v, i⟩ | l
    · rw [reads_succ_iff_of_inl _ hx]
      exact ⟨(ih _ (card_reach_lt hD (step_add_one hx)) _ rfl).mono
          (card_reach_lt hD (step_add_one hx)),
        (ih _ (card_reach_lt hD (step_add_two hx)) _ rfl).mono
          (card_reach_lt hD (step_add_two hx))⟩
    · exact reads_succ_of_inr _ hx

/-- In a graph without cycles every reading is complete at the depth given by the number of
half-edges. -/
theorem reads_card {D : Diagram V L} (hD : ¬ D.HasCycle) (x : HalfEdge V L) :
    D.Reads (Fintype.card (HalfEdge V L)) x :=
  (reads_card_reach hD x).mono (card_reach_lt_card hD x)

/-- In a graph without cycles the reading through a half-edge reached by a step is complete one
level earlier. -/
theorem reads_card_pred {D : Diagram V L} (hD : ¬ D.HasCycle) {x y : HalfEdge V L}
    (h : D.Step x y) : D.Reads (Fintype.card (HalfEdge V L) - 1) y := by
  refine (reads_card_reach hD y).mono ?_
  have h1 := card_reach_lt hD h
  have h2 := card_reach_lt_card hD x
  omega

/-- The Lie word seen through the half-edge `x`, read to the depth given by the number of
half-edges. -/
def word (R : Type*) [CommRing R] {X : Type*} (D : Diagram V L) (c : L → X) (x : HalfEdge V L) :
    FreeLieAlgebra R X :=
  D.lieWord R c (Fintype.card (HalfEdge V L)) x

theorem card_halfEdge_eq_succ (x : HalfEdge V L) :
    Fintype.card (HalfEdge V L) = Fintype.card (HalfEdge V L) - 1 + 1 := by
  have : 0 < Fintype.card (HalfEdge V L) := Fintype.card_pos_iff.mpr ⟨x⟩
  omega

/-- A complete reading gives the word. -/
theorem lieWord_eq_word {D : Diagram V L} (hD : ¬ D.HasCycle) (c : L → X) {n : ℕ}
    {x : HalfEdge V L} (h : D.Reads n x) : D.lieWord R c n x = D.word R c x :=
  lieWord_eq_of_reads_of_reads D c h (reads_card hD x)

/-- Across the edge of `x` there is a leg: the word is its letter. -/
theorem word_of_pair_eq_inr (D : Diagram V L) (c : L → X) {x : HalfEdge V L} {l : L}
    (h : D.pair x = Sum.inr l) : D.word R c x = FreeLieAlgebra.of R (c l) := by
  rw [word, card_halfEdge_eq_succ x, lieWord_succ_of_inr D c _ h]

/-- Across the edge of `x` there is a trivalent vertex, entered through its slot `i`: in a graph
without cycles the word is the bracket of the words seen through the slots `i + 2` and `i + 1`. -/
theorem word_of_pair_eq_inl {D : Diagram V L} (hD : ¬ D.HasCycle) (c : L → X)
    {x : HalfEdge V L} {v : V} {i : Fin 3} (h : D.pair x = Sum.inl (v, i)) :
    D.word R c x = ⁅D.word R c (Sum.inl (v, i + 2)), D.word R c (Sum.inl (v, i + 1))⁆ := by
  rw [word, card_halfEdge_eq_succ x, lieWord_succ_of_inl D c _ h,
    lieWord_eq_word hD c (reads_card_pred hD (step_add_one h)),
    lieWord_eq_word hD c (reads_card_pred hD (step_add_two h))]

/-- The word seen through `x` depends only on the edges met by the walks that start with `x`. -/
theorem word_congr {D D' : Diagram V L} (c : L → X) {x : HalfEdge V L}
    (h : ∀ y, Relation.ReflTransGen D.Step x y → D'.pair y = D.pair y) :
    D'.word R c x = D.word R c x :=
  lieWord_congr c _ h

end Finite

/-! ### Leaves -/

/-- The legs met by the reading through `x` to the depth `n`, with multiplicity. -/
def leaves (D : Diagram V L) : ℕ → HalfEdge V L → Multiset L
  | 0, _ => 0
  | n + 1, x =>
    match D.pair x with
    | Sum.inr l => {l}
    | Sum.inl (v, i) => leaves D n (Sum.inl (v, i + 1)) + leaves D n (Sum.inl (v, i + 2))

theorem leaves_succ_of_inr (D : Diagram V L) {x : HalfEdge V L} {l : L} (n : ℕ)
    (h : D.pair x = Sum.inr l) : D.leaves (n + 1) x = {l} := by
  unfold leaves
  rw [h]

theorem leaves_succ_of_inl (D : Diagram V L) {x : HalfEdge V L} {v : V} {i : Fin 3} (n : ℕ)
    (h : D.pair x = Sum.inl (v, i)) :
    D.leaves (n + 1) x = D.leaves n (Sum.inl (v, i + 1)) + D.leaves n (Sum.inl (v, i + 2)) := by
  conv_lhs => unfold leaves
  rw [h]

/-- Once the reading is complete, its legs do not change with the depth. -/
theorem leaves_eq_of_reads (D : Diagram V L) {n m : ℕ} {x : HalfEdge V L}
    (h : D.Reads n x) (hnm : n ≤ m) : D.leaves m x = D.leaves n x := by
  induction n generalizing m x with
  | zero => exact absurd h (by unfold Reads; exact not_false)
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rcases hx : D.pair x with ⟨v, i⟩ | l
    · rw [reads_succ_iff_of_inl _ hx] at h
      rw [leaves_succ_of_inl D m hx, leaves_succ_of_inl D n hx, ih h.1 (by omega),
        ih h.2 (by omega)]
    · rw [leaves_succ_of_inr D m hx, leaves_succ_of_inr D n hx]

/-- A leg met by the reading through `x` is the end of a walk that starts with `x`. -/
theorem exists_walk_of_mem_leaves (D : Diagram V L) {n : ℕ} {x : HalfEdge V L} {l : L}
    (h : l ∈ D.leaves n x) : ∃ z, Relation.ReflTransGen D.Step x z ∧ D.pair z = Sum.inr l := by
  induction n generalizing x with
  | zero => exact absurd h (by unfold leaves; exact Multiset.notMem_zero l)
  | succ n ih =>
    rcases hx : D.pair x with ⟨v, i⟩ | l'
    · rw [leaves_succ_of_inl D n hx, Multiset.mem_add] at h
      rcases h with h | h
      · obtain ⟨z, hz, hz'⟩ := ih h
        exact ⟨z, Relation.ReflTransGen.head (step_add_one hx) hz, hz'⟩
      · obtain ⟨z, hz, hz'⟩ := ih h
        exact ⟨z, Relation.ReflTransGen.head (step_add_two hx) hz, hz'⟩
    · rw [leaves_succ_of_inr D n hx, Multiset.mem_singleton] at h
      exact ⟨x, Relation.ReflTransGen.refl, h ▸ hx⟩

/-- In a graph without cycles the reading from a leg does not meet that leg. -/
theorem notMem_leaves_inr {D : Diagram V L} (hD : ¬ D.HasCycle) (n : ℕ) (l : L) :
    l ∉ D.leaves n (Sum.inr l) := fun h => by
  obtain ⟨z, hz, hz'⟩ := exists_walk_of_mem_leaves D h
  exact hD (HasCycle.of_reflTransGen_of_pair_eq D hz hz')

section Finite

variable [Fintype V] [Fintype L]

/-- The legs met by the complete readings through the two halves of the edge of `x`. -/
def edgeLeaves (D : Diagram V L) (x : HalfEdge V L) : Multiset L :=
  D.leaves (Fintype.card (HalfEdge V L)) x +
    D.leaves (Fintype.card (HalfEdge V L)) (D.pair x)

theorem edgeLeaves_pair (D : Diagram V L) (x : HalfEdge V L) :
    D.edgeLeaves (D.pair x) = D.edgeLeaves x := by
  rw [edgeLeaves, edgeLeaves, D.pair_pair, add_comm]

/-- A complete reading gives the legs of the reading to the depth of the number of half-edges. -/
theorem leaves_eq_card {D : Diagram V L} (hD : ¬ D.HasCycle) {n : ℕ} {x : HalfEdge V L}
    (h : D.Reads n x) : D.leaves n x = D.leaves (Fintype.card (HalfEdge V L)) x := by
  rcases le_total n (Fintype.card (HalfEdge V L)) with hnm | hmn
  · exact (leaves_eq_of_reads D h hnm).symm
  · exact leaves_eq_of_reads D (reads_card hD x) hmn

/-- In a graph without cycles, the legs met from the far end of the edge at slot `i` of a
trivalent vertex are those met through its slots `i + 1` and `i + 2`. -/
theorem leaves_card_of_pair_eq_inl {D : Diagram V L} (hD : ¬ D.HasCycle) {x : HalfEdge V L}
    {v : V} {i : Fin 3} (h : D.pair x = Sum.inl (v, i)) :
    D.leaves (Fintype.card (HalfEdge V L)) x =
      D.leaves (Fintype.card (HalfEdge V L)) (Sum.inl (v, i + 1)) +
        D.leaves (Fintype.card (HalfEdge V L)) (Sum.inl (v, i + 2)) := by
  conv_lhs => rw [card_halfEdge_eq_succ x, leaves_succ_of_inl D _ h]
  rw [leaves_eq_card hD (reads_card_pred hD (step_add_one h)),
    leaves_eq_card hD (reads_card_pred hD (step_add_two h))]

/-- In a graph without cycles, the legs met through the two halves of an edge at a trivalent
vertex are the legs met through the three slots of the vertex. -/
theorem edgeLeaves_inl {D : Diagram V L} (hD : ¬ D.HasCycle) (v : V) (i : Fin 3) :
    D.edgeLeaves (Sum.inl (v, i)) =
      D.leaves (Fintype.card (HalfEdge V L)) (Sum.inl (v, 0)) +
        D.leaves (Fintype.card (HalfEdge V L)) (Sum.inl (v, 1)) +
          D.leaves (Fintype.card (HalfEdge V L)) (Sum.inl (v, 2)) := by
  have h : D.pair (D.pair (Sum.inl (v, i))) = Sum.inl (v, i) := D.pair_pair _
  rw [edgeLeaves, leaves_card_of_pair_eq_inl hD h]
  obtain rfl | rfl | rfl := slot_cases i
  · exact (add_assoc _ _ _).symm
  · change D.leaves _ (Sum.inl (v, 1)) +
      (D.leaves _ (Sum.inl (v, 2)) + D.leaves _ (Sum.inl (v, 0))) = _
    ac_rfl
  · change D.leaves _ (Sum.inl (v, 2)) +
      (D.leaves _ (Sum.inl (v, 0)) + D.leaves _ (Sum.inl (v, 1))) = _
    ac_rfl

/-- In a graph without cycles, two half-edges at the same vertex have the same legs on the two
sides of their edges taken together. -/
theorem edgeLeaves_eq_of_vertexOf_eq {D : Diagram V L} (hD : ¬ D.HasCycle)
    {x y : HalfEdge V L} (h : vertexOf x = vertexOf y) : D.edgeLeaves x = D.edgeLeaves y := by
  rcases x with ⟨v, i⟩ | l <;> rcases y with ⟨w, j⟩ | m <;>
    simp only [vertexOf, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · subst h
    rw [edgeLeaves_inl hD, edgeLeaves_inl hD]
  · subst h
    rfl

/-- In a connected graph without cycles, the legs met through the two halves of an edge, taken
together, are the same for all edges. -/
theorem edgeLeaves_eq {D : Diagram V L} (hc : D.Connected) (hD : ¬ D.HasCycle)
    (x y : HalfEdge V L) : D.edgeLeaves x = D.edgeLeaves y := by
  have key : ∀ a b : V ⊕ L, D.Linked a b → ∀ x y : HalfEdge V L, vertexOf x = a →
      vertexOf y = b → D.edgeLeaves x = D.edgeLeaves y := by
    intro a b hab
    induction hab with
    | refl => exact fun x y hx hy => edgeLeaves_eq_of_vertexOf_eq hD (hx.trans hy.symm)
    | tail _ hbc ih =>
      intro x y hx hy
      obtain ⟨z, hz, hz'⟩ := hbc
      rw [ih x z hx hz, ← edgeLeaves_pair D z]
      exact edgeLeaves_eq_of_vertexOf_eq hD (hz'.trans hy.symm)
  exact key _ _ (hc.2 _ _) x y rfl rfl

/-- In a connected graph without cycles, every leg is met exactly once by the readings through
the two halves of any edge. -/
theorem edgeLeaves_eq_univ {D : Diagram V L} (hc : D.Connected) (hD : ¬ D.HasCycle)
    (x : HalfEdge V L) : D.edgeLeaves x = (Finset.univ : Finset L).val := by
  classical
  refine Multiset.ext.mpr fun l => ?_
  rw [edgeLeaves_eq hc hD x (Sum.inr l), edgeLeaves, Multiset.count_add,
    Multiset.count_eq_zero_of_notMem (notMem_leaves_inr hD _ l),
    card_halfEdge_eq_succ x, leaves_succ_of_inr D _ (D.pair_pair (Sum.inr l)), zero_add,
    Multiset.count_singleton_self,
    Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ l)]

/-! ### Cutting at an edge -/

/-- In a graph without cycles, the sum of `a_{c(l)} ⊗ T_l` over the legs `l` met by a complete
reading through `y` is the root tensor of the word seen through `y` and the word seen through
the other half of the edge of `y`. -/
theorem sum_leaves_tmul_word {D : Diagram V L} (hD : ¬ D.HasCycle) (c : L → X) :
    ∀ (n : ℕ) (y : HalfEdge V L), D.Reads n y →
      ((D.leaves n y).map fun l =>
          Finsupp.single (c l) (1 : R) ⊗ₜ[R] D.word R c (Sum.inr l)).sum =
        FreeLieAlgebra.rootTensor R X (D.lieWord R c n y) (D.word R c (D.pair y)) := by
  intro n
  induction n with
  | zero => exact fun y h => absurd h (by unfold Reads; exact not_false)
  | succ n ih =>
    intro y hy
    rcases hx : D.pair y with ⟨v, i⟩ | l
    · rw [reads_succ_iff_of_inl _ hx] at hy
      have h1 : D.word R c (D.pair (Sum.inl (v, i + 1))) =
          ⁅D.word R c (Sum.inl (v, i)), D.word R c (Sum.inl (v, i + 2))⁆ := by
        rw [word_of_pair_eq_inl hD c (D.pair_pair (Sum.inl (v, i + 1))),
          slot_add_one_add_one, slot_add_one_add_two]
      have h2 : D.word R c (D.pair (Sum.inl (v, i + 2))) =
          ⁅D.word R c (Sum.inl (v, i + 1)), D.word R c (Sum.inl (v, i))⁆ := by
        rw [word_of_pair_eq_inl hD c (D.pair_pair (Sum.inl (v, i + 2))),
          slot_add_two_add_one, slot_add_two_add_two]
      rw [leaves_succ_of_inl D n hx, Multiset.map_add, Multiset.sum_add, ih _ hy.1, ih _ hy.2,
        lieWord_succ_of_inl D c n hx, FreeLieAlgebra.rootTensor_lie, h1, h2,
        lieWord_eq_word hD c hy.1, lieWord_eq_word hD c hy.2, sub_eq_add_neg, add_comm]
      congr 1
      rw [← lie_skew, map_neg]
    · rw [leaves_succ_of_inr D n hx, Multiset.map_singleton, Multiset.sum_singleton,
        lieWord_succ_of_inr D c n hx, FreeLieAlgebra.rootTensor_of]

/-- **Cutting a tree at an edge.** In a connected graph without cycles, the sum over the legs `l`
of `a_{c(l)} ⊗ T_l`, where `T_l` is the word seen from the leg `l`, is `Ψ(J, K) + Ψ(K, J)` for the
words `J` and `K` seen through the two halves of any edge. -/
theorem sum_single_tmul_word {D : Diagram V L} (hc : D.Connected) (hD : ¬ D.HasCycle)
    (c : L → X) (x : HalfEdge V L) :
    ∑ l : L, Finsupp.single (c l) (1 : R) ⊗ₜ[R] D.word R c (Sum.inr l) =
      FreeLieAlgebra.rootTensor R X (D.word R c x) (D.word R c (D.pair x)) +
        FreeLieAlgebra.rootTensor R X (D.word R c (D.pair x)) (D.word R c x) := by
  have h1 := sum_leaves_tmul_word (R := R) hD c _ x (reads_card hD x)
  have h2 := sum_leaves_tmul_word (R := R) hD c _ (D.pair x) (reads_card hD (D.pair x))
  rw [D.pair_pair] at h2
  rw [Finset.sum, ← edgeLeaves_eq_univ hc hD x, edgeLeaves, Multiset.map_add, Multiset.sum_add,
    h1, h2]
  rfl

end Finite

end Diagram

end Jacobi

end
