/-
Coloured steps round cycles of the frame of a standard antiparallel bigon.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.AntiSaddle
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepMonochrome
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepExit
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelMatrices
import Canon.Lemmas.LinkPoly.FoamEvaluation.LocalWalkTables

/-!
# Histories along the frame of a standard antiparallel bigon

Five cycles of the frame occur in the two ways from the straight strands to one crossing thick.
When the pigments are sorted into three roles, so that at the twelve corners the flow of a pigment
and its place in the membranes depend on the role alone, the surfaces and the arcs of a chain of
steps round these cycles are read off the roles by computation.

* `FloerLinks.StandardAntiBigon.chainCycle`, `FloerLinks.StandardAntiBigon.member`: the five
  cycles, with the roles moved round them.
* `FloerLinks.StandardAntiBigon.IsReading`: flows read off the frame at the corners.
* `FloerLinks.StandardAntiBigon.IsHistory`: what a chain does to such a reading.
* `FloerLinks.StandardAntiBigon.isHistory_slab`,
  `FloerLinks.StandardAntiBigon.IsHistory.stack`: one step, and one more step below.
-/

open GlFoam GlFoam.Triangulation GlFoam.Witness

namespace FloerLinks.StandardAntiBigon

attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin

set_option maxSynthPendingDepth 3

/-- The cycles: to both crossings thick and down at one of them; the saddle, the circle and up at
the other crossing, which is the upper one if `up`. -/
def chainCycle (up l : Bool) : Fin 5 → List (ℤ × ℤ) :=
  ![loopPoints l true, [6, 7, 4, 5].map (bigonNodes l (bif up then 0 else 1)), saddlePoints l,
    loopPoints l false, [5, 4, 7, 6].map (bigonNodes l (bif up then 1 else 0))]

instance (up l : Bool) (s : Fin 5) : NeZero (chainCycle up l s).length :=
  ⟨by revert up l s; decide⟩

/-- The role of the pigment of the last membrane: the strands' or the circle's. -/
def lastRole (l : Bool) : Fin 3 := bif l then 0 else 1

/-- The roles moved round a cycle; `0` is the pigment of the strands, `1` that of the circle and
`2` the others. -/
def member (l : Bool) : Fin 5 → Finset (Fin 3) :=
  ![{0, 1}, {lastRole l}, {0}, {1}, {lastRole l}]

/-- Whether a role is moved round a cycle. -/
def isMember (l : Bool) (s : Fin 5) (c : Fin 3) : Bool :=
  match s with
  | 0 => Nat.ble c 1
  | 2 => Nat.beq c 0
  | 3 => Nat.beq c 1
  | 1 | 4 => Nat.beq c (bif l then 0 else 1)

/-- This is decided fast. -/
abbrev decidableMember (l : Bool) (s : Fin 5) (c : Fin 3) : Decidable (c ∈ member l s) :=
  decidable_of_bool (isMember l s c) (by revert l s c; decide)

attribute [local instance 5000] decidableMember

/-- The weights of the roles on the straight strands. -/
def baseWeight (l : Bool) (c : Fin 3) : Fin 18 → ℤ :=
  if c = 0 then strandWeight l else 0

/-- The segments of the frame below the sides of the cycles, and whether the sides run along
them. -/
def cycleEdges (up l : Bool) : Fin 5 → List (ℕ × Bool) :=
  bif l then
    ![[(11, false), (10, false), (9, false), (16, false), (4, false), (3, false), (2, false),
        (15, true)],
      bif up then [(12, false), (15, false), (1, false), (14, true)]
      else [(5, false), (16, true), (8, false), (17, false)],
      [(12, false), (11, false), (10, false), (9, false), (8, false), (17, false), (5, false),
        (4, false), (3, false), (2, false), (1, false), (14, true)],
      [(11, false), (10, false), (9, false), (16, false), (4, false), (3, false), (2, false),
        (15, true)],
      bif up then [(8, true), (16, false), (5, true), (17, true)]
      else [(1, true), (15, true), (12, true), (14, false)]]
  else
    ![[(2, true), (3, true), (4, true), (5, true), (17, true), (8, true), (9, true), (10, true),
        (11, true), (12, true), (14, false), (1, true)],
      bif up then [(1, false), (14, true), (12, false), (15, false)]
      else [(8, false), (17, false), (5, false), (16, true)],
      [(2, true), (3, true), (4, true), (5, true), (17, true), (8, true), (9, true), (10, true),
        (11, true), (12, true), (14, false), (1, true)],
      [(2, true), (3, true), (4, true), (16, true), (9, true), (10, true), (11, true),
        (15, false)],
      bif up then [(5, true), (17, true), (8, true), (16, false)]
      else [(12, true), (14, false), (1, true), (15, true)]]

/-- The segment of the frame below a side of a cycle, and whether the side runs along it. -/
def cycleEdge (up l : Bool) (s : Fin 5) (k : Fin (chainCycle up l s).length) : Fin 18 × Bool :=
  let x := (cycleEdges up l s).getD k (0, false)
  (Fin.ofNat 18 x.1, x.2)

/-- The weights of one turn round a cycle, counted along its sides. -/
def turnWeight (up l : Bool) (s : Fin 5) (e : Fin 18) : ℤ :=
  List.rec 0 (fun x _ w => cond (Nat.beq x.1 e) (cond x.2 (w + 1) (w - 1)) w) (cycleEdges up l s)

/-- The weights after a step. -/
def moved (up l : Bool) (R : Fin 3 → Fin 18 → ℤ) (s : Fin 5) (c : Fin 3) : Fin 18 → ℤ :=
  if c ∈ member l s then R c + turnWeight up l s else R c

/-- The weights after some steps. -/
def weightAfter (up l : Bool) (P : List (Fin 5)) (R : Fin 3 → Fin 18 → ℤ) : Fin 3 → Fin 18 → ℤ :=
  P.foldl (moved up l) R

/-- The flow along the frame from one point to the next, computed. -/
def valueAt (w : Fin 18 → ℤ) (x y : ℤ × ℤ) : ℤ :=
  intFlowAt w (fun e => (frameEdge e).1) (fun e => (frameEdge e).2) x y

/-- It is that segment. -/
theorem frameEdge_cycleEdge : ∀ up l s k, frameEdge (cycleEdge up l s k).1 =
    bif (cycleEdge up l s k).2 then ((chainCycle up l s).get k, (chainCycle up l s).get (k + 1))
    else ((chainCycle up l s).get (k + 1), (chainCycle up l s).get k) := by
  decide +kernel

/-- The weights of one turn round a cycle. -/
theorem cycleWeight_chainCycle (up l : Bool) (s : Fin 5) :
    cycleWeight (chainCycle up l s) = turnWeight up l s := by
  obtain ⟨hlen, hlt⟩ : (chainCycle up l s).length = (cycleEdges up l s).length ∧
      ∀ x ∈ cycleEdges up l s, x.1 < 18 := by
    revert up l s
    decide
  funext e
  have hsum : ∀ L : List (ℕ × Bool), (List.rec 0
      (fun x _ w => cond (Nat.beq x.1 e) (cond x.2 (w + 1) (w - 1)) w) L : ℤ) =
        (L.map fun x => if x.1 = (e : ℕ) then bif x.2 then 1 else -1 else 0).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons x L ih =>
      dsimp only
      rw [ih, List.map_cons, List.sum_cons]
      by_cases h : x.1 = e
      · cases x.2 <;> simp [h, add_comm, sub_eq_neg_add]
      · simp [h, Bool.eq_false_iff.2 fun k => h (Nat.eq_of_beq_eq_true k)]
  rw [turnWeight, hsum, ← Fin.sum_univ_fun_getElem]
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun j => ?_
  have hj := List.getD_eq_getElem (cycleEdges up l s) (0, false) (finCongr hlen j).2
  have h := frameEdge_cycleEdge up l s j
  obtain ⟨h₁, h₂⟩ := frameEdge_table e (cycleEdge up l s j).1
  have hv : (cycleEdge up l s j).1 = e ↔ (cycleEdges up l s)[(finCongr hlen j : ℕ)].1 = e := by
    rw [← hj, Fin.ext_iff]
    exact Eq.congr_left (Nat.mod_eq_of_lt (hj ▸ hlt _ (List.getElem_mem _)))
  have hb : (cycleEdges up l s)[(finCongr hlen j : ℕ)].2 = (cycleEdge up l s j).2 :=
    congrArg Prod.snd hj.symm
  rw [hb, ← if_congr hv rfl rfl]
  cases hb : (cycleEdge up l s j).2 <;> rw [hb] at h <;>
    simp only [cond_true, cond_false] at h ⊢ <;> rw [h] at h₁ h₂ <;> dsimp only at h₁ h₂
  · rw [if_neg fun k => h₂ ⟨k.2, k.1⟩, if_congr (and_comm.trans h₁) rfl rfl]
    split_ifs <;> rfl
  · rw [if_congr h₁ rfl rfl, if_neg (c := _ ∧ _) h₂, sub_zero]

/-- The flow along a side of a cycle. -/
def sideValue (up l : Bool) (s : Fin 5) (w : Fin 18 → ℤ) (k : Fin (chainCycle up l s).length) : ℤ :=
  bif (cycleEdge up l s k).2 then w (cycleEdge up l s k).1 else -w (cycleEdge up l s k).1

/-- It is the flow between its ends. -/
theorem valueAt_side (up l : Bool) (s : Fin 5) (w : Fin 18 → ℤ)
    (k : Fin (chainCycle up l s).length) : valueAt w ((chainCycle up l s).get k)
      ((chainCycle up l s).get (k + 1)) = sideValue up l s w k := by
  have h := frameEdge_cycleEdge up l s k
  have e := intFlowAt_frame w (cycleEdge up l s k).1
  rw [sideValue]
  cases hb : (cycleEdge up l s k).2 <;> rw [hb] at h <;> rw [h] at e
  · rw [cond_false, ← e, valueAt, intFlowAt, intFlowAt, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun f _ => (neg_sub _ _).symm
  · exact e

/-- The change of a flow at a corner of a cycle. -/
def legTurn (up l : Bool) (s : Fin 5) (w : Fin 18 → ℤ) (k : Fin (chainCycle up l s).length) : ℤ :=
  sideValue up l s w (k - 1) - sideValue up l s w k

/-- Twice the Euler characteristic of the surface of a role in a step. -/
def monoLegs (up l : Bool) (s : Fin 5) (R : Fin 3 → Fin 18 → ℤ) (c : Fin 3) : ℤ :=
  if c ∈ member l s then
    2 - ((Finset.univ.filter fun k => legTurn up l s (R c) k ≠ 0).card : ℤ)
  else 0

/-- Twice the Euler characteristic of the surface of two roles in a step. -/
def biLegs (up l : Bool) (s : Fin 5) (R : Fin 3 → Fin 18 → ℤ) (c d : Fin 3) : ℤ :=
  if (c ∈ member l s ↔ d ∈ member l s) then 0 else
    2 - ((Finset.univ.filter fun k => legTurn up l s (R c) k ≠ legTurn up l s (R d) k).card : ℤ)

/-- Twice the Euler characteristics of a role in a chain. -/
def monoTotal (up l : Bool) : List (Fin 5) → (Fin 3 → Fin 18 → ℤ) → Fin 3 → ℤ
  | [], _, _ => 0
  | s :: P, R, c => monoLegs up l s R c + monoTotal up l P (moved up l R s) c

/-- Twice the Euler characteristics of two roles in a chain. -/
def biTotal (up l : Bool) : List (Fin 5) → (Fin 3 → Fin 18 → ℤ) → Fin 3 → Fin 3 → ℤ
  | [], _, _, _ => 0
  | s :: P, R, c, d => biLegs up l s R c d + biTotal up l P (moved up l R s) c d

/-- The corners, numbered. -/
abbrev Node : Type := Fin (saddlePoints true).length

/-- The corners in the plane. -/
noncomputable def nodePoint (v : Node) : ℝ × ℝ := intPoint ((saddlePoints true).get v)

/-- The segments of the frame at a corner. -/
def nodeEdges (v : Node) : List (Fin 18) :=
  [[12, 13, 14], [11, 12, 15], [10, 11], [9, 10], [8, 9, 16], [7, 8, 17], [5, 6, 17], [4, 5, 16],
    [3, 4], [2, 3], [1, 2, 15], [0, 1, 14]].getD v []

/-- They are those segments. -/
theorem mem_nodeEdges : ∀ v e, e ∈ nodeEdges v ↔
    (frameEdge e).1 = (saddlePoints true).get v ∨ (frameEdge e).2 = (saddlePoints true).get v := by
  decide +kernel

/-- Two roles part at a corner. -/
def PartsAt (R : Fin 3 → Fin 18 → ℤ) (c d : Fin 3) (v : Node) : Prop :=
  PartedList ((nodeEdges v).map fun e => Finset.univ.filter fun c => R c e ≠ 0) c d

/-- Two roles part in a step along a side of its cycle. -/
def PartsOn (up l : Bool) (s : Fin 5) (R : Fin 3 → Fin 18 → ℤ) (c d : Fin 3)
    (k : Fin (chainCycle up l s).length) : Prop :=
  PartedList [Finset.univ.filter fun c => sideValue up l s (R c) k ≠ 0,
    Finset.univ.filter fun c => sideValue up l s (moved up l R s c) k ≠ 0, member l s] c d

/-- Two roles part in a step along a side from one corner to the next. -/
def PartsAlong (up l : Bool) (s : Fin 5) (R : Fin 3 → Fin 18 → ℤ) (c d : Fin 3) (v w : Node) :
    Prop :=
  ∃ k, (chainCycle up l s).get k = (saddlePoints true).get v ∧
    (chainCycle up l s).get (k + 1) = (saddlePoints true).get w ∧ PartsOn up l s R c d k

instance (R : Fin 3 → Fin 18 → ℤ) (c d : Fin 3) (v : Node) : Decidable (PartsAt R c d v) := by
  unfold PartsAt
  infer_instance

instance (up l : Bool) (s : Fin 5) (R : Fin 3 → Fin 18 → ℤ) (c d : Fin 3)
    (k : Fin (chainCycle up l s).length) : Decidable (PartsOn up l s R c d k) := by
  unfold PartsOn
  infer_instance

/-- Where two roles part at the levels of a chain. -/
abbrev levelParts (up l : Bool) (P : List (Fin 5)) (R : Fin 3 → Fin 18 → ℤ) (c d : Fin 3) (k : ℕ) :
    Node → Prop :=
  PartsAt (weightAfter up l (P.take k) R) c d

/-- Where two roles part along the steps of a chain. -/
abbrev sideParts (up l : Bool) (P : List (Fin 5)) (R : Fin 3 → Fin 18 → ℤ) (c d : Fin 3) (k : ℕ) :
    Node → Node → Prop :=
  PartsAlong up l (P.getD k 0) (weightAfter up l (P.take k) R) c d

/-- The cycles run on the frame round corners of the saddle. -/
theorem chainCycle_table : ∀ (up l : Bool) (s : Fin 5),
    IsFrameCycle (chainCycle up l s) ∧ ∀ k, (chainCycle up l s).get k ∈ saddlePoints true := by
  have mem : ∀ (up l : Bool) (s : Fin 5), ∀ x ∈ chainCycle up l s, x ∈ saddlePoints true := by
    decide +kernel
  refine fun up l s => ⟨fun k => ⟨(cycleEdge up l s k).1, ?_⟩, fun k =>
    mem up l s _ (List.get_mem _ _)⟩
  have h := frameEdge_cycleEdge up l s k
  cases hb : (cycleEdge up l s k).2 <;> rw [hb] at h
  exacts [.inr h, .inl h]

/-- The turns round one of the cycles. -/
theorem polygonTurns_chainCycle (up l : Bool) (s : Fin 5) (p q : ℝ × ℝ) :
    polygonTurns (fun k => intPoint ((chainCycle up l s).get k)) p q =
      frameFlow (turnWeight up l s) p q := by
  rw [polygonTurns_eq_frameFlow (chainCycle_table up l s).1, cycleWeight_chainCycle]

/-- A corner is a numbered one. -/
theorem exists_nodePoint {x : ℤ × ℤ} (hx : x ∈ saddlePoints true) :
    ∃ v : Node, (saddlePoints true).get v = x :=
  List.mem_iff_get.1 hx

/-- The numbered corners differ. -/
theorem nodePoint_injective : Function.Injective nodePoint :=
  intPoint_injective.comp (saddlePoints_get_injective true)

/-- **A flow along a segment of the frame** at a point vanishes exactly with its weight. -/
theorem frameFlow_eq_of_edge {x : ℤ × ℤ} (e : Fin 18) {z : ℤ × ℤ}
    (h : (frameEdge e).1 = x ∧ (frameEdge e).2 = z ∨ (frameEdge e).2 = x ∧ (frameEdge e).1 = z)
    (w : Fin 18 → ℤ) :
    (frameFlow w (intPoint x) (intPoint z) = 0 ↔ w e = 0) := by
  show intFlow w _ _ _ _ = 0 ↔ _
  rw [intFlow_intPoint]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [intFlowAt_frame]
  · rw [← intFlowAt_frame w e]
    simp only [intFlowAt]
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
    refine Iff.of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun f _ => ?_))
    rw [neg_sub]

variable {N : ℕ} {up l : Bool} {Γ Γ' : PlaneWeb}

/-- At the corners the flows of the pigments are those of their weights. -/
def IsReading (Γ : PlaneWeb) (γ : Fin Γ.numEdges → Finset (Fin N)) (W : Fin N → Fin 18 → ℤ) :
    Prop :=
  ∀ i, ∀ x ∈ saddlePoints true, ∀ q,
    Γ.pigmentFlow γ i (intPoint x) q = frameFlow (W i) (intPoint x) q

section Reading

variable {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
  {R : Fin 3 → Fin 18 → ℤ} {ρ : Fin N → Fin 3}

/-- From a corner to a point of the frame the flow is the value. -/
theorem IsReading.pigmentFlow_eq {W : Fin N → Fin 18 → ℤ} (h : IsReading Γ γ W) (i : Fin N)
    {x : ℤ × ℤ} (hx : x ∈ saddlePoints true) (z : ℤ × ℤ) :
    Γ.pigmentFlow γ i (intPoint x) (intPoint z) = valueAt (W i) x z :=
  (h i x hx _).trans (intFlow_intPoint _ _ _ x z)

/-- Flows added along the frame add to a reading. -/
theorem IsReading.add {W D : Fin N → Fin 18 → ℤ} (h : IsReading Γ γ W)
    (hD : ∀ i p q, Γ'.pigmentFlow γ' i p q = Γ.pigmentFlow γ i p q + frameFlow (D i) p q) :
    IsReading Γ' γ' fun i => W i + D i :=
  fun i x hx q => by rw [hD, h i x hx, ← frameFlow_add]

/-- Sets part as the sets of their roles. -/
theorem parted_iff_partedList_roles {S : Set (Finset (Fin N))} {L : List (Finset (Fin 3))}
    (h₁ : ∀ s ∈ S, s.Nonempty → ∃ t ∈ L, ∀ i, i ∈ s ↔ ρ i ∈ t)
    (h₂ : ∀ t ∈ L, ∃ s ∈ S, ∀ i, i ∈ s ↔ ρ i ∈ t) (i j : Fin N) :
    Parted S i j ↔ PartedList L (ρ i) (ρ j) := by
  constructor
  · rintro ⟨⟨s, hs, hi, hj⟩, t, ht, tj, ti⟩
    obtain ⟨s', hs', es⟩ := h₁ s hs ⟨i, hi⟩
    obtain ⟨t', ht', et⟩ := h₁ t ht ⟨j, tj⟩
    exact ⟨⟨s', hs', (es i).1 hi, fun k => hj ((es j).2 k)⟩,
      t', ht', (et j).1 tj, fun k => ti ((et i).2 k)⟩
  · rintro ⟨⟨s, hs, hi, hj⟩, t, ht, tj, ti⟩
    obtain ⟨s', hs', es⟩ := h₂ s hs
    obtain ⟨t', ht', et⟩ := h₂ t ht
    exact ⟨⟨s', hs', (es i).2 hi, fun k => hj ((es j).1 k)⟩,
      t', ht', (et j).2 tj, fun k => ti ((et i).1 k)⟩

/-- **At a corner pigments part as their roles do.** -/
theorem parted_coloursAt_node (h : IsReading Γ γ fun i => R (ρ i)) (v : Node) (i j : Fin N) :
    Parted (Γ.coloursAt γ (nodePoint v)) i j ↔ PartsAt R (ρ i) (ρ j) v := by
  rw [Γ.parted_coloursAt_iff]
  have hx := List.get_mem (saddlePoints true) v
  have key : ∀ (e : Fin 18) z, ((frameEdge e).1 = (saddlePoints true).get v ∧
      (frameEdge e).2 = z ∨ (frameEdge e).2 = (saddlePoints true).get v ∧ (frameEdge e).1 = z) →
      ∀ a, a ∈ Γ.flowColour γ (nodePoint v) (intPoint z) ↔
        ρ a ∈ Finset.univ.filter fun c => R c e ≠ 0 := by
    intro e z he a
    rw [Γ.mem_flowColour, nodePoint, h a _ hx, ne_eq, frameFlow_eq_of_edge e he]
    simp
  refine parted_iff_partedList_roles ?_ ?_ i j
  · rintro _ ⟨q, rfl⟩ ⟨a, ha⟩
    rw [Γ.mem_flowColour, nodePoint, h a _ hx] at ha
    obtain ⟨e, -, ⟨he, rfl⟩ | ⟨he, rfl⟩⟩ := exists_edge_of_frameFlow ha
    · exact ⟨_, List.mem_map.2 ⟨e, (mem_nodeEdges v e).2 (.inl he), rfl⟩, key e _ (.inl ⟨he, rfl⟩)⟩
    · exact ⟨_, List.mem_map.2 ⟨e, (mem_nodeEdges v e).2 (.inr he), rfl⟩, key e _ (.inr ⟨he, rfl⟩)⟩
  · intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
    rcases (mem_nodeEdges v e).1 he with he' | he'
    exacts [⟨_, ⟨_, rfl⟩, key e _ (.inl ⟨he', rfl⟩)⟩, ⟨_, ⟨_, rfl⟩, key e _ (.inr ⟨he', rfl⟩)⟩]

variable {s : Fin 5} {S : Finset (Fin N)}

/-- The flows after a step. -/
theorem pigmentFlow_step (hS : ∀ i, i ∈ S ↔ ρ i ∈ member l s)
    (hstep : IsPigmentStep γ γ' S fun k => intPoint ((chainCycle up l s).get k)) (i : Fin N)
    (p q : ℝ × ℝ) : Γ'.pigmentFlow γ' i p q =
      Γ.pigmentFlow γ i p q + frameFlow (moved up l R s (ρ i) - R (ρ i)) p q := by
  rw [hstep i p q, polygonTurns_chainCycle]
  by_cases hi : i ∈ S
  · simp [moved, (hS i).1 hi, hi]
  · simp [moved, mt (hS i).2 hi, hi, frameFlow, intFlow]

/-- A step moves a reading by the roles. -/
theorem IsReading.step (h : IsReading Γ γ fun i => R (ρ i)) (hS : ∀ i, i ∈ S ↔ ρ i ∈ member l s)
    (hstep : IsPigmentStep γ γ' S fun k => intPoint ((chainCycle up l s).get k)) :
    IsReading Γ' γ' fun i => moved up l R s (ρ i) := by
  simpa using h.add (D := fun i => moved up l R s (ρ i) - R (ρ i)) (pigmentFlow_step hS hstep)

/-- **Along a side pigments part as their roles do.** -/
theorem parted_rim_side (h : IsReading Γ γ fun i => R (ρ i))
    (hS : ∀ i, i ∈ S ↔ ρ i ∈ member l s)
    (hstep : IsPigmentStep γ γ' S fun k => intPoint ((chainCycle up l s).get k))
    (k : Fin (chainCycle up l s).length) (i j : Fin N) :
    Parted (rimColours (fun k => intPoint ((chainCycle up l s).get k)) γ γ' S
        (intPoint ((chainCycle up l s).get k)) (intPoint ((chainCycle up l s).get (k + 1)))) i j ↔
      PartsOn up l s R (ρ i) (ρ j) k := by
  rw [parted_rimColours_iff]
  have hx := (chainCycle_table up l s).2 k
  have e₁ : ∀ a, a ∈ Γ.flowColour γ (intPoint ((chainCycle up l s).get k))
      (intPoint ((chainCycle up l s).get (k + 1))) ↔ sideValue up l s (R (ρ a)) k ≠ 0 := fun a => by
    rw [Γ.mem_flowColour, h.pigmentFlow_eq a hx, valueAt_side]
  have e₂ : ∀ a, a ∈ Γ'.flowColour γ' (intPoint ((chainCycle up l s).get k))
      (intPoint ((chainCycle up l s).get (k + 1))) ↔
        sideValue up l s (moved up l R s (ρ a)) k ≠ 0 :=
    fun a => by rw [Γ'.mem_flowColour, (h.step hS hstep).pigmentFlow_eq a hx, valueAt_side]
  refine parted_iff_partedList_roles ?_ ?_ i j
  · rintro t (rfl | rfl | ⟨-, rfl⟩) -
    exacts [⟨_, List.mem_cons_self, by simpa using e₁⟩,
      ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simpa using e₂⟩,
      ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hS⟩]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨_, .inl rfl, by simpa using e₁⟩, ⟨_, .inr (.inl rfl), by simpa using e₂⟩,
      _, .inr (.inr ⟨⟨k, rfl⟩, rfl⟩), hS⟩

end Reading

/-- The corner of a point. -/
noncomputable def nodeOf (p : ℝ × ℝ) : Option Node :=
  open Classical in if h : ∃ v, nodePoint v = p then some h.choose else none

/-- A corner is its own. -/
theorem nodeOf_nodePoint (v : Node) : nodeOf (nodePoint v) = some v := by
  classical
  have h : ∃ w, nodePoint w = nodePoint v := ⟨v, rfl⟩
  rw [nodeOf, dif_pos h, nodePoint_injective h.choose_spec]

/-- What has a corner is it. -/
theorem eq_of_nodeOf {p : ℝ × ℝ} {v : Node} (h : nodeOf p = some v) : nodePoint v = p := by
  classical
  unfold nodeOf at h
  split_ifs at h with he
  rw [← Option.some.inj h]
  exact he.choose_spec

/-- **What a chain does to a reading**: the flows, the decoration, the surfaces and the arcs,
contracted to the corners, are those of the roles. -/
structure IsHistory (up l : Bool) (s : Fin 5) (P : List (Fin 5)) (R : Fin 3 → Fin 18 → ℤ)
    (ρ : Fin N → Fin 3) (W : SlabFoam Γ Γ') (y : Colouring N W.toFoam) : Prop where
  /-- The flows at the top. -/
  flow : ∀ i p q, Γ'.pigmentFlow (W.topPigments y) i p q =
    Γ.pigmentFlow (W.bottomPigments y) i p q +
      frameFlow (weightAfter up l (s :: P) R (ρ i) - R (ρ i)) p q
  /-- There is no decoration. -/
  numerator : W.numerator y = 1
  /-- The surfaces of one pigment. -/
  mono : ∀ i, 2 * eulerChar W.vertex (y.monochrome i) = monoTotal up l (s :: P) R (ρ i)
  /-- The surfaces of two pigments. -/
  bi : ∀ i j, 2 * eulerChar W.vertex (y.bichrome i j) = biTotal up l (s :: P) R (ρ i) (ρ j)
  /-- The arcs. -/
  arcs : ∀ i j, ∃ A B, SlabFoam.HasArcs y i j
      (Relation.Map (SlabFoam.LevelArc A B (P.length + 1)) (SlabFoam.levelPoint P.length)
        (SlabFoam.levelPoint P.length)) ∧
    (A 0 = fun p => Parted (Γ.coloursAt (W.bottomPigments y) p) i j) ∧
    (A (P.length + 1) = fun p => Parted (Γ'.coloursAt (W.topPigments y) p) i j) ∧
    SlabFoam.IsContraction A B (P.length + 1) nodePoint nodeOf
      (levelParts up l (s :: P) R (ρ i) (ρ j)) (sideParts up l (s :: P) R (ρ i) (ρ j))

/-- **One step.** -/
theorem isHistory_slab {s : Fin 5} {m : ℕ} {left : Bool} {R : Fin 3 → Fin 18 → ℤ}
    {ρ : Fin N → Fin 3}
    (h : IsCycleStep Γ Γ' m (fun k => intPoint ((chainCycle up l s).get k)) left)
    (y : Colouring N h.foam) (hS : ∀ i, i ∈ y.1 h.membraneFacet ↔ ρ i ∈ member l s)
    (hr : IsReading Γ ((h.slab 1).bottomPigments y) fun i => R (ρ i)) :
    IsHistory up l s [] R ρ (h.slab 1) y := by
  classical
  have hstep := h.isPigmentStep 1 y
  have turn : ∀ i k, turnFlow Γ ((h.slab 1).bottomPigments y)
      (fun k => intPoint ((chainCycle up l s).get k)) i k =
        legTurn up l s (R (ρ i)) k := fun i k => by
    have e := valueAt_side up l s (R (ρ i)) (k - 1)
    rw [sub_add_cancel] at e
    simp only [turnFlow, legTurn]
    rw [hr.pigmentFlow_eq i ((chainCycle_table up l s).2 _),
      hr.pigmentFlow_eq i ((chainCycle_table up l s).2 _), e, valueAt_side]
  refine ⟨pigmentFlow_step hS hstep, (h.numerator_slab 1 y).trans (by simp),
    fun i => ?_, fun i j => ?_, fun i j => ?_⟩
  · refine (h.two_mul_eulerChar_monochrome 1 y i).trans ?_
    simp only [monoTotal, monoLegs, turn, hS, add_zero]
  · refine (h.two_mul_eulerChar_bichrome 1 y i j).trans ?_
    simp only [biTotal, biLegs, turn, hS, add_zero]
  set γ := (h.slab 1).bottomPigments y
  set γ' := (h.slab 1).topPigments y
  let A : ℕ → ℝ × ℝ → Prop := fun k => k.casesOn (fun p => Parted (Γ.coloursAt γ p) i j)
    fun _ p => Parted (Γ'.coloursAt γ' p) i j
  let B : ℕ → ℝ × ℝ → ℝ × ℝ → Prop := fun _ p q => Parted
    (rimColours (fun k => intPoint ((chainCycle up l s).get k)) γ γ' (y.1 h.membraneFacet) p q) i j
  refine ⟨A, B, ?_, rfl, rfl, nodeOf_nodePoint, fun p k hp hk => ?_, fun p v k hp hne _ => ?_,
    fun v k hk => ?_, fun k p q hk hB => ?_, fun k v w hk hB => ?_⟩
  · rw [List.length_nil, ← SlabFoam.stepArc_levelArc (A := A) (B := B)]
    exact SlabFoam.hasArcs_cycleStep (W := h.slab 1) (Equiv.refl _) (fun _ => rfl)
      h.flowStep.isFanTriangulation y (fun t => congrFun (h.pigments_eq 1 y) t) i j
  · cases k with
    | zero => exact Iff.rfl
    | succ k =>
      refine parted_coloursAt_congr_of_step hstep ?_ i j
      rintro ⟨d, rfl⟩
      obtain ⟨v, hv⟩ := exists_nodePoint ((chainCycle_table up l s).2 d)
      exact Option.some_ne_none v ((nodeOf_nodePoint v).symm.trans (by rw [nodePoint, hv, hp]))
  · exact absurd (eq_of_nodeOf hp).symm hne
  · cases k with
    | zero => exact parted_coloursAt_node hr v i j
    | succ k =>
      obtain rfl : k = 0 := Nat.le_zero.1 (Nat.le_of_succ_le_succ hk)
      exact parted_coloursAt_node (hr.step hS hstep) v i j
  · obtain rfl : k = 0 := Nat.lt_one_iff.1 hk
    obtain ⟨d, hd⟩ := exists_corner_of_parted_rimColours hstep hB
    obtain ⟨v, hv⟩ := exists_nodePoint ((chainCycle_table up l s).2 d)
    obtain ⟨w, hw⟩ := exists_nodePoint ((chainCycle_table up l s).2 (d + 1))
    rcases Sym2.eq_iff.1 hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hrel : sideParts up l [s] R (ρ i) (ρ j) 0 v w :=
        ⟨d, hv.symm, hw.symm, (parted_rim_side hr hS hstep d i j).1 hB⟩
      exact ⟨v, w, by rw [← nodeOf_nodePoint v, nodePoint, hv],
        by rw [← nodeOf_nodePoint w, nodePoint, hw], by rw [nodePoint, hv]; exact .refl _,
        .rel _ _ hrel, w, .inl hrel⟩
    · have hB' : Parted (rimColours (fun k => intPoint ((chainCycle up l s).get k)) γ γ'
          (y.1 h.membraneFacet) (intPoint ((chainCycle up l s).get d))
          (intPoint ((chainCycle up l s).get (d + 1)))) i j := by
        simpa only [B, rimColours, Sym2.eq_swap (a := intPoint ((chainCycle up l s).get (d + 1)))]
          using hB
      have hrel : sideParts up l [s] R (ρ i) (ρ j) 0 v w :=
        ⟨d, hv.symm, hw.symm, (parted_rim_side hr hS hstep d i j).1 hB'⟩
      exact ⟨w, v, by rw [← nodeOf_nodePoint w, nodePoint, hw],
        by rw [← nodeOf_nodePoint v, nodePoint, hv], by rw [nodePoint, hw]; exact .refl _,
        .symm _ _ (.rel _ _ hrel), v, .inr hrel⟩
  · obtain rfl : k = 0 := Nat.lt_one_iff.1 hk
    obtain ⟨d, hv, hw, hp⟩ := hB
    refine .rel _ _ ?_
    rw [nodePoint, nodePoint, ← hv, ← hw]
    exact (parted_rim_side hr hS hstep d i j).2 hp

open Classical in
/-- **One more step below.** -/
theorem IsHistory.stack {Γ₁ : PlaneWeb} {s s' : Fin 5} {P : List (Fin 5)}
    {R : Fin 3 → Fin 18 → ℤ} {ρ : Fin N → Fin 3} {W : SlabFoam Γ Γ₁} {W' : SlabFoam Γ₁ Γ'}
    (c : Colouring N (W.stack W').toFoam)
    (h₁ : IsHistory up l s [] R ρ W (W.lowerColouring W' c))
    (h₂ : IsHistory up l s' P (moved up l R s) ρ W' (W.upperColouring W' c)) :
    IsHistory up l s (s' :: P) R ρ (W.stack W') c := by
  have hm := W.topPigments_lowerColouring W' c
  have hb := W.bottomPigments_stack W' c
  have ht := W.topPigments_stack W' c
  have hγ := W.isColouring_topPigments (W.lowerColouring W' c)
  refine ⟨fun i p q => ?_, ?_, fun i => ?_, fun i j => ?_, fun i j => ?_⟩
  · rw [ht, hb, h₂.flow i p q, ← hm, h₁.flow i p q, add_assoc, ← frameFlow_add]
    congr 2
    exact sub_add_sub_cancel' _ _ _
  · rw [SlabFoam.numerator_stack, h₁.numerator, h₂.numerator, one_mul]
  · rw [SlabFoam.eulerChar_monochrome_stack, hγ.eulerOf_monochrome, sub_zero, mul_add,
      h₁.mono, h₂.mono]
    simp [monoTotal]
  · rw [SlabFoam.eulerChar_bichrome_stack, PlaneWeb.eulerOf_bichrome hγ, sub_zero, mul_add,
      h₁.bi, h₂.bi]
    simp [biTotal]
  obtain ⟨A, B, hA, a₀, a₁, cA⟩ := h₁.arcs i j
  obtain ⟨A₂, B₂, hA₂, b₀, b₁, cA₂⟩ := h₂.arcs i j
  have e : A 1 = A₂ 0 := by
    rw [b₀, ← hm]
    exact a₁
  refine ⟨fun k => k.casesOn (A 0) A₂, fun k => k.casesOn (B 0) B₂, ?_, ?_, ?_,
    cA.cons cA₂ (A'' := levelParts up l (s :: s' :: P) R (ρ i) (ρ j))
      (B'' := sideParts up l (s :: s' :: P) R (ρ i) (ρ j)) e rfl (fun _ => rfl) rfl fun _ => rfl⟩
  · have := SlabFoam.HasArcs.stack W W' c hA hA₂
    rw [List.length_nil, ← SlabFoam.stepArc_levelArc (A := A) (B := B), e] at this
    rw [List.length_cons]
    exact (SlabFoam.stackArc_levelArc (A := fun k => k.casesOn (A 0) A₂)
      (B := fun k => k.casesOn (B 0) B₂) P.length) ▸ this
  · rw [hb]
    exact a₀
  · rw [ht]
    exact b₁

end FloerLinks.StandardAntiBigon
