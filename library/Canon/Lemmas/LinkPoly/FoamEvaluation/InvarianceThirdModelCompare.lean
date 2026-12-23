/-
Surfaces and arcs of coloured chains of the local model in packed numbers.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelWebs
import Mathlib.Tactic.WLOG

/-!
# Comparing coloured chains in packed numbers

The Euler characteristics and the arcs of two pigments are read off the packed masks.  They do not
depend on the order of the pigments and are empty for equal pigments, and a chain with the masks of
three pigments has no arcs at a fourth.  So two such chains have the same data once they do at the
decreasing pairs.

* `GlFoam.BraidModel.euler_unpack`: the Euler characteristics.
* `GlFoam.BraidModel.packedClasses_eq`: the classes of the arcs.
* `GlFoam.BraidModel.agree_of_agreeHalf`: **the packed comparison suffices.**
-/

namespace GlFoam.BraidModel

open Numerals QuickDecide

/-! ### The surfaces -/

/-- The edges that one of two pigments is on and the other is not, in the places `4 * k`. -/
def apart (a b p : ℕ) : ℕ := Nat.xor (Nat.shiftRight p a) (Nat.shiftRight p b)

/-- The places of the edges at a node. -/
def nodeMark (v : ℕ) : ℕ := foldOf (edgesAt v) 0 fun k n => Nat.lor (edgeMark k) n

/-- How often a walk starts at a node of the marked edges along another edge. -/
def corners (B : ℕ) (w : List (ℕ × Bool)) : ℕ :=
  foldOf w 0 fun x n => meet B (edgeMark x.1) n
    (meet B (nodeMark (Bool.casesOn x.2 (target x.1) (source x.1))) (Nat.succ n) n)

/-- The Euler characteristic of the surface between two pigments in a packed chain. -/
def packedEuler (a b : ℕ) : List Step → ℕ → List (ℕ × ℕ) → ℤ
  | s :: P, p, (S, q) :: h => meet (apart a b S) 1
      (1 - corners (apart a b p) s.walk + packedEuler a b P q h) (packedEuler a b P q h)
  | _, _, _ => 0

theorem meets_node {B v : ℕ} :
    B &&& nodeMark v = 0 ↔ ∀ k ∈ edgesAt v, B.testBit (4 * k) = false := by
  rw [nodeMark, foldOf_eq]
  induction edgesAt v with
  | nil => simp
  | cons k L ih =>
    rw [List.foldr_cons, List.forall_mem_cons, ← ih, ← meets_edge]
    change B &&& (edgeMark k ||| _) = 0 ↔ _
    rw [Nat.and_or_distrib_left, Nat.or_eq_zero_iff]

theorem testBit_apart {a b : ℕ} (ha : a < 4) (hb : b < 4) (p k : ℕ) :
    (apart a b p).testBit (4 * k) = separates a b (cell p k) := by
  change ((p >>> a) ^^^ (p >>> b)).testBit (4 * k) = _
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_shiftRight, separates, hasBit, hasBit,
    testBit_cell, testBit_cell, decide_eq_true ha, decide_eq_true hb, Nat.add_comm a,
    Nat.add_comm b]
  rfl

/-- The Euler characteristic in a step. -/
theorem stepEuler_unpack {a b : ℕ} (ha : a < 4) (hb : b < 4) {s : Step}
    (hs : ∀ x ∈ s.walk, x.1 < 21) (p S : ℕ) :
    stepEuler (separates a b) s (unpack p) S =
      if separates a b S then 1 - (corners (apart a b p) s.walk : ℤ) else 0 := by
  rw [stepEuler]
  refine if_congr Iff.rfl ?_ rfl
  suffices h : (s.walk.filter fun x => separates a b ((unpack p).getD x.1 0)).length +
      corners (apart a b p) s.walk = (s.walk.filter fun x =>
        (edgesAt (if x.2 then source x.1 else target x.1)).any fun k =>
          separates a b ((unpack p).getD k 0)).length by
    rw [← h]
    omega
  generalize s.walk = w at hs
  induction w with
  | nil => rfl
  | cons x w ih =>
    have ih := ih fun y hy => hs y (List.mem_cons_of_mem x hy)
    obtain ⟨⟨v₁, h₁⟩, v₂, h₂⟩ := mem_edgesAt_ends x.1 (hs x List.mem_cons_self)
    have hx : x.1 < 27 := (hs x List.mem_cons_self).trans (by decide)
    have hc : corners (apart a b p) (x :: w) =
        if apart a b p &&& edgeMark x.1 = 0 then
          if apart a b p &&& nodeMark (if x.2 then source x.1 else target x.1) = 0 then
            corners (apart a b p) w else corners (apart a b p) w + 1
        else corners (apart a b p) w := by
      rw [corners, foldOf_eq, List.foldr_cons, ← foldOf_eq, ← corners, meet_eq, meet_eq]
      cases x.2 <;> rfl
    have hv : x.1 ∈ edgesAt (if x.2 then source x.1 else target x.1) ∧
        ∀ j ∈ edgesAt (if x.2 then source x.1 else target x.1), j < 27 := by
      split
      exacts [⟨h₁, (edgesAt_split _ v₁).2⟩, ⟨h₂, (edgesAt_split _ v₂).2⟩]
    rw [List.filter_cons, List.filter_cons]
    generalize (if x.2 then source x.1 else target x.1) = v at hc hv ⊢
    have he : apart a b p &&& edgeMark x.1 = 0 ↔
        ¬ separates a b ((unpack p).getD x.1 0) = true := by
      rw [meets_edge, testBit_apart ha hb, getD_unpack hx, Bool.not_eq_true]
    have hn : apart a b p &&& nodeMark v = 0 ↔
        ¬ ((edgesAt v).any fun k => separates a b ((unpack p).getD k 0)) = true := by
      rw [meets_node, Bool.not_eq_true, List.any_eq_false]
      exact forall₂_congr fun k hk => by
        rw [testBit_apart ha hb, getD_unpack (hv.2 k hk), Bool.not_eq_true]
    rw [hc]
    by_cases e : separates a b ((unpack p).getD x.1 0) = true
    · have e' : ((edgesAt v).any fun k => separates a b ((unpack p).getD k 0)) = true :=
        List.any_eq_true.2 ⟨x.1, hv.1, e⟩
      simp only [e, e', he, not_true, if_true, if_false, List.length_cons]
      omega
    · by_cases e' : ((edgesAt v).any fun k => separates a b ((unpack p).getD k 0)) = true <;>
        simp only [e, e', he, hn, not_true, not_false_eq_true, Bool.false_eq_true, if_true,
          if_false, List.length_cons] <;> omega

/-- The first cell of a mask. -/
theorem hasBit_cell_zero {a : ℕ} (ha : a < 4) (S : ℕ) : hasBit (cell S 0) a = hasBit S a := by
  rw [hasBit, testBit_cell, decide_eq_true ha, Nat.mul_zero, Nat.zero_add, Bool.true_and, hasBit]

/-- **The packed Euler characteristics.** -/
theorem euler_unpack {a b : ℕ} (ha : a < 4) (hb : b < 4) : ∀ {P : List Step},
    (∀ s ∈ P, ∀ x ∈ s.walk, x.1 < 21) → ∀ (p : ℕ) (h : List (ℕ × ℕ)),
      euler (separates a b) P (unpack p) (unpackChain h) = packedEuler a b P p h
  | [], _, _, _ => by simp [euler, packedEuler]
  | _ :: _, _, _, [] => by simp [euler, packedEuler, unpackChain]
  | s :: P, hP, p, (S, q) :: h => by
    have ih := euler_unpack ha hb fun t ht => hP t (List.mem_cons_of_mem s ht)
    have hS : apart a b S &&& 1 = 0 ↔ ¬ separates a b S = true := by
      change apart a b S &&& edgeMark 0 = 0 ↔ _
      rw [meets_edge, testBit_apart ha hb, separates, hasBit_cell_zero ha, hasBit_cell_zero hb,
        Bool.not_eq_true]
      rfl
    change stepEuler _ s _ S + euler _ P (unpack q) (unpackChain h) = _
    rw [ih, stepEuler_unpack ha hb (hP s List.mem_cons_self), packedEuler, meet_eq]
    by_cases e : separates a b S = true
    · rw [if_pos e, if_neg (mt hS.1 (not_not.2 e))]
    · rw [if_neg e, if_pos (hS.2 e), Int.zero_add]

/-! ### The arcs -/

/-- The edges that the first of two pigments is on and the second is not. -/
def lone (a b p : ℕ) : ℕ := Nat.land (apart a b p) (Nat.shiftRight p a)

theorem testBit_lone {a b : ℕ} (ha : a < 4) (hb : b < 4) (p k : ℕ) :
    (lone a b p).testBit (4 * k) = (hasBit (cell p k) a && !hasBit (cell p k) b) := by
  change (apart a b p &&& p >>> a).testBit (4 * k) = _
  rw [Nat.testBit_and, testBit_apart ha hb, separates, Nat.testBit_shiftRight, Nat.add_comm a,
    hasBit, hasBit, testBit_cell, testBit_cell, decide_eq_true ha, decide_eq_true hb]
  cases p.testBit (4 * k + a) <;> cases p.testBit (4 * k + b) <;> rfl

/-- Join the places marked in `m` among the classes `cs`, the union growing from `c`. -/
def joinMarks (m : ℕ) (cs : List ℕ) (c : ℕ) (k : List ℕ → List ℕ) : List ℕ :=
  List.rec (motive := fun _ => ℕ → (List ℕ → List ℕ) → List ℕ)
    (fun c k => numeralThen c fun c => c :: k [])
    (fun d _ ih c k => meet d m (ih (Nat.lor c d) k) (ih c fun r => k (d :: r))) cs c k

/-- Joining marked places. -/
theorem joinMarks_eq (m : ℕ) : ∀ (cs : List ℕ) (c : ℕ) (k : List ℕ → List ℕ),
    joinMarks m cs c k = (cs.filter fun d => d &&& m != 0).foldl (· ||| ·) c ::
      k (cs.filter fun d => !(d &&& m != 0))
  | [], c, k => numeralThen_eq c fun c => c :: k []
  | d :: cs, c, k => by
    have ih := joinMarks_eq m cs
    change meet d m (joinMarks m cs (c ||| d) k) (joinMarks m cs c fun r => k (d :: r)) = _
    rw [meet_eq, ih, ih]
    by_cases h : d &&& m = 0 <;> simp [h]

/-- Join the places marked in `m`. -/
def joinAt (m : ℕ) (cs : List ℕ) : List ℕ := numeralThen m fun m => joinMarks m cs m id

/-- Joining two places. -/
theorem joinAt_eq (i j : ℕ) (cs : List ℕ) : joinAt (1 <<< i ||| 1 <<< j) cs = join cs (i, j) := by
  rw [joinAt, numeralThen_eq, joinMarks_eq, join, List.partition_eq_filter_filter]
  rfl

/-- The nodes at which two pigments part that are alone on the edges `U` and `V`. -/
def partedNodes (U V : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ) id
    (fun v k L => meet U (nodeMark v) (meet V (nodeMark v) (k (v :: L)) (k L)) (k L)) 16 []

/-- Join some nodes at the level `n` to those above them. -/
def joinNodes (n : ℕ) (L cs : List ℕ) : List ℕ :=
  foldTo L cs fun cs v => joinAt (Nat.shiftLeft 65537 (Nat.add (Nat.mul 16 n) v)) cs

/-- Join the ends of the edges of a walk at which two pigments part, at the level `n`.  The walk
must stay on the edges below `21`, as that of a step does: at a leg the outside `16` would be the
first node of the next level. -/
def joinWalk (U V n : ℕ) (w : List (ℕ × Bool)) (cs : List ℕ) : List ℕ :=
  foldTo w cs fun cs x => meet U (edgeMark x.1) (meet V (edgeMark x.1)
    (joinAt (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1 (source x.1)) (Nat.shiftLeft 1 (target x.1)))
      (Nat.mul 16 n)) cs) cs) cs

/-- The places of all edges. -/
def allEdges : ℕ := 0x111111111111111111111111111

/-- The classes of the arcs of two pigments in a packed chain, joined to `cs`. -/
def packedClasses (a b : ℕ) : List Step → ℕ → List (ℕ × ℕ) → ℕ → List ℕ → List ℕ
  | s :: P, p, (S, q) :: h, n, cs =>
    numeralThen (lone a b p) fun U => numeralThen (lone b a p) fun V =>
    numeralThen (lone a b q) fun U' => numeralThen (lone b a q) fun V' =>
    numeralThen (Nat.lor (Nat.lor U U') (Nat.mul allEdges (Nat.land 1 (lone a b S)))) fun X =>
    numeralThen (Nat.lor (Nat.lor V V') (Nat.mul allEdges (Nat.land 1 (lone b a S)))) fun Y =>
    packedClasses a b P q h (Nat.add n 2) (joinWalk X Y (Nat.succ n) s.walk
      (joinNodes (Nat.succ n) (partedNodes U' V') (joinNodes n (partedNodes U V) cs)))
  | _, _, _, _, cs => cs

theorem partedAt_unpack {a b : ℕ} (ha : a < 4) (hb : b < 4) {v : ℕ} (hv : v < 16) (p : ℕ) :
    partedAt (unpack p) v a b = true ↔
      lone a b p &&& nodeMark v ≠ 0 ∧ lone b a p &&& nodeMark v ≠ 0 := by
  rw [partedAt, parted, Bool.and_eq_true, List.any_map, List.any_map, List.any_eq_true,
    List.any_eq_true, Ne, Ne, meets_node, meets_node]
  push Not
  refine and_congr ?_ ?_ <;> refine exists_congr fun k => and_congr_right fun hk => ?_ <;>
    rw [Function.comp_apply, getD_unpack ((edgesAt_split v hv).2 k hk), testBit_lone,
      Bool.ne_false_iff] <;> assumption

/-- The parted nodes. -/
theorem partedNodes_eq {a b : ℕ} (ha : a < 4) (hb : b < 4) (p : ℕ) :
    partedNodes (lone a b p) (lone b a p) =
      (List.range 16).filter fun v => partedAt (unpack p) v a b := by
  suffices h : ∀ N ≤ 16, ∀ L, (Nat.rec (motive := fun _ => List ℕ → List ℕ) id
      (fun v k L => meet (lone a b p) (nodeMark v)
        (meet (lone b a p) (nodeMark v) (k (v :: L)) (k L)) (k L)) N : List ℕ → List ℕ) L =
      ((List.range N).filter fun v => partedAt (unpack p) v a b) ++ L by
    exact (h 16 le_rfl []).trans (List.append_nil _)
  intro N hN
  induction N with
  | zero => exact fun _ => rfl
  | succ N ih =>
    intro L
    have ih := ih (by omega)
    have e := partedAt_unpack ha hb (v := N) (by omega) p
    rw [List.range_succ, List.filter_append, List.filter_singleton, List.append_assoc]
    change meet _ _ (meet _ _ _ _) _ = _
    rw [meet_eq, meet_eq]
    cases hp : partedAt (unpack p) N a b
    · rw [hp] at e
      split
      · exact ih L
      · next h₁ =>
        split
        · exact ih L
        · next h₂ => exact absurd (e.2 ⟨h₁, h₂⟩) Bool.false_ne_true
    · obtain ⟨h₁, h₂⟩ := e.1 hp
      rw [if_neg h₁, if_neg h₂]
      exact ih _

/-- The arcs up from some nodes. -/
theorem joinNodes_eq (n : ℕ) (L cs : List ℕ) :
    joinNodes n L cs = (L.map fun v => (16 * n + v, 16 * (n + 1) + v)).foldl join cs := by
  have two : ∀ x, 65537 <<< x = 1 <<< x ||| 1 <<< (16 + x) := fun x => by
    rw [Nat.shiftLeft_add 1 16, ← Nat.shiftLeft_or_distrib]
    rfl
  rw [joinNodes, foldTo_eq, List.foldl_map]
  refine congrArg (fun f => L.foldl f cs) (funext₂ fun cs v => ?_)
  rw [← joinAt_eq, show 16 * (n + 1) + v = 16 + (16 * n + v) by omega, ← two]
  rfl

/-- The arcs along a walk. -/
theorem joinWalk_eq {a b : ℕ} (ha : a < 4) (hb : b < 4) (p q S n : ℕ) {w : List (ℕ × Bool)}
    (hw : ∀ x ∈ w, x.1 < 27) (cs : List ℕ) :
    joinWalk (Nat.lor (Nat.lor (lone a b p) (lone a b q))
          (Nat.mul allEdges (Nat.land 1 (lone a b S))))
        (Nat.lor (Nat.lor (lone b a p) (lone b a q)) (Nat.mul allEdges (Nat.land 1 (lone b a S))))
        n w cs =
      ((w.filter fun x => parted [(unpack p).getD x.1 0, (unpack q).getD x.1 0, S] a b).map fun x =>
        (16 * n + source x.1, 16 * n + target x.1)).foldl join cs := by
  have mark : ∀ i j,
      Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1 i) (Nat.shiftLeft 1 j)) (Nat.mul 16 n) =
        1 <<< (16 * n + i) ||| 1 <<< (16 * n + j) := fun i j => by
    rw [Nat.add_comm _ i, Nat.add_comm _ j, Nat.shiftLeft_add, Nat.shiftLeft_add,
      ← Nat.shiftLeft_or_distrib]
    rfl
  have bit : ∀ {a b : ℕ}, a < 4 → b < 4 → ∀ k < 27,
      (Nat.lor (Nat.lor (lone a b p) (lone a b q))
        (Nat.mul allEdges (Nat.land 1 (lone a b S)))) &&& edgeMark k = 0 ↔
      ¬ ([(unpack p).getD k 0, (unpack q).getD k 0, S].any
        fun s => hasBit s a && !hasBit s b) = true := by
    intro a b ha hb k hk
    have all : ∀ x, (allEdges * (1 &&& x)).testBit (4 * k) = x.testBit 0 := fun x => by
      have hk' : ∀ k < 27, allEdges.testBit (4 * k) = true := by decide +kernel
      rw [Nat.and_comm, Nat.and_one_is_mod, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h, hk' k hk]
    have hS : (lone a b S).testBit 0 = (hasBit S a && !hasBit S b) := by
      rw [← hasBit_cell_zero ha, ← hasBit_cell_zero hb, ← testBit_lone ha hb]
    change ((lone a b p ||| lone a b q) ||| allEdges * (1 &&& lone a b S)) &&& _ = 0 ↔ _
    rw [meets_edge, Nat.testBit_or, Nat.testBit_or, all, hS, testBit_lone ha hb,
      testBit_lone ha hb, getD_unpack hk, getD_unpack hk, Bool.not_eq_true]
    simp [Bool.or_assoc]
  rw [joinWalk, foldTo_eq]
  induction w generalizing cs with
  | nil => rfl
  | cons x w ih =>
    have hx := hw x List.mem_cons_self
    rw [List.foldl_cons, ih fun y hy => hw y (List.mem_cons_of_mem x hy), List.filter_cons, mark,
      joinAt_eq, meet_eq, meet_eq, parted]
    have hU := bit ha hb x.1 hx
    have hV := bit hb ha x.1 hx
    cases hu : [(unpack p).getD x.1 0, (unpack q).getD x.1 0, S].any
        fun s => hasBit s a && !hasBit s b
    · rw [if_pos (hU.2 fun e => Bool.false_ne_true (hu.symm.trans e))]
      rfl
    · rw [if_neg (mt hU.1 (not_not.2 hu))]
      cases hv : [(unpack p).getD x.1 0, (unpack q).getD x.1 0, S].any
          fun s => hasBit s b && !hasBit s a
      · rw [if_pos (hV.2 fun e => Bool.false_ne_true (hv.symm.trans e))]
        rfl
      · rw [if_neg (mt hV.1 (not_not.2 hv))]
        rfl

/-- **The packed classes.** -/
theorem packedClasses_eq {a b : ℕ} (ha : a < 4) (hb : b < 4) : ∀ {P : List Step},
    (∀ s ∈ P, ∀ x ∈ s.walk, x.1 < 27) → ∀ (p : ℕ) (h : List (ℕ × ℕ)) (n : ℕ) (cs : List ℕ),
      packedClasses a b P p h n cs = (arcs a b P (unpack p) (unpackChain h) n).foldl join cs
  | [], _, _, _, _, _ => by simp [arcs, packedClasses]
  | _ :: _, _, _, [], _, _ => by simp [arcs, packedClasses, unpackChain]
  | s :: P, hP, p, (S, q) :: h, n, cs => by
    have ih := packedClasses_eq ha hb fun t ht => hP t (List.mem_cons_of_mem s ht)
    change _ = (arcs a b (s :: P) (unpack p) ((S, unpack q) :: unpackChain h) n).foldl join cs
    simp only [packedClasses, numeralThen_eq, arcs, List.foldl_append]
    rw [ih, joinWalk_eq ha hb _ _ _ _ (hP s List.mem_cons_self), joinNodes_eq, joinNodes_eq,
      partedNodes_eq ha hb, partedNodes_eq ha hb]

/-! ### Pairs of pigments -/

variable (a b : ℕ)

/-- The surface of two pigments does not depend on their order. -/
theorem separates_comm : separates a b = separates b a :=
  funext fun s => by simp only [separates, bne_comm]

/-- Nor do the arcs. -/
theorem parted_comm (L : List ℕ) : parted L a b = parted L b a := by
  simp only [parted, Bool.and_comm]

/-- The arcs of two pigments do not depend on their order. -/
theorem arcs_comm : ∀ (P : List Step) (μ : List ℕ) (h : List (ℕ × List ℕ)) (n : ℕ),
    arcs a b P μ h n = arcs b a P μ h n
  | [], _, _, _ => by simp [arcs]
  | _ :: _, _, [], _ => by simp [arcs]
  | s :: P, μ, (S, μ') :: hs, n => by
    simp only [arcs, partedAt, parted_comm a b, arcs_comm P μ' hs]

/-- A pigment parts from itself nowhere. -/
theorem parted_self (L : List ℕ) : parted L a a = false := by
  simp [parted]

/-- A pigment has no arcs with itself. -/
theorem arcs_self : ∀ (P : List Step) (μ : List ℕ) (h : List (ℕ × List ℕ)) (n : ℕ),
    arcs a a P μ h n = []
  | [], _, _, _ => by simp [arcs]
  | _ :: _, _, [], _ => by simp [arcs]
  | s :: P, μ, (S, μ') :: hs, n => by
    simp [arcs, partedAt, parted_self, arcs_self P μ' hs]

/-- A pigment has no surface with itself. -/
theorem euler_separates_self : ∀ (P : List Step) (μ : List ℕ) (h : List (ℕ × List ℕ)),
    euler (separates a a) P μ h = 0
  | [], _, _ => by simp [euler]
  | _ :: _, _, [] => by simp [euler]
  | s :: P, μ, (S, μ') :: hs => by
    simp [euler, stepEuler, separates, euler_separates_self P μ' hs]

variable {a b}

/-- The masks of three pigments lack the fourth. -/
theorem hasBit_three {s : ℕ} (hs : s < 8) : hasBit s 3 = false :=
  Nat.testBit_eq_false_of_lt hs

/-- A coloured chain uses the masks of three pigments. -/
def IsBelow (μ : List ℕ) (h : List (ℕ × List ℕ)) : Prop :=
  (∀ s ∈ μ, s < 8) ∧ ∀ x ∈ h, x.1 < 8 ∧ ∀ s ∈ x.2, s < 8

/-- The entries of masks of three pigments. -/
theorem getD_lt_eight {μ : List ℕ} (hμ : ∀ s ∈ μ, s < 8) (k : ℕ) : μ.getD k 0 < 8 := by
  rw [List.getD_eq_getElem?_getD]
  rcases e : μ[k]? with _ | v
  · decide
  · exact hμ v (List.mem_of_getElem? e)

/-- Nothing parts from a pigment that is absent. -/
theorem parted_three {L : List ℕ} (hL : ∀ s ∈ L, s < 8) : parted L 3 b = false := by
  simp only [parted, Bool.and_eq_false_iff, List.any_eq_false, Bool.and_eq_true, not_and]
  exact .inl fun s hs h => absurd h (by simp [hasBit_three (hL s hs)])

/-- No arcs at the fourth pigment. -/
theorem arcs_three : ∀ {P : List Step} {μ : List ℕ} {h : List (ℕ × List ℕ)} {n : ℕ},
    IsBelow μ h → arcs 3 b P μ h n = []
  | [], _, _, _, _ => by simp [arcs]
  | _ :: _, _, [], _, _ => by simp [arcs]
  | s :: P, μ, (S, μ') :: hs, n, ⟨eμ, e⟩ => by
    obtain ⟨⟨eS, eμ'⟩, ehs⟩ := List.forall_mem_cons.1 e
    have h₁ : ∀ {ν : List ℕ} v, (∀ s ∈ ν, s < 8) → partedAt ν v 3 b = false :=
      fun v hν => parted_three fun t ht => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 ht
        exact getD_lt_eight hν k
    have h₂ : ∀ x : ℕ × Bool, parted [μ.getD x.1 0, μ'.getD x.1 0, S] 3 b = false := fun x =>
      parted_three fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        exacts [getD_lt_eight eμ _, getD_lt_eight eμ' _, eS]
    simp only [arcs, h₁ _ eμ, h₁ _ eμ', h₂, arcs_three (P := P) (μ := μ') (h := hs) ⟨eμ', ehs⟩,
      List.filter_false, List.map_nil, List.append_nil]

/-- A surface at the fourth pigment is one at the other. -/
theorem euler_three {sel sel' : ℕ → Bool} (hsel : ∀ s, s < 8 → sel s = sel' s) :
    ∀ {P : List Step} {μ : List ℕ} {h : List (ℕ × List ℕ)},
      IsBelow μ h → euler sel P μ h = euler sel' P μ h
  | [], _, _, _ => by simp [euler]
  | _ :: _, _, [], _ => by simp [euler]
  | s :: P, μ, (S, μ') :: hs, ⟨eμ, e⟩ => by
    obtain ⟨⟨eS, eμ'⟩, ehs⟩ := List.forall_mem_cons.1 e
    simp only [euler, euler_three hsel (P := P) (μ := μ') (h := hs) ⟨eμ', ehs⟩, stepEuler,
      hsel S eS, fun k => hsel _ (getD_lt_eight eμ k)]

/-! ### Comparing chains -/

/-- The masks at the top of a packed chain. -/
def packedTop (p : ℕ) (h : List (ℕ × ℕ)) : ℕ := foldTo h p fun _ x => x.2

/-- The packed chains over `p` that lead to the masks `t`. -/
def chainsTo (P : List Step) (p t : ℕ) : List (List (ℕ × ℕ)) :=
  (packedHistories P p).filter fun h => sameEntries (packedTop p h) t

/-- The walks of a chain stay inside the model. -/
def isInside (P : List Step) : Bool :=
  allOf P fun s => allOf s.walk fun x => Nat.blt x.1 21

/-- A packed chain uses three pigments. -/
def isLow (p : ℕ) (h : List (ℕ × ℕ)) : Bool :=
  meet p (Nat.mul 8 allEdges) false
    (allOf h fun x => meet x.2 (Nat.mul 8 allEdges) false (Nat.blt x.1 8))

/-- The classes `C` have parts in the planes among `D`, none of them empty. -/
def isAmong (C D : List ℕ) : Bool :=
  allOf C fun c => foldOf D false fun d r => Bool.casesOn (Nat.beq c d) r (Nat.blt 0 c)

/-- Two packed chains of three pigments have the same data at them and their decreasing pairs. -/
def sameHalf (P P' : List Step) (p : ℕ) (h h' : List (ℕ × ℕ)) : Bool :=
  isLow p h && isLow p h' && allBelow 4 fun a => allBelow a fun b =>
    decide (packedEuler a b P p h = packedEuler a b P' p h') && (Nat.beq a 3 ||
      numeralsThen ((packedClasses a b P p h 0 []).map (outsidePart P.length)) fun C =>
      numeralsThen ((packedClasses a b P' p h' 0 []).map (outsidePart P'.length)) fun C' =>
        isAmong C C' && isAmong C' C)

/-- The packed chains correspond with the same data at the decreasing pairs. -/
def agreeHalf (w : ℕ) (P P' : List Step) : Bool :=
  isInside P && isInside P' && allOf (quickColourings w) fun p =>
    (allOf (packedHistories P p) fun h =>
      match chainsTo P' p (packedTop p h) with
      | [h'] => sameHalf P P' p h h'
      | _ => false) &&
    allOf (packedHistories P' p) fun h => Nat.beq 1 (chainsTo P p (packedTop p h)).length

theorem lt_of_isInside {P : List Step} (h : isInside P = true) :
    ∀ s ∈ P, ∀ x ∈ s.walk, x.1 < 21 := by
  simpa only [isInside, allOf_iff, Nat.blt_eq] using h

/-- The top of a packed chain. -/
theorem top_unpack : ∀ (p : ℕ) (h : List (ℕ × ℕ)),
    top (unpack p) (unpackChain h) = unpack (packedTop p h)
  | _, [] => rfl
  | _, x :: h => by
    refine Eq.trans ?_ (top_unpack x.2 h)
    cases h with
    | nil => rfl
    | cons y h => simp [top, unpackChain, List.getLast?_eq_some_getLast]

/-- The packed chains to some masks. -/
theorem map_chainsTo {P : List Step} (hP : ∀ s ∈ P, ∀ x ∈ s.walk, x.1 < 21) (p t : ℕ) :
    (chainsTo P p t).map unpackChain =
      (histories P (unpack p)).filter fun h => top (unpack p) h == unpack t := by
  rw [histories_unpack fun s hs x hx => (hP s hs x hx).trans (by decide), List.filter_map]
  exact congrArg (List.map unpackChain) <| List.filter_congr fun h _ => by
    rw [Function.comp_apply, Bool.eq_iff_iff, top_unpack, beq_iff_eq, sameEntries_iff]

/-- Packed masks of three pigments. -/
theorem lt_of_low {p : ℕ} (h : p &&& 8 * allEdges = 0) : ∀ s ∈ unpack p, s < 8 := by
  have hk : ∀ k < 27, (8 * allEdges).testBit (4 * k + 3) = true := by decide +kernel
  intro s hs
  obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hs
  refine Nat.lt_pow_two_of_testBit (n := 3) _ fun i hi => ?_
  rw [testBit_cell]
  by_cases hi' : i < 4
  · obtain rfl : i = 3 := by omega
    have := congrArg (Nat.testBit · (4 * k + 3)) h
    simpa [hk k (List.mem_range.1 hk')] using this
  · simp [hi']

theorem isBelow_of_isLow {p : ℕ} {h : List (ℕ × ℕ)} (e : isLow p h = true) :
    IsBelow (unpack p) (unpackChain h) := by
  have key : ∀ {q : ℕ} {x : Bool}, meet q (Nat.mul 8 allEdges) false x = true →
      (∀ s ∈ unpack q, s < 8) ∧ x = true := fun {q x} e => by
    rw [meet_eq] at e
    split at e
    · next h => exact ⟨lt_of_low h, e⟩
    · exact absurd e Bool.false_ne_true
  refine ⟨(key e).1, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  have := key (allOf_iff.1 (key e).2 x hx)
  exact ⟨(Nat.blt_eq ..).mp this.2, this.1⟩

theorem forall_of_isAmong {C D : List ℕ} (h : isAmong C D = true) :
    ∀ c ∈ C, c ≠ 0 ∧ c ∈ D := by
  intro c hc
  have := allOf_iff.1 h c hc
  rw [foldOf_eq] at this
  clear h hc
  induction D with
  | nil => exact absurd this Bool.false_ne_true
  | cons d D ih =>
    rw [List.foldr_cons] at this
    cases hd : Nat.beq c d
    · rw [hd] at this
      exact (ih this).imp_right (List.mem_cons_of_mem d)
    · rw [hd] at this
      obtain rfl := Nat.beq_eq.mp hd
      exact ⟨(Nat.blt_eq.mp this).ne', List.mem_cons_self⟩

/-- **The decreasing pairs of three pigments suffice.** -/
theorem sameData_of_sameHalf {P P' : List Step} (hP : ∀ s ∈ P, ∀ x ∈ s.walk, x.1 < 21)
    (hP' : ∀ s ∈ P', ∀ x ∈ s.walk, x.1 < 21) {p : ℕ} {h h' : List (ℕ × ℕ)}
    (e : sameHalf P P' p h h' = true) :
    sameData P P' (unpack p) (unpackChain h) (unpackChain h') = true := by
  simp only [sameHalf, Bool.and_eq_true, allBelow_iff, Bool.or_eq_true, decide_eq_true_eq,
    numeralsThen_eq] at e
  obtain ⟨⟨hl, hl'⟩, e⟩ := e
  replace hl := isBelow_of_isLow hl
  replace hl' := isBelow_of_isLow hl'
  have pair : ∀ a < 4, ∀ b < a, euler (separates a b) P (unpack p) (unpackChain h) =
      euler (separates a b) P' (unpack p) (unpackChain h') := fun a ha b hb => by
    rw [euler_unpack ha (hb.trans ha) hP, euler_unpack ha (hb.trans ha) hP', (e a ha b hb).1]
  have single : ∀ a < 4, euler (hasBit · a) P (unpack p) (unpackChain h) =
      euler (hasBit · a) P' (unpack p) (unpackChain h') := fun a ha => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
    · have z : ∀ s, s < 8 → hasBit s a = separates 3 a s := fun s hs => by
        simp [separates, hasBit_three hs]
      rw [euler_three (sel' := separates 3 a) z hl, euler_three (sel' := separates 3 a) z hl']
      exact pair 3 (by decide) a ha
    · have z : ∀ s, s < 8 → hasBit s 3 = separates 0 0 s := fun s hs => by
        simp [hasBit_three hs, separates]
      rw [euler_three (sel' := separates 0 0) z hl, euler_three (sel' := separates 0 0) z hl']
      simp [euler_separates_self]
  simp only [sameData, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  refine fun a ha => ⟨single a ha, fun b hb => ?_⟩
  wlog hba : b ≤ a generalizing a b
  · rw [separates_comm a b, arcs_comm a b, arcs_comm a b]
    exact this b hb a ha (le_of_not_ge hba)
  rcases hba.lt_or_eq with hba | rfl
  · refine ⟨pair a ha b hba, ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha' | rfl
    · obtain ⟨hC, hC'⟩ := (e a ha b hba).2.resolve_left fun e => ha'.ne (Nat.beq_eq.mp e)
      rw [packedClasses_eq ha hb fun s hs x hx => (hP s hs x hx).trans (by decide),
        packedClasses_eq ha hb fun s hs x hx => (hP' s hs x hx).trans (by decide)] at hC hC'
      exact ⟨fun c hc => by simpa [classes] using forall_of_isAmong hC c hc,
        fun c hc => by simpa [classes] using forall_of_isAmong hC' c hc⟩
    · rw [arcs_three hl, arcs_three hl']
      simp [classes]
  · simp [euler_separates_self, arcs_self, classes]

/-- **The shorter check suffices.** -/
theorem agree_of_agreeHalf {w : ℕ} {P P' : List Step} (e : agreeHalf w P P' = true) :
    agree (unpack w) P P' = true := by
  simp only [agreeHalf, Bool.and_eq_true, allOf_iff] at e
  obtain ⟨⟨hP, hP'⟩, e⟩ := e
  replace hP := lt_of_isInside hP
  replace hP' := lt_of_isInside hP'
  rw [agree, List.all_eq_true]
  intro μ hμ
  rw [← map_quickColourings] at hμ
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hμ
  obtain ⟨h₁, h₂⟩ := e p hp
  have mem : ∀ {P : List Step}, (∀ s ∈ P, ∀ x ∈ s.walk, x.1 < 21) → ∀ h ∈ histories P (unpack p),
      ∃ k ∈ packedHistories P p, unpackChain k = h := fun hP h hh => by
    rwa [histories_unpack fun s hs x hx => (hP s hs x hx).trans (by decide), List.mem_map] at hh
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨fun h hh => ?_, fun h hh => ?_⟩, fun h hh => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := mem hP h hh
    have := h₁ k hk
    rw [top_unpack, ← map_chainsTo hP', List.length_map]
    split at this
    · next e => rw [e]; rfl
    · exact absurd this Bool.false_ne_true
  · obtain ⟨k, hk, rfl⟩ := mem hP' h hh
    rw [top_unpack, ← map_chainsTo hP, List.length_map]
    exact (Nat.beq_eq.mp (h₂ k hk)).symm
  · obtain ⟨k, hk, rfl⟩ := mem hP h hh
    have := h₁ k hk
    rw [top_unpack, ← map_chainsTo hP']
    split at this
    · next h' e =>
      rw [e]
      simpa using sameData_of_sameHalf hP hP' this
    · exact absurd this Bool.false_ne_true

end GlFoam.BraidModel
