/-
A closed ribbon graph on finitely many nodes of the half space.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.Slots

/-!
# The graph on finitely many nodes

Finitely many nodes of a lattice of the half space, with their ends numbered counterclockwise,
give a closed trivalent ribbon graph: two copies of the nodes, the second with all directions
reversed and turning the other way round. An edge of the lattice between two of the nodes stays in
each copy, and every other end is joined to its copy, so that the ribbon surface is the double of
that of the nodes.

## Main definitions

* `FurtherTheory.WalkerWang.NodeGraph.map`: the ribbon graph.
* `FurtherTheory.WalkerWang.NodeGraph.branching`: its directions.

## Main results

* `FurtherTheory.WalkerWang.NodeGraph.not_three_on_edge`: an edge has at most two ends.
* `FurtherTheory.WalkerWang.NodeGraph.face_between_free_ends`: the faces between two ends that are
  joined to their copies.
-/

open CombinatorialMapB

namespace FurtherTheory.WalkerWang

open HigherFusion.WalkerWang

namespace NodeGraph

/-- The darts: the copy, the node and the number of the end. -/
abbrev Dart (N : Finset Node) : Type := Bool × N × Fin 3

variable {S : HalfSpaceLattice} {N : Finset Node}

/-- The edge of the lattice of a dart. -/
noncomputable abbrev latticeEdge (S : HalfSpaceLattice) (p : N × Fin 3) :
    HigherFusion.WalkerWang.Edge :=
  endEdge p.1.1 (ccwEnd S p.1.1 p.2)

/-- Whether the end of a dart leaves its node. -/
noncomputable abbrev leavesAt (S : HalfSpaceLattice) (p : N × Fin 3) :
    Bool :=
  S.leaves (ccwEnd S p.1.1 p.2)

/-- An edge has at most one end in each sense. -/
theorem eq_of_sense_eq {p q : N × Fin 3} (h : latticeEdge S p = latticeEdge S q)
    (hs : End.sense (ccwEnd S p.1.1 p.2) = End.sense (ccwEnd S q.1.1 q.2)) : p = q := by
  obtain ⟨hx, he⟩ := endEdge_inj (ccwEnd_mem S _ _) (ccwEnd_mem S _ _) h hs
  obtain ⟨⟨x, _⟩, k⟩ := p
  obtain ⟨⟨y, _⟩, l⟩ := q
  obtain rfl : x = y := hx
  obtain rfl : k = l := ccwEnd_injective S x he
  rfl

/-- An edge has at most two ends. -/
theorem not_three_on_edge {p q r : N × Fin 3} (hpq : latticeEdge S p = latticeEdge S q)
    (hpr : latticeEdge S p = latticeEdge S r) (hne : p ≠ q) (hne' : p ≠ r) : q = r :=
  eq_of_sense_eq (hpq.symm.trans hpr) (by
    have h₁ := mt (eq_of_sense_eq hpq) hne
    have h₂ := mt (eq_of_sense_eq hpr) hne'
    cases hp : End.sense (ccwEnd S p.1.1 p.2) <;> cases hq : End.sense (ccwEnd S q.1.1 q.2) <;>
      cases hr : End.sense (ccwEnd S r.1.1 r.2) <;> simp_all)

/-- The two ends of an edge have opposite directions. -/
theorem leavesAt_eq_not {p q : N × Fin 3} (h : latticeEdge S p = latticeEdge S q)
    (hne : p ≠ q) : leavesAt S q = !leavesAt S p := by
  have hs := mt (eq_of_sense_eq h) hne
  have hj : Joins (p.1.1, ccwEnd S p.1.1 p.2, ccwEnd S p.1.1 p.2, 0)
      (q.1.1, ccwEnd S q.1.1 q.2, ccwEnd S q.1.1 q.2, 0) :=
    ⟨h, by
      change End.sense (ccwEnd S p.1.1 p.2) = !End.sense (ccwEnd S q.1.1 q.2)
      cases hp : End.sense (ccwEnd S p.1.1 p.2) <;> cases hq : End.sense (ccwEnd S q.1.1 q.2) <;>
        simp_all⟩
  have := reverse_of_joins hj
  simp only [Visit.back, Visit.forth] at this
  simp only [leavesAt, this, leaves_reverse]

open scoped Classical in
/-- The other end of the edge of a dart: in the same copy if it is at one of the nodes, and
otherwise the copy of the dart. -/
noncomputable def flipFun (S : HalfSpaceLattice) (d : Dart N) : Dart N :=
  if h : ∃ q, q ≠ d.2 ∧ latticeEdge S q = latticeEdge S d.2 then (d.1, h.choose)
  else (!d.1, d.2)

/-- A partner is the other end. -/
theorem flipFun_of_eq {s : Bool} {p q : N × Fin 3} (h : latticeEdge S q = latticeEdge S p)
    (hne : q ≠ p) : flipFun S (s, p) = (s, q) := by
  classical
  have hex : ∃ r, r ≠ p ∧ latticeEdge S r = latticeEdge S p := ⟨q, hne, h⟩
  rw [flipFun, dif_pos hex]
  exact congrArg (Prod.mk s)
    (not_three_on_edge hex.choose_spec.2.symm h.symm hex.choose_spec.1.symm hne.symm)

/-- Without a partner the other end is the copy. -/
theorem flipFun_of_forall_ne {s : Bool} {p : N × Fin 3}
    (h : ∀ q, q ≠ p → latticeEdge S q ≠ latticeEdge S p) :
    flipFun S (s, p) = (!s, p) := by
  classical
  exact dif_neg fun ⟨q, hq, hq'⟩ => h q hq hq'

/-- The two cases of the other end. -/
theorem flipFun_cases (d : Dart N) :
    (∃ q, q ≠ d.2 ∧ latticeEdge S q = latticeEdge S d.2) ∨
      ∀ q, q ≠ d.2 → latticeEdge S q ≠ latticeEdge S d.2 := by
  by_cases h : ∃ q, q ≠ d.2 ∧ latticeEdge S q = latticeEdge S d.2
  · exact Or.inl h
  · exact Or.inr fun q hq hq' => h ⟨q, hq, hq'⟩

/-- Going to the other end twice gives back the dart. -/
theorem flipFun_involutive : Function.Involutive (flipFun S (N := N)) := by
  rintro ⟨s, p⟩
  rcases flipFun_cases (S := S) (s, p) with ⟨q, hq, hq'⟩ | h
  · rw [flipFun_of_eq hq' hq, flipFun_of_eq hq'.symm hq.symm]
  · rw [flipFun_of_forall_ne h, flipFun_of_forall_ne h, Bool.not_not]

/-- Whether a dart is the tail of its edge. -/
noncomputable def isOut (S : HalfSpaceLattice) (d : Dart N) : Bool :=
  xor d.1 (leavesAt S d.2)

/-- One of the two ends of an edge is its tail. -/
theorem isOut_flipFun (d : Dart N) : isOut S (flipFun S d) = !isOut S d := by
  obtain ⟨s, p⟩ := d
  rcases flipFun_cases (S := S) (s, p) with ⟨q, hq, hq'⟩ | h
  · rw [flipFun_of_eq hq' hq]
    simp only [isOut, leavesAt_eq_not hq'.symm hq.symm]
    cases s <;> simp
  · rw [flipFun_of_forall_ne h]
    simp [isOut]

/-- The edges, by their tails. -/
abbrev Edge (S : HalfSpaceLattice) (N : Finset Node) : Type :=
  {d : Dart N // isOut S d = true}

/-- The edge of a dart. -/
noncomputable def edgeOf (d : Dart N) : Edge S N :=
  if h : isOut S d = true then ⟨d, h⟩
  else ⟨flipFun S d, by rw [isOut_flipFun]; simpa using h⟩

/-- The turn at a node: counterclockwise in the first copy and clockwise in the second. -/
def rot (N : Finset Node) : Equiv.Perm (Dart N) :=
  Equiv.prodCongrRight fun s => (Equiv.refl _).prodCongr (Equiv.addRight (if s then -1 else 1))

/-- The turn adds one to the number of the end in the first copy, and takes one off it in the
second. -/
theorem rot_apply (d : Dart N) : rot N d = (d.1, d.2.1, d.2.2 + if d.1 then -1 else 1) := rfl

/-- The ribbon graph on the nodes of `N`. -/
noncomputable def map (S : HalfSpaceLattice) (N : Finset Node) :
    CombinatorialMapB (Dart N) (Bool × N) (Edge S N)
    (Quotient (Equiv.Perm.SameCycle.setoid
      ((rot N)⁻¹ * Function.Involutive.toPerm _ (flipFun_involutive (S := S) (N := N))))) where
  rot := rot N
  flip := Function.Involutive.toPerm _ (flipFun_involutive (S := S) (N := N))
  vert d := (d.1, d.2.1)
  edge := edgeOf
  face := Quotient.mk _
  flip_flip := flipFun_involutive (S := S)
  flip_ne d h := by
    have := isOut_flipFun (S := S) d
    rw [show flipFun S d = d from h] at this
    cases hd : isOut S d <;> simp [hd] at this
  vert_surjective v := ⟨(v.1, v.2, 0), rfl⟩
  edge_surjective e := ⟨e.1, dif_pos e.2⟩
  face_surjective := Quotient.mk_surjective
  vert_eq_iff := by
    intro d d'
    constructor
    · intro h
      obtain ⟨s, x, j⟩ := d
      obtain ⟨s', x', j'⟩ := d'
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
      have hj : ∀ (s : Bool) (j j' : Fin 3), j' = j ∨ j' = j + (if s then -1 else 1) ∨
          j' = j + (if s then -1 else 1) + if s then -1 else 1 := by decide
      rcases hj s j j' with rfl | rfl | rfl
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨n, rfl⟩
      have h : ∀ (m : ℤ) (x : Dart N),
          (((rot N ^ m) x).1, ((rot N ^ m) x).2.1) = (x.1, x.2.1) := by
        intro m
        induction m using Int.induction_on with
        | zero => simp
        | succ a ha =>
          intro x
          rw [zpow_add_one, Equiv.Perm.mul_apply, ha]
          rfl
        | pred a ha =>
          intro x
          rw [zpow_sub_one, Equiv.Perm.mul_apply, ha]
          rfl
      exact (h n d).symm
  edge_eq_iff d d' := by
    simp only [edgeOf, Function.Involutive.coe_toPerm]
    have hflip := isOut_flipFun (S := S) (N := N)
    constructor
    · intro h
      split_ifs at h with h₁ h₂ h₂ <;> simp only [Subtype.mk.injEq] at h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, flipFun_involutive (S := S)])
      · exact Or.inr h.symm
      · exact Or.inl ((flipFun_involutive).injective h).symm
    · rintro (rfl | rfl)
      · rfl
      · by_cases hd : isOut S d = true
        · have hd' : ¬isOut S (flipFun S d) = true := by simp [hflip, hd]
          rw [dif_pos hd, dif_neg hd']
          simp [flipFun_involutive (S := S) d]
        · have hd' : isOut S (flipFun S d) = true := by simpa [hflip] using hd
          rw [dif_neg hd, dif_pos hd']
  face_eq_iff _ _ := Quotient.eq

/-- The other end of an edge of the graph. -/
theorem map_flip_apply (d : Dart N) : (map S N).flip d = flipFun S d := rfl

/-- Three ends meet at every vertex. -/
theorem isTrivalent_map : (map S N).IsTrivalent := by
  rintro ⟨s, x, j⟩
  have h : ∀ (s : Bool) (j : Fin 3), j + (if s then -1 else 1) + (if s then -1 else 1) +
      (if s then -1 else 1) = j ∧ j + (if s then -1 else 1) ≠ j := by decide
  exact ⟨Prod.ext rfl (Prod.ext rfl (h s j).1), fun e => (h s j).2 (congrArg (fun d => d.2.2) e)⟩

/-- Between an end and the next one counterclockwise, both joined to their copies, lies a face with
two sides. -/
theorem face_between_free_ends {x : N} {j : Fin 3}
    (h : ∀ q, q ≠ (x, j) → latticeEdge S q ≠ latticeEdge S (x, j))
    (h' : ∀ q, q ≠ (x, j + 1) → latticeEdge S q ≠ latticeEdge S (x, j + 1)) :
    ((map S N).rot⁻¹ * (map S N).flip) (false, x, j) = (true, x, j + 1) ∧
      ((map S N).rot⁻¹ * (map S N).flip) (true, x, j + 1) = (false, x, j) := by
  constructor
  · rw [Equiv.Perm.mul_apply, map_flip_apply, flipFun_of_forall_ne h, Equiv.Perm.inv_eq_iff_eq]
    exact Prod.ext rfl (Prod.ext rfl (by simp [map, rot_apply]))
  · rw [Equiv.Perm.mul_apply, map_flip_apply, flipFun_of_forall_ne h', Equiv.Perm.inv_eq_iff_eq]
    rfl

/-- The tail of the edge of a dart is the dart when the end leaves, in the second copy when it
enters. -/
theorem branch_edge_iff (d : Dart N) :
    ((map S N).edge d).1 = d ↔ isOut S d = true := by
  constructor
  · intro h
    rw [← h]
    exact ((map S N).edge d).2
  · intro h
    exact congrArg Subtype.val (dif_pos h : edgeOf d = _)

/-- Some end leaves and some end enters at every node. -/
theorem exists_leavesAt (x : N) (s : Bool) : ∃ k, leavesAt S (x, k) = s := by
  obtain ⟨-, -, -, -, -, hne⟩ := ccwEnd_spec S x.1
  by_cases h : leavesAt S (x, 0) = s
  · exact ⟨0, h⟩
  · exact ⟨1, by simp only [leavesAt] at h hne ⊢; revert h hne; cases s <;>
      cases S.leaves (ccwEnd S x.1 0) <;> cases S.leaves (ccwEnd S x.1 1) <;> simp⟩

/-- The directions of the edges. -/
noncomputable def branching :
    {dir : Edge S N → Dart N // (map S N).IsBranching dir} :=
  ⟨Subtype.val, fun e => dif_pos e.2, fun v => by
    obtain ⟨k, hk⟩ := exists_leavesAt (S := S) v.2 (!v.1)
    obtain ⟨l, hl⟩ := exists_leavesAt (S := S) v.2 v.1
    refine ⟨⟨(v.1, v.2, k), rfl, (branch_edge_iff _).2 ?_⟩,
      ⟨(v.1, v.2, l), rfl, mt (branch_edge_iff _).1 ?_⟩⟩
    · simp [isOut, leavesAt, hk]
    · simp [isOut, leavesAt, hl]⟩

end NodeGraph

end FurtherTheory.WalkerWang
