/-
Flows on a projection of a link together with a graph.
-/
import Canon.Lemmas.CombinatorialMap.Cycles
import Canon.Lemmas.FurtherTheory.GraphDiagram.Edges
import Canon.Lemmas.FurtherTheory.GraphDiagram.Planar

/-!
# Flows on a projection of a link together with a graph

Let `L` be a link and `T` a graph, and let numbers `x j` be attached to the directed edges `j` of `L
∪ T` such that at every vertex of `T` the numbers of the incoming edges and those of the outgoing
edges have the same sum.  In a regular planar projection of `L ∪ T` a component `i` of `L` meets
such a flow with total intersection number zero: the part that passes above `i` and the part that
passes below `i` contribute the same.  For the linking matrix `lk` this says `∑ j, lk i j * x j = ∑
j, lk j i * x j`.  In particular two components of `L` pass over each other equally often, counted
with signs.

## Main results

* `FurtherTheory.GraphPD.sum_linkingMatrix_mul_comm`: the rows and the columns of the linking matrix
  at the components of the link agree on flows.
* `FurtherTheory.GraphPD.linkingMatrix_comm`: the linking matrix is symmetric on the components of
  the link.
-/

open Equiv

namespace FurtherTheory.GraphPD

variable {ι : Type*} [Finite ι] (G : GraphPD ι)

/-- The two ends of an arc are different darts. -/
theorem arc_ne (d : Dart G.numCrossings G.numTips) : G.arc d ≠ d := fun h =>
  Bool.not_ne_self _ ((G.out_arc d).symm.trans (congrArg G.out h))

/-- The ends of an arc lie on one edge. -/
theorem edge_arc (d : Dart G.numCrossings G.numTips) : G.edge (G.arc d) = G.edge d :=
  (G.edge_eq_iff _ _).2 (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))

/-- Opposite ends at a crossing lie on one edge. -/
theorem edge_across (d : Dart G.numCrossings G.numTips) : G.edge (across d) = G.edge d :=
  (G.edge_eq_iff _ _).2 (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl)))

/-- The value of a flow on the edges, directed away from the crossing or vertex of a dart. -/
def flow (x : ι → ℤ) (d : Dart G.numCrossings G.numTips) : ℤ :=
  if G.out d then x (G.edge d) else -x (G.edge d)

/-- A flow on the edges **balances** at the vertices of the graph: at each vertex the sum over the
edges that start there is the sum over the edges that end there. -/
def Balances (x : ι → ℤ) : Prop :=
  ∀ p, ∑ q with G.turn.SameCycle p q, G.flow x (Sum.inr q) = 0

/-- A flow changes its sign from one end of an arc to the other. -/
theorem flow_arc (x : ι → ℤ) (d : Dart G.numCrossings G.numTips) :
    G.flow x (G.arc d) = -G.flow x d := by
  unfold flow
  rw [G.out_arc, G.edge_arc]
  cases G.out d <;> simp

/-- A flow changes its sign from one end of a strand at a crossing to the opposite end. -/
theorem flow_opp (x : ι → ℤ) (c : Fin G.numCrossings) (i : ZMod 4) :
    G.flow x (Sum.inl (c, i + 2)) = -G.flow x (Sum.inl (c, i)) := by
  have h : G.edge (Sum.inl (c, i + 2)) = G.edge (Sum.inl (c, i)) := G.edge_across (Sum.inl (c, i))
  unfold flow
  rw [G.out_opp, h]
  cases G.out (Sum.inl (c, i)) <;> simp

/-- The turn to the next dart counterclockwise at the same crossing or vertex. -/
def rot : Perm (Dart G.numCrossings G.numTips) :=
  Equiv.sumCongr (Diagram.quarterTurn G.numCrossings) G.turn

private theorem sum_zmod_four {M : Type*} [AddCommMonoid M] (f : ZMod 4 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 :=
  Fin.sum_univ_four f

/-- A flow that balances is the difference of a function on the faces: the projection is drawn in
the plane, where every cycle bounds. -/
theorem exists_potential {x : ι → ℤ} (hx : G.Balances x) :
    ∃ g : Dart G.numCrossings G.numTips → ℚ, (∀ d, g (G.rot (G.arc d)) = g d) ∧
      ∀ d, (G.flow x d : ℚ) = g d - g (G.arc d) := by
  refine CombinatorialMapB.exists_face_potential G.rot G.arc G.arc_arc G.arc_ne
    ((isPlanar_iff_euler _ _).1 G.planar) (fun d => (G.flow x d : ℚ)) (fun d => ?_) fun u hu => ?_
  · rw [G.flow_arc, Int.cast_neg]
  · have h₁ : ∀ c, ∑ i, u (Sum.inl (c, i)) * (G.flow x (Sum.inl (c, i)) : ℚ) = 0 := by
      intro c
      have h : ∀ i, u (Sum.inl (c, i + 1)) = u (Sum.inl (c, i)) := fun i => hu (Sum.inl (c, i))
      have e₁ : u (Sum.inl (c, 1)) = u (Sum.inl (c, 0)) := h 0
      have e₂ : u (Sum.inl (c, 2)) = u (Sum.inl (c, 1)) := h 1
      have e₃ : u (Sum.inl (c, 3)) = u (Sum.inl (c, 2)) := h 2
      have f₂ : G.flow x (Sum.inl (c, 2)) = -G.flow x (Sum.inl (c, 0)) := G.flow_opp x c 0
      have f₃ : G.flow x (Sum.inl (c, 3)) = -G.flow x (Sum.inl (c, 1)) := G.flow_opp x c 1
      rw [sum_zmod_four, e₃, e₂, e₁, f₂, f₃]
      push_cast
      ring
    have h₂ : ∑ p, u (Sum.inr p) * (G.flow x (Sum.inr p) : ℚ) = 0 := by
      classical
      rw [Finset.sum_partition (Perm.SameCycle.setoid G.turn)]
      refine Finset.sum_eq_zero fun q hq => ?_
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
      have hp : ∀ q, G.turn.SameCycle p q → u (Sum.inr q) = u (Sum.inr p) := by
        intro q hq
        obtain ⟨k, rfl⟩ := hq.exists_nat_pow_eq
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', Perm.mul_apply]
          exact (hu (Sum.inr ((G.turn ^ k) p))).trans (ih ⟨k, rfl⟩)
      have hs : ∑ q with G.turn.SameCycle p q, (G.flow x (Sum.inr q) : ℚ) = 0 := by
        rw [← Int.cast_sum, hx p, Int.cast_zero]
      calc ∑ q with (Quotient.mk (Perm.SameCycle.setoid G.turn) q = Quotient.mk _ p),
            u (Sum.inr q) * (G.flow x (Sum.inr q) : ℚ)
          = ∑ q with G.turn.SameCycle p q, u (Sum.inr p) * (G.flow x (Sum.inr q) : ℚ) := by
            refine Finset.sum_congr (Finset.filter_congr fun q _ => ?_) fun q hq => ?_
            · exact Quotient.eq.trans Perm.sameCycle_comm
            · rw [hp q (Finset.mem_filter.1 hq).2]
        _ = 0 := by rw [← Finset.mul_sum, hs, mul_zero]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, h₂, add_zero]
    exact Finset.sum_eq_zero fun c _ => h₁ c

/-- A component `i` of the link meets a flow with total intersection number zero: the flow that
crosses `i` to the right of its direction and the flow that crosses it to the left agree. -/
theorem sum_flow_rot_eq_zero [DecidableEq ι] {i : ι} (hi : ∀ p, G.edge (Sum.inr p) ≠ i) {x : ι → ℤ}
    (hx : G.Balances x) :
    ∑ d with G.out d = false ∧ G.edge d = i, G.flow x (G.rot d) = 0 := by
  obtain ⟨g, hg, hz⟩ := G.exists_potential hx
  have hstep : ∀ d, G.edge d = i → (G.flow x (G.rot d) : ℚ) = g (G.arc d) - g (across d) := by
    intro d hd
    rcases d with ⟨c, k⟩ | p
    · have h₁ : g (G.rot (Sum.inl (c, k))) = g (G.arc (Sum.inl (c, k))) := by
        rw [← hg (G.arc (Sum.inl (c, k))), G.arc_arc]
      have h₂ : g (G.arc (G.rot (Sum.inl (c, k)))) = g (across (Sum.inl (c, k))) := by
        rw [← hg (G.arc (G.rot (Sum.inl (c, k)))), G.arc_arc]
        have h : ∀ i : ZMod 4, i + 1 + 1 = i + 2 := by decide
        exact congrArg (fun j => g (Sum.inl (c, j))) (h k)
      rw [hz, h₁, h₂]
    · exact absurd hd (hi p)
  have hout : ∀ d, G.edge d = i → G.out (across d) = !G.out d := by
    rintro (⟨c, k⟩ | p) hd
    · exact G.out_opp c k
    · exact absurd hd (hi p)
  have hsum : ∑ d with G.out d = false ∧ G.edge d = i, g (G.arc d) =
      ∑ d with G.out d = false ∧ G.edge d = i, g (across d) := by
    refine Finset.sum_nbij' (fun d => across (G.arc d)) (fun d => G.arc (across d)) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨-, h₁, h₂⟩ := Finset.mem_filter.1 hd
      have h₃ : G.edge (G.arc d) = i := (G.edge_arc d).trans h₂
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, (G.edge_across _).trans h₃⟩
      rw [hout _ h₃, G.out_arc, h₁]
      rfl
    · intro d hd
      obtain ⟨-, h₁, h₂⟩ := Finset.mem_filter.1 hd
      refine Finset.mem_filter.2
        ⟨Finset.mem_univ _, ?_, (G.edge_arc _).trans ((G.edge_across d).trans h₂)⟩
      rw [G.out_arc, hout d h₂, h₁]
      rfl
    · intro d _
      rw [across_across, G.arc_arc]
    · intro d _
      rw [G.arc_arc, across_across]
    · intro d _
      rw [across_across]
  have h : ((∑ d with G.out d = false ∧ G.edge d = i, G.flow x (G.rot d) : ℤ) : ℚ) = 0 := by
    rw [Int.cast_sum, Finset.sum_congr rfl fun d hd => hstep d (Finset.mem_filter.1 hd).2.2,
      Finset.sum_sub_distrib, hsum, sub_self]
  exact_mod_cast h

/-- A row of the linking matrix, applied to a function on the edges. -/
theorem sum_linkingMatrix_row [Fintype ι] [DecidableEq ι] (i : ι) (x : ι → ℤ) :
    ∑ j, G.linkingMatrix i j * x j = ∑ c with G.lower c = i, G.sign c * x (G.upper c) := by
  simp only [linkingMatrix, Matrix.of_apply, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : G.lower c = i <;> simp [h]

/-- A column of the linking matrix, applied to a function on the edges. -/
theorem sum_linkingMatrix_col [Fintype ι] [DecidableEq ι] (i : ι) (x : ι → ℤ) :
    ∑ j, G.linkingMatrix j i * x j = ∑ c with G.upper c = i, G.sign c * x (G.lower c) := by
  simp only [linkingMatrix, Matrix.of_apply, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : G.upper c = i <;> simp [h]

/-- **The linking matrix on flows.** -/
theorem sum_linkingMatrix_mul_comm [Fintype ι] [DecidableEq ι] {i : ι}
    (hi : ∀ p, G.edge (Sum.inr p) ≠ i) {x : ι → ℤ} (hx : G.Balances x) :
    ∑ j, G.linkingMatrix i j * x j = ∑ j, G.linkingMatrix j i * x j := by
  rw [sum_linkingMatrix_row, sum_linkingMatrix_col, ← sub_eq_zero]
  rw [← G.sum_flow_rot_eq_zero hi hx, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    Fintype.sum_sum_type, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
  have h : ∑ p, (if G.out (Sum.inr p) = false ∧ G.edge (Sum.inr p) = i then
      G.flow x (G.rot (Sum.inr p)) else 0) = 0 :=
    Finset.sum_eq_zero fun p _ => if_neg fun h => hi p h.2
  rw [h, add_zero]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e₂ : G.edge (Sum.inl (c, 2)) = G.edge (Sum.inl (c, 0)) := G.edge_across (Sum.inl (c, 0))
  have e₃ : G.edge (Sum.inl (c, 3)) = G.edge (Sum.inl (c, 1)) := G.edge_across (Sum.inl (c, 1))
  have o₂ : G.out (Sum.inl (c, 2)) = !G.out (Sum.inl (c, 0)) := G.out_opp c 0
  have o₃ : G.out (Sum.inl (c, 3)) = !G.out (Sum.inl (c, 1)) := G.out_opp c 1
  have r₀ : G.rot (Sum.inl (c, 0)) = Sum.inl (c, 1) := rfl
  have r₁ : G.rot (Sum.inl (c, 1)) = Sum.inl (c, 2) := rfl
  have r₂ : G.rot (Sum.inl (c, 2)) = Sum.inl (c, 3) := rfl
  have r₃ : G.rot (Sum.inl (c, 3)) = Sum.inl (c, 0) := rfl
  rw [sum_zmod_four, r₀, r₁, r₂, r₃]
  unfold lower upper sign flow
  rw [e₂, e₃, o₂, o₃]
  by_cases h₀ : G.edge (Sum.inl (c, 0)) = i <;> by_cases h₁ : G.edge (Sum.inl (c, 1)) = i <;>
    cases G.oddOver c <;> cases G.out (Sum.inl (c, 0)) <;> cases G.out (Sum.inl (c, 1)) <;>
    simp [h₀, h₁]

/-- The linking matrix is symmetric on the components of the link. -/
theorem linkingMatrix_comm [DecidableEq ι] {i j : ι} (hi : ∀ p, G.edge (Sum.inr p) ≠ i)
    (hj : ∀ p, G.edge (Sum.inr p) ≠ j) : G.linkingMatrix i j = G.linkingMatrix j i := by
  cases nonempty_fintype ι
  have h := G.sum_linkingMatrix_mul_comm hi (x := Pi.single j 1) fun p =>
    Finset.sum_eq_zero fun q _ => by simp [flow, hj q]
  simpa [Pi.single_apply] using h

end FurtherTheory.GraphPD
