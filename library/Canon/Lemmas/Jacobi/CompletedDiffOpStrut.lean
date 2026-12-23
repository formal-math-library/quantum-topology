import Canon.Lemmas.Jacobi.CompletedDiffOp
import Canon.Lemmas.Jacobi.OpenGraphs
import Canon.Jacobi.WheelDiagram
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.CardEmbedding

/-!
# The operator of a series of wheels on the strut

The wheel with two spokes acts on the strut by closing it to the theta graph, in two ways. A
strutless series `C` whose term of degree `m` is a combination of graphs with `m` trivalent
vertices and `m` legs, as are the products of wheels, acts on the strut through its terms of
degree at most two only: if these are `1`, `0` and `c` times the wheel with two spokes, then
`∂_C` sends the strut to the strut plus `2 c` times the theta graph.

## Main definitions

* `Jacobi.FullOpenSpace.wheelsPart R d`: the combinations of strutless graphs with `d` trivalent
  vertices and `d` legs.
-/

noncomputable section

namespace Jacobi

namespace FullOpenSpace

open OpenGraph GradedCompletion

variable {R : Type*} [CommRing R]

/-- Closing the wheel with two spokes by a strut, in either of the two ways, gives the theta
graph: the two rim edges are kept and the two spokes are joined through the strut. -/
theorem cls_glue_wheel_two_strut (φ : Fin 2 ↪ Fin 2) :
    cls R (((wheelGraph 2).sum strut).glue (Diagram.matching φ)
      (((wheelGraph 2).sum strut).glueValid_of_involutive (Diagram.matching_matching φ))) =
      of R 2 0 theta := by
  have hL : IsEmpty {x : Fin 2 ⊕ Fin 2 // Diagram.matching φ x = x} := by
    have h := Diagram.card_matching_fixed φ
    rw [Fintype.card_fin] at h
    exact Fintype.card_eq_zero_iff.mp (by omega)
  generalize hG : ((wheelGraph 2).sum strut).glue (Diagram.matching φ)
    (((wheelGraph 2).sum strut).glueValid_of_involutive (Diagram.matching_matching φ)) = G
  have h1 : G.pair (Sum.inl (Sum.inl 0, 1)) = Sum.inl (Sum.inl 1, 2) := by
    rw [← hG]
    exact Diagram.glue_pair_inl _ _
      (Diagram.sum_pair_inl (wheelGraph 2) strut (Sum.inl (0, 1)))
  have h2 : G.pair (Sum.inl (Sum.inl 1, 1)) = Sum.inl (Sum.inl 0, 2) := by
    rw [← hG]
    exact Diagram.glue_pair_inl _ _
      (Diagram.sum_pair_inl (wheelGraph 2) strut (Sum.inl (1, 1)))
  have h1' : G.pair (Sum.inl (Sum.inl 1, 2)) = Sum.inl (Sum.inl 0, 1) := by
    rw [← h1, G.pair_pair]
  have h2' : G.pair (Sum.inl (Sum.inl 0, 2)) = Sum.inl (Sum.inl 1, 1) := by
    rw [← h2, G.pair_pair]
  have h0 : G.pair (Sum.inl (Sum.inl 0, 0)) = Sum.inl (Sum.inl 1, 0) := by
    have key : ∀ y, G.pair (Sum.inl (Sum.inl 0, 0)) = y → G.pair y = Sum.inl (Sum.inl 0, 0) :=
      fun y hy => by rw [← hy, G.pair_pair]
    rcases hx : G.pair (Sum.inl (Sum.inl 0, 0)) with ⟨v | w, i⟩ | l
    · have hk := key _ hx
      fin_cases v <;> fin_cases i
      · exact absurd hx (G.pair_ne _)
      · exact absurd (h1.symm.trans hk) (by simp)
      · exact absurd (h2'.symm.trans hk) (by simp)
      · rfl
      · exact absurd (h2.symm.trans hk) (by simp)
      · exact absurd (h1'.symm.trans hk) (by simp)
    · exact w.elim0
    · exact (hL.false l).elim
  have h0' : G.pair (Sum.inl (Sum.inl 1, 0)) = Sum.inl (Sum.inl 0, 0) := by
    rw [← h0, G.pair_pair]
  rw [cls_eq_of G (Equiv.sumEmpty (Fin 2) (Fin 0)) (Equiv.equivOfIsEmpty _ (Fin 0))]
  congr 1
  refine Diagram.ext fun x => ?_
  rcases x with ⟨v, i⟩ | l
  · have e : ∀ (v : Fin 2) (i : Fin 3) (y : HalfEdge (Fin 2 ⊕ Fin 0) _),
        G.pair (Sum.inl (Sum.inl v, i)) = y →
        ((G.relabel (Equiv.sumEmpty (Fin 2) (Fin 0))).relabelLegs
          (Equiv.equivOfIsEmpty _ (Fin 0))).pair (Sum.inl (v, i)) =
          Equiv.sumCongr (Equiv.prodCongr (Equiv.sumEmpty (Fin 2) (Fin 0)) (Equiv.refl (Fin 3)))
            (Equiv.equivOfIsEmpty _ (Fin 0)) y := by
      intro v i y hy
      rw [Diagram.relabelLegs_relabel_eq_map, ← hy]
      exact Diagram.map_pair_apply _ G (Sum.inl (Sum.inl v, i))
    fin_cases v <;> fin_cases i
    · exact e 0 0 _ h0
    · exact e 0 1 _ h1
    · exact e 0 2 _ h2'
    · exact e 1 0 _ h0'
    · exact e 1 1 _ h2
    · exact e 1 2 _ h1'
  · exact l.elim0

/-- The wheel with two spokes acts on the strut by closing it to the theta graph, in two ways. -/
theorem diffOp_wheel_two_strut :
    diffOp R (of R 2 2 (wheelGraph 2)) (of R 0 2 strut) = 2 • of R 2 0 theta := by
  rw [diffOp_of_of]
  simp only [cls_glue_wheel_two_strut, Finset.sum_const, Finset.card_univ]
  congr 1
  rw [Fintype.card_embedding_eq, Fintype.card_fin]
  rfl

variable (R) in
/-- The combinations of the strutless graphs with `d` trivalent vertices and `d` legs; the
products of wheels with `d` spokes in all are such graphs. -/
def wheelsPart (d : ℕ) : Submodule R (FullOpenSpace R) :=
  Submodule.span R {x | ∃ D : Diagram (Fin d) (Fin d), D.LegsOnVertices ∧ x = of R d d D}

/-- Such combinations are combinations of strutless diagrams. -/
theorem wheelsPart_le_strutlessSpan (d : ℕ) : wheelsPart R d ≤ strutlessSpan R :=
  Submodule.span_mono fun _ ⟨D, hD, hx⟩ => ⟨d, d, D, hD, hx⟩

/-- Such combinations have degree `d`. -/
theorem wheelsPart_le_degreePart (d : ℕ) : wheelsPart R d ≤ degreePart R d :=
  Submodule.span_mono fun _ ⟨D, _, hx⟩ => ⟨d, d, D, by omega, hx⟩

/-- The empty diagram is such a combination, and so is the disjoint union of two of them, with
the sum of the numbers of legs. -/
instance wheelsPart.gradedMonoid : SetLike.GradedMonoid (wheelsPart R) where
  one_mem := Submodule.subset_span ⟨Diagram.nil (Fin 0) (Fin 0), fun l => l.elim0, rfl⟩
  mul_mem i j x y hx hy := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨D, hD, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨E, hE, rfl⟩ := hy
        rw [of_mul_of, cls_eq_of (D.sum E) finSumFinEquiv finSumFinEquiv]
        exact Submodule.subset_span ⟨_, (hD.sum hE).rename _ _, rfl⟩
      | zero => rw [mul_zero]; exact zero_mem _
      | add y y' _ _ hy hy' => rw [mul_add]; exact add_mem hy hy'
      | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
    | zero => rw [zero_mul]; exact zero_mem _
    | add x x' _ _ hx hx' => rw [add_mul]; exact add_mem hx hx'
    | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

/-- A combination of graphs with `m` legs acts by zero on a graph with fewer legs. -/
theorem diffOp_eq_zero_of_mem_wheelsPart {m : ℕ} {c : FullOpenSpace R} (hc : c ∈ wheelsPart R m)
    {s l : ℕ} (D : Diagram (Fin s) (Fin l)) (h : l < m) : diffOp R c (of R s l D) = 0 := by
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨C, -, rfl⟩ := hx
    rw [← cls_fin m m C, ← cls_fin s l D]
    exact diffOp_cls_cls_of_card_lt C D (by simpa using h)
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]

/-- The operator of a combination of graphs with `m` trivalent vertices and `m` legs keeps the
degree: gluing the `m` legs removes `2 m` univalent vertices and the `m` trivalent vertices are
added. -/
theorem degreeTerm_diffOp_of_mem_wheelsPart {m j : ℕ} {c x : FullOpenSpace R}
    (hc : c ∈ wheelsPart R m) (hx : x ∈ degreePart R j) (n : ℕ) :
    degreeTerm R n (diffOp R c x) = if j = n then diffOp R c x else 0 := by
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨C, -, rfl⟩ := hc
    rw [degreeTerm_diffOp_of C hx]
    by_cases h : j = n
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  | zero => rw [map_zero, LinearMap.zero_apply, map_zero, ite_self]
  | add c c' _ _ hc hc' =>
    rw [map_add, LinearMap.add_apply, map_add, hc, hc']
    split_ifs
    · rfl
    · rw [add_zero]
  | smul r c _ hc =>
    rw [map_smul, LinearMap.smul_apply, map_smul, hc]
    split_ifs
    · rfl
    · rw [smul_zero]

/-- The operator of a strutless series whose term of each degree `m` is a combination of graphs
with `m` trivalent vertices and `m` legs acts on each term of a series separately. -/
theorem component_completedDiffOp_of_wheelsPart (C : strutlessSeries R)
    (hC : ∀ m, component (degreePart R) m C.1 ∈ wheelsPart R m) (D : Completed R) (n : ℕ) :
    component (degreePart R) n (completedDiffOp R C D) =
      ∑ m ∈ Finset.range (4 * n + 1),
        diffOp R (component (degreePart R) m C.1) (component (degreePart R) n D) := by
  rw [component_completedDiffOp]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single n]
  · rw [degreeTerm_diffOp_of_mem_wheelsPart (hC m) (component_mem n D), if_pos rfl]
  · intro j _ hj
    rw [degreeTerm_diffOp_of_mem_wheelsPart (hC m) (component_mem j D), if_neg hj]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- Such a series, if it begins with the empty diagram, keeps a graph without legs: no other
term can be glued to it. -/
theorem completedDiffOp_diagram_of_zero_legs (C : strutlessSeries R)
    (h0 : component (degreePart R) 0 C.1 = 1)
    (hC : ∀ m, component (degreePart R) m C.1 ∈ wheelsPart R m) {n d : ℕ}
    (D : Diagram (Fin n) (Fin 0)) (h : Fintype.card (Fin n) + Fintype.card (Fin 0) = 2 * d) :
    completedDiffOp R C (Completed.diagram R D d h) = Completed.diagram R D d h := by
  refine GradedCompletion.ext fun e => ?_
  rw [component_completedDiffOp_of_wheelsPart C hC, component_diagram]
  split_ifs with he
  · rw [cls_fin, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)), h0, diffOp_one]
    intro m _ hm
    exact diffOp_eq_zero_of_mem_wheelsPart (hC m) D (by omega)
  · simp only [map_zero, Finset.sum_const_zero]

/-- A strutless series of combinations of graphs with as many legs as trivalent vertices, whose
terms of degree `0`, `1` and `2` are `1`, `0` and `c` times the wheel with two spokes, sends the
strut to the strut plus `2 c` times the theta graph. -/
theorem completedDiffOp_strut (C : strutlessSeries R) (c : R)
    (h0 : component (degreePart R) 0 C.1 = 1) (h1 : component (degreePart R) 1 C.1 = 0)
    (h2 : component (degreePart R) 2 C.1 = c • of R 2 2 (wheelGraph 2))
    (hC : ∀ m, component (degreePart R) m C.1 ∈ wheelsPart R m) :
    completedDiffOp R C (Completed.diagram R strut 1 (by simp)) =
      Completed.diagram R strut 1 (by simp) +
        (2 * c) • Completed.diagram R theta 1 (by simp) := by
  refine GradedCompletion.ext fun n => ?_
  have hj : ∀ m : ℕ, ∑ j ∈ Finset.range (4 * n + 2 + 1), degreeTerm R n
      (diffOp R (component (degreePart R) m C.1)
        (component (degreePart R) j (Completed.diagram R strut 1 (by simp)))) =
      degreeTerm R n (diffOp R (component (degreePart R) m C.1) (of R 0 2 strut)) := by
    intro m
    rw [Finset.sum_eq_single 1]
    · rw [component_diagram, if_pos rfl, cls_fin]
    · intro j _ hj
      rw [component_diagram, if_neg hj, map_zero, map_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [component_completedDiffOp_of_le C _ (N := 4 * n + 2) (by omega)]
  simp only [hj]
  rw [← Finset.sum_subset (s₁ := Finset.range 3) (fun m hm => Finset.mem_range.mpr
    (by have := Finset.mem_range.mp hm; omega))
    (fun m _ hm => by
      rw [diffOp_eq_zero_of_mem_wheelsPart (hC m) strut
        (by have := Finset.mem_range.not.mp hm; omega), map_zero])]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2, diffOp_one,
    map_zero, LinearMap.zero_apply, map_zero, add_zero, map_smul, LinearMap.smul_apply,
    diffOp_wheel_two_strut, map_smul, map_nsmul, degreeTerm_of, degreeTerm_of, map_add,
    map_smul, component_diagram, component_diagram, cls_fin, cls_fin]
  by_cases hn : n = 1
  · subst hn
    rw [if_pos rfl, if_pos rfl, if_pos rfl, mul_smul, smul_comm, ← Nat.cast_smul_eq_nsmul R]
    norm_num
  · rw [if_neg (by omega), if_neg (by omega), if_neg hn, if_neg hn, smul_zero, smul_zero,
      smul_zero]

end FullOpenSpace

end Jacobi

end
