/-
The integrand of a graph with two vertices on the interval with two `A`-ends.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FaceInduction
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeDependence.Graphs
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.PointFibre
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexNeeded.Product

/-!
# The integrand of a graph with two vertices

The integrand is the coefficient `dt` times the values of the propagator `H (x - y) - x` or
`H (x - y) - x ^ 2` on the edges.

## Main results

* `FurtherTheorems.BVBFVGluing.GaugeDependence.wedgeValue_valueList`: **the integrand.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing.GaugeDependence

open BVBFV IntervalModel IntervalPropagator IntervalBoundary QuantisationTheory.BVBFV
open Manifold.IntervalForms (stepAffine dt)
open FieldTheoryResults.BVBFV.IntervalWitness (basesTwo)
open QuantisationTheory.BVBFV.TwoVertexNeeded (choice coord pairSign coefficient wedgeValue_covector)

/-- Factors of degree zero behind others multiply. -/
theorem wedgeValue_append_of_degree_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : List (HomForm V)) {N : ℕ} (w : Fin N → V) : ∀ {L : List (HomForm V)},
      (∀ a ∈ L, a.1 = 0) → wedgeValue (A ++ L) w = (L.map fun a => a.2 0).prod * wedgeValue A w
  | [], _ => by simp
  | ⟨d, a⟩ :: L, h => by
    obtain rfl : d = 0 := h _ List.mem_cons_self
    rw [StatementNotions.BVBFV.wedgeValue_front ⟨0, rfl⟩, wedgeValue_cons_scalar,
      wedgeValue_append_of_degree_zero A w fun b hb => h b (List.mem_cons_of_mem _ hb),
      List.map_cons, List.prod_cons, mul_assoc, Subsingleton.elim (![] : Fin 0 → V) 0]

/-- The power of the parameter in the propagator. -/
abbrev power (g : Bool) : ℕ := bif g then 1 else 2

/-- The value of the propagator at two points. -/
def propagatorValue (g : Bool) (p q : space.M) : ℝ :=
  (if coord q < coord p then 1 else 0) - coord p ^ power g

/-- The propagator is a function. -/
theorem eta_apply (g : Bool) (p q : space.M)
    (v : Fin 0 → TangentSpace ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1))) (p, q)) :
    (data g).eta (p, q) v = propagatorValue g p q := by
  have h : ∀ p q : unitInterval, gaugeA.propagator (p, q) ![] =
      (if (q : ℝ) < p then 1 else 0) - (p : ℝ) := fun p q => by
    show stepAffine (-1) 0 0 (p, q) = _
    simp only [stepAffine]
    ring
  rw [Subsingleton.elim v ![]]
  cases g
  · show gaugeA.propagator (p, q) ![] - ((coord p) ^ 2 - coord p) = _
    refine (congrArg (· - _) (h p q)).trans ?_
    show _ - coord p - _ = (if coord q < coord p then (1 : ℝ) else 0) - coord p ^ 2
    ring
  · refine (h p q).trans ?_
    show _ = (if coord q < coord p then (1 : ℝ) else 0) - coord p ^ 1
    rw [pow_one]

/-- The right end of the interval. -/
abbrev rightEnd : space.M := (show space.M from (1 : unitInterval))

/-- The factor of an edge with given ends. -/
def endsValue (g : Bool) (x : Fin 2 → space.M) : Option (Fin 2 × Option (Fin 2)) → ℝ
  | none => 1
  | some (v, some v') => propagatorValue g (x v) (x v')
  | some (v, none) => propagatorValue g (x v) rightEnd

/-- The insertions have factors of degree zero. -/
theorem insertionDegree_graph : ∀ (g o : Bool) (z : Fin 2 × Fin 2) (h : Insertion g (choice o z)),
    insertionDegree (graph g (choice o z) h) = 0 := by
  decide +kernel

/-- Insertions with a factor stand at a vertex, and no composite field is carried. -/
theorem isLeft_of_mem_slots : ∀ (g o : Bool) (z : Fin 2 × Fin 2),
    (∀ h ∈ slots g o z, h.isLeft = true) ∧
      ∀ h : Insertion g (choice o z), graph g (choice o z) h ≠ Sum.inr 0 := by
  decide +kernel

/-- The factor of an insertion when the composite field is at the right end. -/
theorem insertionFormAt_graph (g o : Bool) (z : Fin 2 × Fin 2) (x : Fin 2 → space.M)
    (y : Fin (boundaryCount (data g) (marks g)) → space.N) {b : EuclideanSpace ℝ (Fin 0)}
    (hy : y (0 : Fin 1) = Sum.inr b) {h : Insertion g (choice o z)} (hh : h ∈ slots g o z) :
    insertionFormAt x y h (graph g (choice o z) h) 0 =
      endsValue g x (ends (graph g (choice o z)) h) := by
  have hone : ∀ p : space.M, (data g).chiDual (constantIndex g) p ![] = 1 := fun p => by
    cases g <;> exact congrArg (fun u => u ![]) (SecondGauge.chiDual_basesTwo p)
  rcases h with a | c
  swap
  · exact absurd ((isLeft_of_mem_slots g o z).1 _ hh) Bool.false_ne_true
  obtain ⟨q, hq⟩ : ∃ q, graph g (choice o z) (Sum.inl a) = q := ⟨_, rfl⟩
  refine (congrArg (fun q => insertionFormAt x y (Sum.inl a) q 0) hq).trans ?_
  rcases q with (a' | c) | q
  · rw [show ends (graph g (choice o z)) (Sum.inl a) = some (a.1, some a'.1) by
      simp only [ends, hq]]
    exact eta_apply g (x a.1) (x a'.1) _
  · rw [show ends (graph g (choice o z)) (Sum.inl a) = some (a.1, none) by simp only [ends, hq]]
    have hc : (show Fin 1 from c.1) = 0 := Subsingleton.elim _ _
    refine (eta_apply g (x a.1) (space.incl (y c.1)) _).trans
      (congrArg (propagatorValue g (x a.1)) ?_)
    exact (congrArg (fun c : Fin 1 => space.incl (y c)) hc).trans
      ((congrArg space.incl hy).trans rfl)
  · rw [show ends (graph g (choice o z)) (Sum.inl a) = none by simp only [ends, hq]]
    rcases (show ∀ q : Fin 3, q = 0 ∨ q = 1 ∨ q = 2 by decide) q with rfl | rfl | rfl
    · exact absurd hq ((isLeft_of_mem_slots g o z).2 _)
    · exact (one_mul _).trans ((congrArg ((data g).chiDual (constantIndex g) (x a.1))
        (Subsingleton.elim (α := Fin 0 → EuclideanSpace ℝ (Fin (0 + 1))) _ ![])).trans (hone _))
    · exact (one_mul _).trans ((congrArg ((data g).chiDual (constantIndex g) (x a.1))
        (Subsingleton.elim (α := Fin 0 → EuclideanSpace ℝ (Fin (0 + 1))) _ ![])).trans (hone _))

/-- The product of the values of the propagator on the edges of the graph. -/
def edgesValue (g o : Bool) (z : Fin 2 × Fin 2) (x : Fin 2 → space.M) : ℝ :=
  propagatorValue g (x (constantVertex o)) (x (lengthVertex o)) ^ (3 - backward z) *
    propagatorValue g (x (lengthVertex o)) (x (constantVertex o)) ^ backward z *
    propagatorValue g (x (constantVertex o)) rightEnd ^ backward z *
    propagatorValue g (x (lengthVertex o)) rightEnd ^ (3 - backward z)

/-- The product over the insertions. -/
theorem prod_endsValue (g o : Bool) (z : Fin 2 × Fin 2) (x : Fin 2 → space.M) :
    ((slots g o z).map fun h => endsValue g x (ends (graph g (choice o z)) h)).prod =
      edgesValue g o z x := by
  have h := ((perm_map_ends g o z).map (endsValue g x)).prod_eq
  rw [List.map_map] at h
  refine h.trans ?_
  simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate, endsValue,
    one_pow, mul_one]
  rfl

/-- **The integrand of a graph** is the product of the boundary field, the propagators and the
coefficient `dt`. -/
theorem wedgeValue_valueList (g o : Bool) (z : Fin 2 × Fin 2) (x : Fin 2 → space.M)
    (y : Fin (boundaryCount (data g) (marks g)) → space.N)
    (w : Fin 1 → ConfigurationVector 0 2 (boundaryCount (data g) (marks g))) :
    wedgeValue (valueList (data g) (graphPointFactors (graph g (choice o z))) x y) w =
      endFun 0 1 (y (0 : Fin 1)) ![] * edgesValue g o z x *
        (pairSign z * dt (x (lengthVertex o)) fun i => (w i).1 (lengthVertex o)) := by
  have hlist : valueList (data g) (graphPointFactors (graph g (choice o z))) x y =
      (graphSlots interaction (data g) (choice o z) (marks g) (graph g (choice o z))).map
        (slotHom (graph g (choice o z)) x y) :=
    map_value_graphPointFactors (graph g (choice o z)) x y
  have hslots : graphSlots interaction (data g) (choice o z) (marks g) (graph g (choice o z)) =
      [Sum.inl (Sum.inl 0), Sum.inl (Sum.inl 1)] ++
        (Sum.inl (Sum.inr ⟨0, Nat.one_pos⟩) :: (slots g o z).map Sum.inr) := rfl
  have hcoeff : wedgeValue ([Sum.inl (Sum.inl 0), Sum.inl (Sum.inl 1)].map
      (slotHom (graph g (choice o z)) x y)) w =
        pairSign z * dt (x (lengthVertex o)) fun i => (w i).1 (lengthVertex o) := by
    cases o
    · refine (wedgeValue_swap _ _ [] w).trans ?_
      refine (congrArg₂ (· * ·) (show (-1 : ℝ) ^ (1 * 0) = 1 by norm_num)
        ((wedgeValue_cons_scalar _ _ w).trans ((one_mul _).trans (wedgeValue_covector _ w)))).trans
          ((one_mul _).trans rfl)
    · exact (wedgeValue_cons_scalar _ _ w).trans ((one_mul _).trans ((wedgeValue_covector _ w).trans
        rfl))
  rw [hlist, hslots, List.map_append, wedgeValue_append_of_degree_zero, hcoeff]
  · refine congrArg (· * _) ?_
    simp only [List.map_cons, List.map_map, List.prod_cons, Function.comp_def]
    show endFun 0 1 (y (0 : Fin 1)) ![] * _ = _
    rcases hy : y (0 : Fin 1) with b | b
    · exact (zero_mul _).trans (zero_mul _).symm
    · exact congrArg (endFun 0 1 (Sum.inr b) ![] * ·) ((congrArg List.prod (List.map_congr_left
        fun h hh => insertionFormAt_graph g o z x y hy hh)).trans (prod_endsValue g o z x))
  · intro a ha
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
    rcases List.mem_cons.1 hs with rfl | hs
    · rfl
    · obtain ⟨h, -, rfl⟩ := List.mem_map.1 hs
      exact insertionDegree_graph g o z h

end FurtherTheorems.BVBFVGluing.GaugeDependence

end
