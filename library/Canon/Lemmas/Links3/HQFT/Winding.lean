/-
An interval that runs round the circle.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.Lemmas.FieldTheory.BVBFV.IntervalEdge
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Triangulation.TwistedBoundary

/-!
# An interval that runs round the circle

The interval, triangulated as one edge, runs `k` times counterclockwise round the circle.  With
constant paths at its ends it gives the loop of class `k`.

* `Published3.Winding.winding k`: the map from the interval to the circle.
* `Published3.Winding.circleEquiv z`: the fundamental group of the circle is that of the integers.
* `Published3.Winding.circleEquiv_edge`: the class of the edge is `k`.
-/

namespace Published3.Winding

open BVBFV.IntervalEdge

/-- The interval runs `k` times round the circle. -/
noncomputable def winding (k : ℤ) : C(unitInterval, Circle) where
  toFun t := Circle.exp (k * t * (2 * Real.pi))
  continuous_toFun := Circle.exp.continuous.comp (by fun_prop)

/-- The fundamental group of the circle, with concatenation of loops, is that of the integers. -/
noncomputable def circleEquiv (z : Circle) : FundamentalGroup.Concat Circle z ≃* Multiplicative ℤ :=
  (MulEquiv.op (Circle.fundamentalGroupEquiv z)).trans MulOpposite.opMulEquiv.symm

/-- Constant paths at both ends of a path do not change its class. -/
theorem homotopic_cast {X : Type*} [TopologicalSpace X] {x a b : X} (p : Path a b) {q : Path a x}
    {r : Path b x} (hq : ∀ t, q t = x) (hr : ∀ t, r t = x) (ha : x = a) (hb : x = b) :
    ((q.symm.trans p).trans r).Homotopic (p.cast ha hb) := by
  subst ha
  subst hb
  obtain rfl : q = Path.refl x := Path.ext (funext hq)
  obtain rfl : r = Path.refl x := Path.ext (funext hr)
  exact (Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans p)

/-- An edge of the triangulation of the interval leads from the vertex `0` to the vertex `1`. -/
theorem eq_zero_one {i j : Fin edge.numVertices} (h : i < j) :
    i = (0 : Fin 2) ∧ j = (1 : Fin 2) := by
  have hlt : (i : ℕ) < j := h
  have hj : (j : ℕ) < 2 := j.2
  exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩

/-- The loop of the edge that runs `k` times round the circle has the class `k`. -/
theorem circleEquiv_edge (k : ℤ) (δ : ∀ v, Path (winding k (edge.vertex v)) 1)
    (hδ : ∀ v t, δ v t = 1) {i j : Fin edge.numVertices} (h : i < j)
    (hf : {i, j} ∈ edge.complex.faces) :
    circleEquiv 1 (FundamentalGroup.Concat.mk
      (((δ i).symm.trans ((edge.edgePath hf).map (winding k).continuous)).trans (δ j))) =
        Multiplicative.ofAdd k := by
  obtain ⟨rfl, rfl⟩ := eq_zero_one h
  have hp : ∀ t, (edge.edgePath hf t : ℝ) = t := fun t => by
    refine (coe_edgeHomeomorph _).trans ?_
    rw [AbstractSimplicialComplex.linePath_apply, AbstractSimplicialComplex.coe_vertex,
      AbstractSimplicialComplex.coe_vertex]
    simp
  have h := homotopic_cast ((edge.edgePath hf).map (winding k).continuous) (hδ _) (hδ _)
    ((hδ _ 0).symm.trans (δ _).source) ((hδ _ 0).symm.trans (δ _).source)
  refine (congrArg (fun q => circleEquiv 1 (MulOpposite.op (FundamentalGroup.fromPath q)))
    (Path.Homotopic.Quotient.eq.2 h)).trans ?_
  exact (Circle.fundamentalGroupEquiv_apply_eq_iff _ ⟨fun t => k * t * (2 * Real.pi), by fun_prop⟩
    (fun t => congrArg (fun s : ℝ => Circle.exp (k * s * (2 * Real.pi))) (hp t).symm) k).2 (by simp)

/-- There are constant paths at both ends. -/
theorem exists_const (k : ℤ) : ∃ δ : ∀ v, Path (winding k (edge.vertex v)) 1, ∀ v t, δ v t = 1 := by
  have h : ∀ v, winding k (edge.vertex v) = 1 := fun (v : Fin 2) => by
    have hv : (edge.vertex v : ℝ) = (Pi.single v (1 : ℝ) : Fin 2 → ℝ) 1 :=
      (coe_edgeHomeomorph _).trans (congrFun (AbstractSimplicialComplex.coe_vertex _ _) _)
    change Circle.exp (k * (edge.vertex v : ℝ) * (2 * Real.pi)) = 1
    rw [hv]
    fin_cases v
    · simp
    · simp
  exact ⟨fun v => (Path.refl 1).cast (h v) rfl, fun _ _ => rfl⟩

end Published3.Winding
