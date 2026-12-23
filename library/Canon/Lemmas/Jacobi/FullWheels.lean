import Canon.Jacobi.FullWheels
import Canon.Jacobi.Wheeling
import Canon.Lemmas.Jacobi.WheelingStrut
import Canon.Lemmas.Jacobi.FullOpenOfOpen
import Canon.Lemmas.NumberTheory.ModifiedBernoulli
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Lemmas.RingTheory.GradedCompletionExpMem
import Canon.Lemmas.RingTheory.GradedCompletionExpFour

/-!
# The first terms of the wheels element among all open Jacobi diagrams

The wheels element begins with the empty diagram, has no term of degree one, its term of
degree two is `1/48` times the wheel with two spokes, and its term of degree four is `-1/5760`
times the wheel with four spokes plus `1/4608` times the square of the wheel with two spokes.
Every term is a combination of strutless
graphs with as many legs as trivalent vertices, so the wheels element is strutless; its operator
sends the strut to the strut plus `1/24` times the theta graph and keeps the graphs without legs.
The wheels element is the image of the wheels element of the algebra of the open diagrams with a
leg on every component.
-/

noncomputable section

namespace Jacobi

namespace FullOpenSpace

open GradedCompletion OpenGraph

section ring

variable (R : Type*) [CommRing R]

/-- The wheel with `n` spokes is a strutless graph with `n` trivalent vertices and `n` legs. -/
theorem wheel_mem_wheelsPart (n : ℕ) : wheel R n ∈ wheelsPart R n :=
  Submodule.subset_span ⟨wheelGraph n, fun l => ⟨(l, 0), rfl⟩, rfl⟩

/-- The wheel among all open diagrams is the image of the wheel among the open diagrams with a
leg on every component. -/
theorem ofOpen_wheel (n : ℕ) : ofOpen R (Jacobi.wheel R n) = wheel R n := by
  rw [Jacobi.wheel, ofOpen_of]
  exact cls_fin n n (wheelGraph n)

end ring

variable (k : Type*) [Field k] [CharZero k]

/-- The term of degree `m` of the series under the exponential is `b_m` times the wheel with
`m` spokes. -/
theorem component_wheelSeries (m : ℕ) :
    component (degreePart k) m (wheelSeries k) =
      algebraMap ℚ k (modifiedBernoulli m) • wheel k m := by
  change PowerSeries.coeff m
    (PowerSeries.mk fun m => algebraMap ℚ k (modifiedBernoulli m) • wheel k m) = _
  rw [PowerSeries.coeff_mk]

/-- Every term of the wheels element is a combination of strutless graphs with as many legs as
trivalent vertices. -/
theorem component_wheels_mem (d : ℕ) : component (degreePart k) d (wheels k) ∈ wheelsPart k d :=
  component_exp_mem (wheelSeries k) (fun m => by
    rw [component_wheelSeries]
    exact Submodule.smul_mem _ _ (wheel_mem_wheelsPart k m)) d

/-- The wheels element is strutless. -/
theorem wheels_mem_strutlessSeries : wheels k ∈ strutlessSeries k := fun d =>
  wheelsPart_le_strutlessSpan d (component_wheels_mem k d)

/-- The wheels element begins with the empty diagram. -/
theorem component_zero_wheels : component (degreePart k) 0 (wheels k) = 1 :=
  component_zero_exp (wheelSeries k)

/-- The wheels element has no term of degree one. -/
theorem component_one_wheels : component (degreePart k) 1 (wheels k) = 0 := by
  rw [wheels, component_one_exp, component_wheelSeries, modifiedBernoulli_one, map_zero,
    zero_smul]

/-- The term of degree two of the wheels element is `b₂ = 1/48` times the wheel with two
spokes. -/
theorem component_two_wheels :
    component (degreePart k) 2 (wheels k) = (1 / 48 : k) • wheel k 2 := by
  rw [wheels, component_two_exp]
  · rw [component_wheelSeries, component_wheelSeries, modifiedBernoulli_one,
      modifiedBernoulli_two, map_zero, zero_smul, zero_mul, smul_zero, add_zero]
    congr 1
    simp
  · rw [component_wheelSeries, modifiedBernoulli_zero, map_zero, zero_smul]

/-- The term of degree four of the wheels element is `b₄ = -1/5760` times the wheel with four
spokes plus `b₂² / 2 = 1/4608` times the square of the wheel with two spokes: the first term in
which the exponential shows. -/
theorem component_four_wheels :
    component (degreePart k) 4 (wheels k) =
      (-1 / 5760 : k) • wheel k 4 + (1 / 4608 : k) • (wheel k 2 * wheel k 2) := by
  rw [wheels, component_four_exp_of_eq_zero]
  · rw [component_wheelSeries, component_wheelSeries, modifiedBernoulli_four,
      modifiedBernoulli_two, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    congr 2
    · simp
    · norm_num
  · rw [component_wheelSeries, modifiedBernoulli_zero, map_zero, zero_smul]
  · rw [component_wheelSeries, modifiedBernoulli_one, map_zero, zero_smul]

/-- The homomorphism from the open diagrams with a leg on every component keeps the degree. -/
theorem ofOpenAlgHom_mem_degreePart (d : ℕ) (a : OpenSpace k)
    (ha : a ∈ TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk) d) :
    ofOpenAlgHom k a ∈ degreePart k d :=
  ofOpen_mem_degreePart ha

/-- The wheels element of the algebra of all open diagrams is the image of the wheels element of
the algebra of the open diagrams with a leg on every component. -/
theorem map_ofOpenAlgHom_wheelsElement :
    GradedCompletion.map (ofOpenAlgHom k) (ofOpenAlgHom_mem_degreePart k) (wheelsElement k) =
      wheels k := by
  rw [wheelsElement, map_exp, wheels]
  congr 1
  refine GradedCompletion.ext fun m => ?_
  rw [component_map, component_wheelSeries]
  change ofOpenAlgHom k (PowerSeries.coeff m
    (PowerSeries.mk fun m => algebraMap ℚ k (modifiedBernoulli m) • Jacobi.wheel k m)) = _
  rw [PowerSeries.coeff_mk, map_smul, ofOpenAlgHom_apply, ofOpen_wheel]

/-- The operator of the wheels element sends the strut to the strut plus `1/24` times the theta
graph. -/
theorem completedDiffOp_wheels_strut :
    completedDiffOp k ⟨wheels k, wheels_mem_strutlessSeries k⟩
        (Completed.diagram k strut 1 (by simp)) =
      Completed.diagram k strut 1 (by simp) +
        (1 / 24 : k) • Completed.diagram k theta 1 (by simp) := by
  rw [completedDiffOp_strut ⟨wheels k, wheels_mem_strutlessSeries k⟩ (1 / 48 : k)
    (component_zero_wheels k) (component_one_wheels k) (component_two_wheels k)
    (component_wheels_mem k)]
  norm_num

/-- The operator of the wheels element keeps a graph without legs. -/
theorem completedDiffOp_wheels_diagram_of_zero_legs {n d : ℕ} (D : Diagram (Fin n) (Fin 0))
    (h : Fintype.card (Fin n) + Fintype.card (Fin 0) = 2 * d) :
    completedDiffOp k ⟨wheels k, wheels_mem_strutlessSeries k⟩ (Completed.diagram k D d h) =
      Completed.diagram k D d h :=
  completedDiffOp_diagram_of_zero_legs _ (component_zero_wheels k) (component_wheels_mem k) D h

end FullOpenSpace

end Jacobi

end
