import Canon.Jacobi.FullWheeling
import Canon.Lemmas.Jacobi.FullWheels

/-!
# Values of the Wheeling map

The operator `∂_Ω` keeps the degree, so the Wheeling map `Υ = χ ∘ ∂_Ω` acts on each term of a
series separately. It sends the empty diagram to the empty diagram and the strut to the chord
plus `1/24` times the theta graph beside the circle; on the strut it therefore differs from the
symmetrization map. A graph without legs is placed beside the circle.
-/

noncomputable section

namespace Jacobi

namespace FullOpenSpace

open GradedCompletion OpenGraph

variable (k : Type*) [Field k] [CharZero k]

/-- The term of degree `d` of the value of the Wheeling map is the symmetrization of the term of
degree `d` of the value of the operator of the wheels element. -/
theorem wheeling_apply (x : Completed k) (d : ℕ) :
    (wheeling k x : ℕ → SupportSpace k (fun _ : Unit => true)) d =
      symmetrization k (fun _ : Unit => true) (component (degreePart k) d
        (completedDiffOp k ⟨wheels k, wheels_mem_strutlessSeries k⟩ x)) :=
  rfl

/-- The Wheeling map acts on each term of a series separately: its term of degree `n` is the
symmetrization of the sum of the gluings of the terms of the wheels element into the term of
degree `n`. -/
theorem wheeling_apply_eq_sum (x : Completed k) (n : ℕ) :
    (wheeling k x : ℕ → SupportSpace k (fun _ : Unit => true)) n =
      symmetrization k (fun _ : Unit => true) (∑ m ∈ Finset.range (4 * n + 1),
        diffOp k (component (degreePart k) m (wheels k)) (component (degreePart k) n x)) := by
  rw [wheeling_apply, component_completedDiffOp_of_wheelsPart _ (component_wheels_mem k)]

/-- The Wheeling map keeps the degree: a series without term of degree `n` goes to a series
without term of degree `n`. -/
theorem wheeling_apply_eq_zero {x : Completed k} {n : ℕ}
    (h : component (degreePart k) n x = 0) :
    (wheeling k x : ℕ → SupportSpace k (fun _ : Unit => true)) n = 0 := by
  rw [wheeling_apply_eq_sum, h]
  simp only [map_zero, Finset.sum_const_zero]

/-- The Wheeling map sends the strut to the chord on the circle plus `1/24` times the theta graph
beside the circle, in degree one. -/
theorem wheeling_strut (d : ℕ) :
    (wheeling k (Completed.diagram k strut 1 (by simp)) :
        ℕ → SupportSpace k (fun _ : Unit => true)) d =
      if d = 1 then SupportSpace.of k _ (ListedDiagram.manyChords 1) +
        (1 / 24 : k) • SupportSpace.of k _ (ListedDiagram.ofClosed Unit Diagram.theta)
      else 0 := by
  rw [wheeling_apply, symmetrization_component_completedDiffOp_strut _ (1 / 48 : k)
    (component_zero_wheels k) (component_one_wheels k) (component_two_wheels k)
    (component_wheels_mem k)]
  norm_num

/-- The Wheeling map sends the empty diagram to the empty chord diagram. -/
theorem wheeling_one (d : ℕ) :
    (wheeling k 1 : ℕ → SupportSpace k (fun _ : Unit => true)) d =
      if d = 0 then SupportSpace.of k _ (ListedDiagram.empty Unit) else 0 := by
  split_ifs with hd
  · subst hd
    rw [wheeling_apply, component_zero_completedDiffOp, component_zero_wheels,
      component_zero_one, mul_one, one_def, symmetrization_of_zero, of_placed_nil]
  · exact wheeling_apply_eq_zero k (by rw [component_one, if_neg hd])

/-- The Wheeling map places a graph without legs beside the circle: only the first term of the
wheels element, the empty diagram, can be glued to it. -/
theorem wheeling_diagram_of_zero_legs {n d : ℕ} (D : Diagram (Fin n) (Fin 0))
    (h : Fintype.card (Fin n) + Fintype.card (Fin 0) = 2 * d) :
    (wheeling k (Completed.diagram k D d h) : ℕ → SupportSpace k (fun _ : Unit => true)) d =
      SupportSpace.of k _ (placed D) := by
  rw [wheeling_apply_eq_sum, component_diagram, if_pos rfl, cls_fin,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)), component_zero_wheels,
    diffOp_one, symmetrization_of_zero]
  intro m _ hm
  exact diffOp_eq_zero_of_mem_wheelsPart (component_wheels_mem k m) D (by omega)

/-- The Wheeling map places the theta graph beside the circle. -/
theorem wheeling_theta :
    (wheeling k (Completed.diagram k theta 1 (by simp)) :
        ℕ → SupportSpace k (fun _ : Unit => true)) 1 =
      SupportSpace.of k _ (ListedDiagram.ofClosed Unit Diagram.theta) := by
  rw [wheeling_diagram_of_zero_legs, of_placed_theta]

/-- The Wheeling map is not the symmetrization map: they differ on the strut, by `1/24` times
the theta graph beside the circle. -/
theorem wheeling_ne_completedSymmetrization :
    wheeling k ≠ completedSymmetrization k (fun _ : Unit => true) := by
  intro h
  have h1 := congrArg (fun f : Completed k →ₗ[k] SupportSpace.Completed k (fun _ : Unit => true) =>
    (f (Completed.diagram k strut 1 (by simp)) : ℕ → SupportSpace k (fun _ : Unit => true)) 1) h
  change _ = symmetrization k (fun _ : Unit => true)
    (component (degreePart k) 1 (Completed.diagram k strut 1 (by simp))) at h1
  rw [wheeling_strut, if_pos rfl, component_diagram, if_pos rfl, cls_fin, symmetrization_strut,
    of_placed_strut] at h1
  have h2 := chord_add_smul_theta_inj (k := k) (a := 1 / 24) (b := 0)
    (by rw [zero_smul, add_zero]; exact h1)
  norm_num at h2

end FullOpenSpace

end Jacobi

end
