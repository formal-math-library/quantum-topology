/-
Products and exponentials of series without strut components.
-/
import Canon.Lemmas.Jacobi.GaussianParts.Recolour
import Canon.Lemmas.Jacobi.ColouredOpenAlgebra
import Canon.Lemmas.Jacobi.GlueLegCount
import Canon.Lemmas.Jacobi.WheelingExp
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Series without strut components

* `Jacobi.isStrutFreeSeries_mul`, `Jacobi.isStrutFreeSeries_exp`
* `Jacobi.isStrutFreeSeries_wheelsColour`
-/

noncomputable section

namespace Jacobi

open Finset GaussianParts TangleDiagram

variable {k : Type*} [Field k] [CharZero k] {p : ℕ}

/-- A series all of whose terms are combinations of diagrams without strut components. -/
def IsStrutFreeSeries (P : GradedCompletion (TangleSpace.degreePart k (colourKinds p))) : Prop :=
  ∀ d, GradedCompletion.component _ d P ∈ strutFreePart k p

omit [CharZero k] in
/-- The unit has no strut components. -/
theorem one_mem_strutFreePart : (1 : TangleSpace k (colourKinds p)) ∈ strutFreePart k p := by
  rw [colouredOpenAlgebra.one_def]
  exact Submodule.subset_span ⟨_, fun l => Empty.elim l, rfl⟩

omit [CharZero k] in
/-- The combinations without strut components are closed under products. -/
theorem mul_mem_strutFreePart {a b : TangleSpace k (colourKinds p)} (ha : a ∈ strutFreePart k p)
    (hb : b ∈ strutFreePart k p) : a * b ∈ strutFreePart k p := by
  induction ha using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
    | mem y hy =>
      obtain ⟨E, hE, rfl⟩ := hy
      rw [colouredOpenAlgebra.of_mul_of]
      refine Submodule.subset_span ⟨_, ?_, rfl⟩
      exact Diagram.LegsOnVertices.sum hD hE

omit [CharZero k] in
/-- Products of series without strut components. -/
theorem isStrutFreeSeries_mul
    {P Q : GradedCompletion (TangleSpace.degreePart k (colourKinds p))}
    (hP : IsStrutFreeSeries P) (hQ : IsStrutFreeSeries Q) : IsStrutFreeSeries (P * Q) := fun d => by
  rw [GradedCompletion.component_mul]
  exact Submodule.sum_mem _ fun i _ => mul_mem_strutFreePart (hP _) (hQ _)

omit [CharZero k] in
/-- The unit series. -/
theorem isStrutFreeSeries_one :
    IsStrutFreeSeries (1 : GradedCompletion (TangleSpace.degreePart k (colourKinds p))) :=
  fun d => by
    rw [GradedCompletion.component_one]
    split_ifs
    · exact one_mem_strutFreePart
    · exact zero_mem _

/-- Exponentials of series without strut components. -/
theorem isStrutFreeSeries_exp {P : GradedCompletion (TangleSpace.degreePart k (colourKinds p))}
    (hP : IsStrutFreeSeries P) : IsStrutFreeSeries (GradedCompletion.exp P) := fun d => by
  have hpow : ∀ n : ℕ, IsStrutFreeSeries (P ^ n) := fun n => by
    induction n with
    | zero => rw [pow_zero]; exact isStrutFreeSeries_one
    | succ n ih => rw [pow_succ]; exact isStrutFreeSeries_mul ih hP
  rw [GradedCompletion.component_exp]
  exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (hpow n d)

/-- A wheel with all legs at one colour has no strut component. -/
theorem atColour_wheel_mem_strutFreePart (c : Colour p) (n : ℕ) :
    atColour k c (wheel k n) ∈ strutFreePart k p := by
  rw [atColour, AlgHom.ofLinearMap_apply, wheel, recolour_of]
  change openClass k (fun _ : Fin n => c) ((wheelGraph n).cls k) ∈ _
  have h : AllLinked (wheelGraph n) := (wheelDiagram n).linked_leg
  rw [openClass_cls, openValue_of_linked _ h]
  exact Submodule.subset_span ⟨_, fun l => ⟨(l, 0), rfl⟩, rfl⟩

/-- The wheels element at a colour has no strut components. -/
theorem isStrutFreeSeries_wheelsColour (c : Colour p) :
    IsStrutFreeSeries (wheelsColour k c) := by
  obtain ⟨P, hΩ, -, -, hP⟩ := exists_wheelsElement_eq_exp k
  rw [← map_atColour_wheelsElement, hΩ, GradedCompletion.map_exp]
  refine isStrutFreeSeries_exp fun d => ?_
  rw [GradedCompletion.component_map, hP, map_smul]
  exact Submodule.smul_mem _ _ (atColour_wheel_mem_strutFreePart c d)

end Jacobi

end
