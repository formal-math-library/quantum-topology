import Canon.Lemmas.Jacobi.GaussianParts.Recolour
import Canon.Lemmas.Jacobi.WheelGraph
import Canon.Lemmas.NumberTheory.ModifiedBernoulli
import Canon.Lemmas.RingTheory.GradedCompletionExpMem
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Series with as many trivalent vertices as legs

A product of wheels has no strut and as many trivalent vertices as legs, as many as its degree.
The series of such diagrams are closed under products and under changes of colours, and the
wheels element at a colour is one of them.

## Main definitions and results

* `Jacobi.GaussianParts.balancedPart`: the span of these diagrams in one degree.
* `Jacobi.GaussianParts.balancedSeries`: the series of them.
* `Jacobi.GaussianParts.wheelsColour_mem_balancedSeries`.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Diagram TangleSpace TangleDiagram

variable {k : Type*} [Field k] [CharZero k] {p q : ℕ}

variable (k q) in
/-- The span of the diagrams without struts that have `d` trivalent vertices and `d` legs. -/
def balancedPart (d : ℕ) : Submodule k (TangleSpace k (colourKinds q)) :=
  Submodule.span k {z | ∃ D : TangleDiagram (Colour q), D.graph.LegsOnVertices ∧
    Fintype.card D.V = d ∧ Fintype.card D.L = d ∧ z = of k (colourKinds q) D}

omit [CharZero k] in
/-- The balanced part of a degree lies in that degree. -/
theorem balancedPart_le_degreePart (d : ℕ) :
    balancedPart k q d ≤ degreePart k (colourKinds q) d := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨D, -, hV, hL, rfl⟩
  have h : D.degree = d := by
    change (Fintype.card D.V + Fintype.card D.L) / 2 = d
    omega
  exact h ▸ of_mem_degreePart k (colourKinds q) D

instance gradedMonoid_balancedPart : SetLike.GradedMonoid (balancedPart k q) where
  one_mem := Submodule.subset_span ⟨TangleDiagram.empty (Colour q), fun l => Empty.elim l,
    Fintype.card_empty, Fintype.card_empty, rfl⟩
  mul_mem := fun i j a b ha hb => by
    have h := Submodule.apply_mem_map₂ (LinearMap.mul k (TangleSpace k (colourKinds q))) ha hb
    rw [balancedPart, balancedPart, Submodule.map₂_span_span] at h
    refine (Submodule.span_le.mpr ?_ : _ ≤ balancedPart k q (i + j)) h
    rintro _ ⟨x, ⟨D, hD, hV, hL, rfl⟩, y, ⟨E, hE, hV', hL', rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨D.stack E, hD.sum hE, ?_, ?_,
      colouredOpenAlgebra.of_mul_of k q D E⟩
    · change Fintype.card (D.V ⊕ E.V) = i + j
      rw [Fintype.card_sum, hV, hV']
    · change Fintype.card (D.L ⊕ E.L) = i + j
      rw [Fintype.card_sum, hL, hL']

omit [CharZero k] in
/-- The class of a coloured balanced graph is balanced. -/
theorem openClass_mem_balancedPart {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
    [DecidableEq L] {G : Diagram V L} (hG : G.LegsOnVertices) {d : ℕ} (hV : Fintype.card V = d)
    (hL : Fintype.card L = d) (col : L → Colour q) :
    openClass k col (G.cls k) ∈ balancedPart k q d := by
  rw [openClass_cls]
  by_cases h : AllLinked G
  · rw [openValue_of_linked col h]
    exact Submodule.subset_span ⟨colouredTangle G col h, hG, hV, hL, rfl⟩
  · rw [openValue_of_not_linked col h]
    exact Submodule.zero_mem _

variable (k q) in
/-- The series each term of which is balanced in its degree. -/
def balancedSeries : Submonoid (GradedCompletion (degreePart k (colourKinds q))) where
  carrier := {G | ∀ d, GradedCompletion.component _ d G ∈ balancedPart k q d}
  one_mem' d := by
    rw [GradedCompletion.component_one]
    split_ifs with hd
    · subst hd
      exact SetLike.GradedOne.one_mem (A := balancedPart k q)
    · exact Submodule.zero_mem _
  mul_mem' {G H} hG hH d := by
    rw [GradedCompletion.component_mul]
    refine Submodule.sum_mem _ fun x hx => ?_
    have h := SetLike.mul_mem_graded (A := balancedPart k q) (hG x.1) (hH x.2)
    rwa [Finset.mem_antidiagonal.mp hx] at h

omit [CharZero k] in
/-- A series is balanced exactly when all its components are. -/
theorem mem_balancedSeries_iff {G : GradedCompletion (degreePart k (colourKinds q))} :
    G ∈ balancedSeries k q ↔
      ∀ d, GradedCompletion.component _ d G ∈ balancedPart k q d :=
  Iff.rfl

omit [CharZero k] in
/-- A change of colours keeps balanced series. -/
theorem map_recolourHom_mem_balancedSeries (f : Colour p → Colour q)
    {G : GradedCompletion (degreePart k (colourKinds p))} (hG : G ∈ balancedSeries k p) :
    GradedCompletion.map (recolourHom f) (recolourHom_mem_degreePart f) G ∈
      balancedSeries k q := fun d => by
  rw [GradedCompletion.component_map]
  have hx := hG d
  generalize GradedCompletion.component (degreePart k (colourKinds p)) d G = x at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, hD, hV, hL, rfl⟩ := hy
    rw [recolourHom, AlgHom.ofLinearMap_apply, recolour_of]
    exact openClass_mem_balancedPart hD hV hL _
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy

variable (k) in
/-- The series of the wheels, weighted by the modified Bernoulli numbers, at a colour. -/
def wheelsLog (c : Colour q) : GradedCompletion (degreePart k (colourKinds q)) :=
  GradedCompletion.mk _ fun m =>
    ⟨algebraMap ℚ k (modifiedBernoulli m) • atColour k c (wheel k m),
      Submodule.smul_mem _ _ (atColour_mem_degreePart c m _ (wheel_mem_degreePart k m))⟩

/-- The component in degree `m` of the wheels logarithm at a colour is the modified Bernoulli number
times the wheel. -/
theorem component_wheelsLog (c : Colour q) (m : ℕ) :
    GradedCompletion.component _ m (wheelsLog k c) =
      algebraMap ℚ k (modifiedBernoulli m) • atColour k c (wheel k m) :=
  GradedCompletion.component_mk _ m

/-- The wheels logarithm has no constant term. -/
theorem component_zero_wheelsLog (c : Colour q) :
    GradedCompletion.component _ 0 (wheelsLog k c) = 0 := by
  rw [component_wheelsLog, modifiedBernoulli_zero, map_zero, zero_smul]

/-- The wheels element at a colour is an exponential. -/
theorem wheelsColour_eq_exp (c : Colour q) :
    wheelsColour k c = GradedCompletion.exp (wheelsLog k c) := by
  rw [← map_atColour_wheelsElement, wheelsElement, GradedCompletion.map_exp]
  refine congrArg GradedCompletion.exp (GradedCompletion.ext fun m => ?_)
  rw [GradedCompletion.component_map, component_wheelsLog, ← map_smul]
  refine congrArg _ ?_
  exact PowerSeries.coeff_mk m fun m => algebraMap ℚ k (modifiedBernoulli m) • wheel k m

/-- The wheels element at a colour has constant term one. -/
theorem component_zero_wheelsColour (c : Colour q) :
    GradedCompletion.component _ 0 (wheelsColour k c) = 1 := by
  rw [wheelsColour_eq_exp, GradedCompletion.component_exp]
  simp

omit [CharZero k] in
/-- The legs of a wheel lie on its vertices. -/
theorem wheelDiagram_legsOnVertices (m : ℕ) : (wheelDiagram m).graph.LegsOnVertices :=
  fun l => ⟨(l, 0), rfl⟩

/-- The wheels element at a colour is balanced. -/
theorem wheelsColour_mem_balancedSeries (c : Colour q) :
    wheelsColour k c ∈ balancedSeries k q := by
  intro d
  rw [wheelsColour_eq_exp]
  refine GradedCompletion.component_exp_mem (𝒮 := balancedPart k q) _ (fun m => ?_) d
  rw [component_wheelsLog]
  refine Submodule.smul_mem _ _ ?_
  rw [wheel, atColour, AlgHom.ofLinearMap_apply, recolour_of]
  exact openClass_mem_balancedPart (wheelDiagram_legsOnVertices m) (Fintype.card_fin m)
    (Fintype.card_fin m) _

end GaussianParts

end Jacobi

end
