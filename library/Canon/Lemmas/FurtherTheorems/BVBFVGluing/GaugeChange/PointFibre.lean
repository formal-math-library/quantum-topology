/-
The fibres of collapses in dimension one.
-/
import Canon.Lemmas.FieldTheory.BVBFV.PointPowerIntegral
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.SmoothCollapse
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.GraphSums

/-!
# Collapses in dimension one

In dimension one the propagator is a function.  The integral over the fibre where three or more
points meet is zero.  Where two points meet, it is the difference of the products of the values of
the propagator from the two sides.

## Main results

* `FurtherTheorems.BVBFVGluing.hiddenFaceIntegral_succ_eq_zero`: **three or more points.**
* `FurtherTheorems.BVBFVGluing.hiddenFaceIntegral_two`: **two points.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function MeasureTheory Module
open scoped Manifold ContDiff Topology
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union StatementNotions.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

/-- Factors of degree zero behind others multiply. -/
theorem wedgeValue_append_scalars {V J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : List (HomForm V)) (g : J → V [⋀^Fin 0]→L[ℝ] ℝ) (L : List J) {N : ℕ} (w : Fin N → V) :
    wedgeValue (A ++ L.map fun j => (⟨0, g j⟩ : HomForm V)) w =
      (L.map fun j => g j ![]).prod * wedgeValue A w := by
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [List.map_cons, wedgeValue_front, Nat.zero_mul, pow_zero, one_mul, wedgeValue_cons_scalar,
      ih, List.map_cons, List.prod_cons, mul_assoc]

variable {P : PolarisedManifold 0} {ι : Type} {V : Interaction 0 P.M ι} {G : GaugeData 0 P.M P.N}
  {x : P.M} {α : EuclideanSpace ℝ (Fin (0 + 1)) →
    (EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin (0 + 1))) [⋀^Fin 0]→L[ℝ] ℝ}

/-- Functions on the edges multiply. -/
theorem markedValue_dim_one {j q : ℕ} (A : List (HomForm (EuclideanSpace ℝ (Fin (0 + 1)))))
    (es : List (Fin (j + 2) × Fin (j + 2))) (v : Fin q → EuclideanSpace ℝ (Fin (0 + 1))) (ε : ℝ)
    (u : ConfigurationVector 0 j 1) :
    markedValue α α A (es.map (Prod.mk false)) v ε u =
      (es.map fun e => α (interiorRelative ε u e.2 - interiorRelative ε u e.1) ![]).prod *
        markedValue α α A [] v ε u := by
  rw [markedValue, List.map_map]
  refine (wedgeValue_append_scalars _ (edgeTerm α ε u) es _).trans ?_
  rw [markedValue, List.map_nil, List.append_nil]
  refine congrArg (· * _) (congrArg List.prod (List.map_congr_left fun e _ => ?_))
  exact congrArg (α _) (Subsingleton.elim _ _)

/-- Two points that meet have no directions along the fibre. -/
theorem markedValue_nil_two {q : ℕ} (A : List (HomForm (EuclideanSpace ℝ (Fin (0 + 1)))))
    (v : Fin q → EuclideanSpace ℝ (Fin (0 + 1))) (ε : ℝ) (u : ConfigurationVector 0 0 1) :
    markedValue α α A [] v ε u = wedgeValue A v := by
  refine (wedgeValue_fst_append A [] rfl v (interiorFrame 0 0)).trans ?_
  rw [wedgeValue_nil, if_pos (show degreeSum _ = 0 from rfl), mul_one]

/-- Functions have no value along the fibre where three or more points meet. -/
theorem markedValue_nil_succ {j q : ℕ} (A : List (HomForm (EuclideanSpace ℝ (Fin (0 + 1)))))
    (v : Fin q → EuclideanSpace ℝ (Fin (0 + 1))) (ε : ℝ) (u : ConfigurationVector 0 (j + 1) 1) :
    markedValue α α A [] v ε u = 0 := by
  rw [markedValue, List.map_nil, List.append_nil, wedgeValue_map_comp, ← wedgeForm_apply]
  refine (wedgeForm _ A).map_coord_zero
    (Fin.natAdd q ⟨0, by simp⟩ : Fin (q + ((j + 1) * (0 + 1) + 1 * 0))) ?_
  rw [comp_apply, Fin.append_right]
  rfl

/-- **The faces of three or more points vanish in dimension one.** -/
theorem hiddenFaceIntegral_succ_eq_zero (heta : IsSmoothOnTwoPoints P G.eta)
    (hx : (𝓡∂ (0 + 1)).IsInteriorPoint x) {j q : ℕ} {τ : Fin (j + 1 + 2) → V.Monomial}
    {Q : BulkInsertion V G τ → Option (BulkInsertion V G τ)} (hQ : IsJoining V G τ [] Q)
    (v : Fin q → EuclideanSpace ℝ (Fin (0 + 1))) : hiddenFaceIntegral V G τ Q x v = 0 := by
  obtain ⟨α, -, hα⟩ := exists_clusterEdgeLimit heta hx
  rw [hiddenFaceIntegral_eq_markedFace hα hx hQ v, markedFace]
  simp only [markedValue_dim_one, markedValue_nil_succ, mul_zero, integral_zero, sub_zero]

/-- The product over the edges between two vertices. -/
theorem prod_map_edges {es : List (Fin (0 + 2) × Fin (0 + 2))} (hes : ∀ e ∈ es, e.1 ≠ e.2)
    (f : Fin (0 + 2) × Fin (0 + 2) → ℝ) :
    (es.map f).prod = f (0, 1) ^ es.count (0, 1) * f (1, 0) ^ es.count (1, 0) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := hes e List.mem_cons_self
    rw [List.map_cons, List.prod_cons, ih fun e' he' => hes e' (List.mem_cons_of_mem _ he'),
      List.count_cons, List.count_cons]
    obtain rfl | rfl : e = (0, 1) ∨ e = (1, 0) := by
      obtain ⟨a, b⟩ := e
      fin_cases a <;> fin_cases b <;> simp at he ⊢
    · simp [pow_succ]; ring
    · simp [pow_succ]; ring

/-- The unit vector of the line. -/
def lineUnit : EuclideanSpace ℝ (Fin (0 + 1)) :=
  EuclideanSpace.single 0 1

/-- The relative positions of two points of the line. -/
theorem interiorRelative_line (ε : ℝ) (u : ConfigurationVector 0 0 1) :
    interiorRelative ε u 0 = 0 ∧ interiorRelative ε u 1 = ε • lineUnit := by
  refine ⟨rfl, ?_⟩
  ext i
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  simp [interiorRelative, lineUnit]

/-- **The integral over the two points of the fibre** where two points joined by edges meet. -/
theorem hiddenFaceIntegral_two (hα : IsClusterEdgeLimit G.eta x α)
    (hx : (𝓡∂ (0 + 1)).IsInteriorPoint x) {q : ℕ} {τ : Fin (0 + 2) → V.Monomial}
    {Q : BulkInsertion V G τ → Option (BulkInsertion V G τ)} (hQ : IsJoining V G τ [] Q)
    (v : Fin q → EuclideanSpace ℝ (Fin (0 + 1))) :
    hiddenFaceIntegral V G τ Q x v =
      (volume : Measure (ConfigurationVector 0 0 1)).real univ *
        (α lineUnit ![] ^ (joinEdges τ Q).count (0, 1) *
            α (-lineUnit) ![] ^ (joinEdges τ Q).count (1, 0) -
          α (-lineUnit) ![] ^ (joinEdges τ Q).count (0, 1) *
            α lineUnit ![] ^ (joinEdges τ Q).count (1, 0)) *
        wedgeValue [V.coeffAt (τ 0) x, V.coeffAt (τ 1) x] v := by
  have hdomain : ∀ ε : ℝ, ε ≠ 0 → interiorDomain (n := 0) (j := 0) ε = univ := fun ε hε =>
    eq_univ_of_forall fun u => by
      have h := interiorRelative_line ε u
      have hne : interiorRelative ε u 0 ≠ interiorRelative ε u 1 := by
        rw [h.1, h.2]
        exact (smul_ne_zero hε (by simp [lineUnit])).symm
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hne | exact absurd hab hne.symm
  rw [hiddenFaceIntegral_eq_markedFace hα hx hQ v, markedFace, hdomain 1 one_ne_zero,
    hdomain (-1) (neg_ne_zero.2 one_ne_zero)]
  simp only [markedValue_dim_one, markedValue_nil_two, prod_map_edges (joinEdges_loopless hQ),
    (interiorRelative_line _ _).1, (interiorRelative_line _ _).2, sub_zero, zero_sub, one_smul,
    neg_smul, neg_neg, Measure.restrict_univ, integral_const, smul_eq_mul]
  rw [show coeffList V τ x = [V.coeffAt (τ 0) x, V.coeffAt (τ 1) x] from rfl]
  ring

end FurtherTheorems.BVBFVGluing

end
