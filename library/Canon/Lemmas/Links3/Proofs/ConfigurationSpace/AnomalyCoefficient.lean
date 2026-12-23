import Canon.Lemmas.Links3.ConfigurationSpace.CollapseIntegral
import Canon.Published3.ConfigurationSpace.CollapseIntegral

/-!
# The anomaly coefficient of a graph

The proof of the theorem of Kuperberg and Thurston attaches to a trivalent graph half the integral
of a density over the configurations with the first vertex at the origin and a size between `1` and
`e`. Up to normalisation this is the official anomaly coefficient, the factor between the integral
over the face of total collapse and the Pontryagin form.

## Main results

* `Published3.Links.AnomalyCoefficient.collapseIntegral_eq`: the integral over the face of total
  collapse in terms of the coefficient of the proof.
* `Published3.Links.AnomalyCoefficient.isAnomalyCoefficient_iff`: the coefficients agree.
-/

open Jacobi Manifold3 Published3.CollapseLemmas
open Jacobi.PointClusters (slotPair_involutive mem_tailSlots_iff)

namespace Published3.Links.AnomalyCoefficient

variable {m : ℕ} {D : Diagram (Fin (m + 1)) Empty}

section Loop

/-- A graph with loops has an edge from a vertex to itself. -/
theorem exists_loop (hD : ¬ D.HasNoLoop) : ∃ h ∈ D.tailSlots, (D.slotPair h).1 = h.1 := by
  simp only [Diagram.HasNoLoop, Diagram.IsLoopFree, not_forall, not_not] at hD
  obtain ⟨h | h, hh⟩ := hD
  · have h1 : (D.slotPair h).1 = h.1 := by
      rcases e : D.pair (Sum.inl h) with q | q
      · simpa [Diagram.slotPair, e, Diagram.vertexOf] using hh
      · exact q.elim
    by_cases hT : h ∈ D.tailSlots
    · exact ⟨h, hT, h1⟩
    · refine ⟨D.slotPair h, not_not.1 fun h2 => hT ((mem_tailSlots_iff D h).2 h2), ?_⟩
      rw [slotPair_involutive D h, h1]
  · exact h.elim

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The form of an edge from a vertex to itself is zero. -/
theorem flatEdgeForm_eq_zero {P : Type*} [AddCommGroup P] [Module ℝ P] (k : ℝ)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)) (α : Fin 3 → P →ₗ[ℝ] P →ₗ[ℝ] ℝ)
    {h : Fin (m + 1) × Fin 3} (hh : (D.slotPair h).1 = h.1)
    (X Z : P × (Fin (m + 1) → EuclideanSpace ℝ (Fin 3))) :
    KKT.flatEdgeForm k D.slotPair x α h X Z = 0 := by
  have h0 : ∀ y, KKT.edgeDifference D.slotPair h y = 0 := fun y => by
    simp [KKT.edgeDifference, hh]
  rw [KKT.flatEdgeForm_apply, h0, h0, h0, (Manifold.solidAngleForm _).map_coord_zero 0 rfl]
  simp

/-- The coefficient of a graph with loops is zero in the proof. -/
theorem graphCoefficient_eq_zero (hD : ¬ D.HasNoLoop) : KKT.graphCoefficient D = 0 := by
  obtain ⟨h, hT, hh⟩ := exists_loop hD
  have h0 : ∀ u, KKT.curvatureCoefficient 0 (slotPair_involutive D) (mem_tailSlots_iff D)
      KKT.anomalyConstant u 0 0 = 0 := fun u => by
    rw [KKT.curvatureCoefficient, KKT.screenValue, KKT.edgeForm_apply]
    exact Finset.sum_eq_zero fun σ _ => by
      rw [Finset.prod_eq_zero hT (flatEdgeForm_eq_zero _ _ _ hh _ _), mul_zero]
  simp [KKT.graphCoefficient, KKT.anomalyCoefficient, KKT.coefficientIntegral, h0]

/-- The integral of a graph with loops over the face of total collapse is zero. -/
theorem collapseIntegral_eq_zero (hD : ¬ D.HasNoLoop)
    (F : W [⋀^Fin 2]→L[ℝ] EuclideanSpace ℝ (Fin 3)) (w : Fin 4 → W) :
    collapseIntegral D F w = 0 := by
  obtain ⟨h, hT, hh⟩ := exists_loop hD
  have h1 : ∀ x X Z, edgeAngularForm D F x h ![X, Z] = 0 := fun x X Z => by
    refine Eq.trans ?_ ((neg_globalAngularForm_edge D F x h X Z).trans
      (flatEdgeForm_eq_zero _ _ _ hh _ _))
    refine congrArg (-globalAngularForm F _ ·) (funext fun i => ?_)
    fin_cases i <;> rfl
  have h0 : ∀ x f, edgeProductValue D F x f = 0 := fun x f => by
    rw [edgeProductValue, Finset.sum_eq_zero fun σ _ => by
      rw [Finset.prod_eq_zero hT (h1 _ _ _), mul_zero], mul_zero]
  simp [collapseIntegral, h0]

end Loop

/-- **The integral over the face of total collapse** of a graph is a multiple of the Pontryagin
form, and the factor is given by the coefficient of the proof. -/
theorem collapseIntegral_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : W [⋀^Fin 2]→L[ℝ] EuclideanSpace ℝ (Fin 3)) (w : Fin 4 → W) :
    collapseIntegral D F w = -(8 * KKT.graphCoefficient D) *
      (inner ℝ (F ![w 0, w 1]) (F ![w 2, w 3]) - inner ℝ (F ![w 0, w 2]) (F ![w 1, w 3]) +
        inner ℝ (F ![w 0, w 3]) (F ![w 1, w 2])) := by
  by_cases hD : D.HasNoLoop
  swap
  · simp [collapseIntegral_eq_zero hD, graphCoefficient_eq_zero hD]
  refine integral_sphere (form := fun x h X Z => edgeAngularForm D F x h ![X, Z])
    (frame := collapseFrame w) hD F w (fun x h X Z => ?_) fun _ _ => rfl
  refine congrArg (-globalAngularForm F _ ·) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- A number is the official coefficient of a graph exactly when it is `-16 π²` times the normalised
coefficient of the proof. -/
theorem isAnomalyCoefficient_iff_graphCoefficient {r : ℝ} :
    IsAnomalyCoefficient D r ↔ r = -(16 * Real.pi ^ 2) * KKT.graphCoefficient D := by
  have hπ := Real.pi_ne_zero
  constructor
  · intro h
    have h1 := (h testCurvature).symm.trans (collapseIntegral_eq testCurvature _)
    simp [testCurvature_apply] at h1
    field_simp at h1
    linarith
  · rintro rfl F e
    rw [collapseIntegral_eq]
    field_simp
    ring

/-- **Anomaly coefficients.** For a graph with `e` edges the official coefficient is `-16 π² / 2 ^
e` times the coefficient of the proof. -/
theorem isAnomalyCoefficient_iff {r : ℝ} : IsAnomalyCoefficient D r ↔
    r = -(16 * Real.pi ^ 2) / 2 ^ D.tailSlots.card *
      KKT.anomalyCoefficient 0 (slotPair_involutive D) (mem_tailSlots_iff D)
        KKT.anomalyConstant := by
  rw [isAnomalyCoefficient_iff_graphCoefficient, KKT.graphCoefficient, ← mul_assoc,
    div_eq_mul_inv]

end Published3.Links.AnomalyCoefficient
