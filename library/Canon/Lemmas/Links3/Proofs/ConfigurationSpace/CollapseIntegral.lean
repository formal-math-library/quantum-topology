import Canon.Lemmas.Links3.Proofs.ConfigurationSpace.AnomalyCoefficient
import Canon.Lemmas.Manifold3.KKT.Anomaly.DiagonalRate

/-!
# The integrals over the face of total collapse

The proof that the configuration space integrals of a three-manifold do not depend on the choices
integrates, over the configurations that run together at one place, data on the blown-up diagonal.
Where these data are the global angular form of a connection, the integral is the official one of
its curvature.

## Main results

* `Published3.Links.CollapseIntegral.diagonalValue_eq_collapseIntegral`
-/

open Jacobi Manifold3.KKT MeasureTheory Published3.CollapseLemmas
open Jacobi.PointClusters (slotPair_involutive mem_tailSlots_iff slot_ends_ne)

noncomputable section

namespace Published3.Links.CollapseIntegral

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {m : ℕ}

/-- **The integrals over the face of total collapse agree**: let the data in the directions `u` at
the place `x` and the time `t` be the global angular form of a connection with curvature `F`, for
which `ξ + A X × u` is the vertical part of the tangent vector `(X, ξ)` at `u`. Then for every graph
without loops the integral of the proof is the official one, with the direction of the time as the
last of the four vectors. -/
theorem diagonalValue_eq_collapseIntegral
    {B : (q : ℝ × (M × R3)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ} {t : ℝ} {x : M}
    {F : (ℝ × R3) [⋀^Fin 2]→L[ℝ] R3} {A : ℝ × R3 →ₗ[ℝ] R3}
    (hB : ∀ u : R3, u ≠ 0 → ∀ (X Z : ℝ × R3) (ξ η : R3),
      B (t, x, u) ![(X.1, X.2, ξ), (Z.1, Z.2, η)] =
        globalAngularForm F u ![(X, ξ + cross (A X) u), (Z, η + cross (A Z) u)])
    {D : Diagram (Fin (m + 1)) Empty} (hD : D.HasNoLoop) (v : Fin 3 → R3) :
    diagonalValue B D t x v = collapseIntegral D F ![(0, v 0), (0, v 1), (0, v 2), (1, 0)] := by
  have hloop : ∀ h ∈ D.tailSlots, (D.slotPair h).1 ≠ h.1 := fun h _ => (slot_ends_ne hD h).symm
  have h0 : ∀ (u : Fin (m + 1) → R3) (h : Fin (m + 1) × Fin 3), edgeDifference D.slotPair h u ≠ 0 →
      ∀ X Z : (ℝ × R3) × (Fin (m + 1) → R3), dataEdgeForm B t x D.slotPair u h X Z =
        flatEdgeForm anomalyConstant D.slotPair u (curvatureComponent F) h
          (X.1, X.2 + rotationShear A u X.1) (Z.1, Z.2 + rotationShear A u Z.1) := by
    intro u h hne X Z
    have hs : ∀ X : (ℝ × R3) × (Fin (m + 1) → R3),
        edgeDifference D.slotPair h X.2 + cross (A X.1) (edgeDifference D.slotPair h u) =
          (X.2 + rotationShear A u X.1) (D.slotPair h).1 -
            (X.2 + rotationShear A u X.1) h.1 := fun X => by
      simp [edgeDifference, map_sub]
      abel
    rw [dataEdgeForm_apply, hB _ hne, hs, hs, ← globalAngularForm_edge]
    rfl
  have h1 : ∫ y in screenWindow (0 : Fin (m + 1)),
      screenValue 0 (slotPair_involutive D) (mem_tailSlots_iff D)
        (dataEdgeForm B t x D.slotPair (screenOf 0 y)) (gaugeSlope (screenOf 0 y))
        (rateDirections v) =
      anomalyCoefficient 0 (slotPair_involutive D) (mem_tailSlots_iff D) anomalyConstant *
        ∑ i, fourValue (curvatureComponent F i) (curvatureComponent F i) (rateDirections v) := by
    rw [← setIntegral_screenValue (slotPair_involutive D) (mem_tailSlots_iff D) anomalyConstant
      (curvatureComponent F) (rateDirections v)
      (integrableOn_curvatureCoefficient _ _ hloop anomalyConstant)]
    refine setIntegral_congr_fun (measurableSet_screenWindow 0) fun y hy => ?_
    refine Eq.trans (edgeForm_congr _ _ fun h hh a b => ?_)
      (screenValue_shift _ _ (killsRadial_flatEdgeForm _ _ (screenOf 0 y) (curvatureComponent F))
        (screenOf_anchor 0 y) (screenOf_ne_zero hy) (rotationShear A (screenOf 0 y))
        (fun X => by simp) (gaugeSlope (screenOf 0 y)) (rateDirections v))
    exact h0 _ h (fun e => hloop h hh (hy.1 (sub_eq_zero.1 e))) _ _
  have h2 (w₀ w₁ w₂ w₃ : ℝ × R3) : ∑ i, fourValue (curvatureComponent F i)
      (curvatureComponent F i) ![w₃, w₀, w₁, w₂] = -8 * (inner ℝ (F ![w₀, w₁]) (F ![w₂, w₃]) -
        inner ℝ (F ![w₀, w₂]) (F ![w₁, w₃]) + inner ℝ (F ![w₀, w₃]) (F ![w₁, w₂])) := by
    simp only [Gauge.AxelrodSinger.fourValue_self (curvatureComponent_swap F _), PiLp.inner_apply]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [curvatureComponent_swap F i w₃, curvatureComponent_apply]
    ring
  have h3 : rateDirections v = ![(1, 0), (0, v 0), (0, v 1), (0, v 2)] := by
    funext i
    fin_cases i <;> rfl
  rw [AnomalyCoefficient.collapseIntegral_eq, diagonalValue, h1, h3, h2, graphCoefficient]
  simp
  ring

end Published3.Links.CollapseIntegral
