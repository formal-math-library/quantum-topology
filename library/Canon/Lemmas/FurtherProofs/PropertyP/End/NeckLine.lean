/-
Solutions of the perturbed equation of anti-self-duality on a neck are gradient lines.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Energy
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.CylinderLine

/-!
# Gradient lines on necks

On a part of a framed four-manifold which is a product of an interval and a closed three-manifold,
a solution of the equation of anti-self-duality, perturbed by the gradient of a function of the
connections on the slices, is a gradient line, with the time reversed and in a twisted gauge.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.exists_gradientLine`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold
open FarTopology.InstantonClosed (formVelocity IsSmoothPath)
open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N}
  {f : InstantonFloer.Closed.OrientedFrame o}
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {S : Set ℝ} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
  {P : InstantonFloer.Closed.PerturbationFamily f} {π : P.Element} {A : Fin 4 → M → ℍ[ℝ]}

/-- **Solutions on a neck are gradient lines.** -/
theorem IsProductPart.exists_gradientLine (h : IsProductPart G f.toFun e S τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f.toFun q)
    (hA : IsConnection I q A) (hS : IsOpen S) {a b : ℝ} (hab : Icc a b ⊆ S)
    (hflow : ∀ t ∈ Icc a b, ∀ i y,
      selfDualCurvature (isLocalFrameOn_cylinderFrame f.isFrame) (productForm R j A) i (t, y) +
        P.gradient π (fun i y => productForm R j A i.succ (t, y)) i y = 0) :
    ∃ (u : ℝ → N → ℍ[ℝ]) (C : ℝ → Fin 3 → N → ℍ[ℝ]), (∀ t, u t ∈ gaugeGroup (𝓡 3) q) ∧
      IsSmoothPath C ∧ (∀ t, IsConnection (𝓡 3) q (C t)) ∧ ∀ t ∈ Icc a b,
        C (-t) = gaugeTransform f.toFun (u t) (fun i y => productForm R j A i.succ (t, y)) ∧
        formVelocity C (-t) = InstantonFloer.Closed.vectorField P π (C (-t)) ∧
        ∀ i y, ‖formVelocity C (-t) i y‖ = ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame)
          (productForm R j A) 0 i.succ (t, y)‖ := by
  obtain ⟨u, C, -, hu, hC, h1⟩ := (h.isConnectionOver he ht ht' hA).exists_gradientLine ht' hS
    isClosed_Icc hab hflow
  exact ⟨u, C, hu, hC.contMDiff, hC.isConnection, fun t ht => (h1 t ht).2⟩

end FurtherProofs.PropertyP
