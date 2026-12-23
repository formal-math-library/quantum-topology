/-
Bundles over the orbifold of a bifold are bifold bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FrameConnection
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FramedBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TwistedFrames

/-!
# Bifold bundles from bundles over the orbifold

A bundle of quaternion algebras over the orbifold of a bifold atlas with convex domains has smooth
frames in all charts, also at the singular points.  The changes of these frames are a bifold bundle,
if stabilisers of order two act on the fibres, and the connection is one of the bifold bundle.

## Main results

* `FurtherProofs.Orbifold.Official.exists_bifoldBundle_of_isChartFrame`: the bifold bundle.
* `FurtherProofs.Orbifold.Official.exists_bifoldBundle`: each bundle is that of a bifold bundle.
-/

open scoped Manifold Quaternion
open InstantonWeb GaugeAnalysis
open FarTopology.Excision.FrameHolonomy (isRotation_star mul_star_of_isRotation)
open FarTopology.Excision.ParallelFrame
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}
  {T : MetricFrame 𝓘(ℝ, Coord n) (Bifold A) n} {F : QuaternionBundle T}

/-- **The bifold bundle** of smooth frames in all charts. -/
theorem exists_bifoldBundle_of_isChartFrame {W : FrameZeroForm A} (hW : ∀ i, IsChartFrame F i (W i))
    (ht : ∀ i, ∀ x ∈ A.domain i, ∀ s ∈ signGroup (A.axes i), s ≠ 1 → signAct s x = x →
      (∀ s' ∈ signGroup (A.axes i), signAct s' x = x → s' = 1 ∨ s' = s) →
        F.IsTwistedAt (A.chart i x)) :
    ∃ P : BifoldBundle A, P.transition = fun i j x y => W j y * star (W i x) := by
  have hr (i : A.Index) (x : Coord n) : IsRotation (W i x) := (hW i).isRotation x
  refine ⟨⟨fun i j x y => W j y * star (W i x),
    fun i j x y _ _ _ => isRotation_mul (hr j y) (isRotation_star (hr i x)),
    fun i x _ => mul_star_of_isRotation (hr i x), fun i j l x y z _ _ _ _ _ => ?_,
    fun i j U ψ hψ => ?_, fun i x hx s hs hs1 hsx hs' U k hU hxU hk he => ?_⟩, rfl⟩
  · rw [mul_assoc, ← mul_assoc (star (W j y)), (hr j y).1, one_mul]
  · obtain ⟨k, hk, -, he⟩ := (hW i).exists_factor (hW j) hψ
    refine ⟨k, hk, fun y hy hf => ?_⟩
    rw [← he y hy hf, mul_assoc, mul_star_of_isRotation (hr i y), mul_one]
  · refine (hW i).ne_one_of_isTwistedAt hx hs hsx hs' (ht i x hx s hs hs1 hsx hs') hU hxU hk
      fun y hy hf => ?_
    rw [he y hy hf, mul_assoc, (hr i y).1, mul_one]

/-- **Bundles over the orbifold of a bifold** are those of bifold bundles. -/
theorem exists_bifoldBundle (F : QuaternionBundle T) (g : BifoldMetric A) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) (ht : ∀ i, ∀ x ∈ A.domain i, ∀ s ∈ signGroup (A.axes i),
      s ≠ 1 → signAct s x = x → (∀ s' ∈ signGroup (A.axes i), signAct s' x = x → s' = 1 ∨ s' = s) →
        F.IsTwistedAt (A.chart i x)) :
    ∃ (P : BifoldBundle A) (B : FrameOneForm A) (hB : P.IsConnection B)
      (U : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), (∀ x p q, U x (p * q) = U x p * U x q) ∧
        (quaternionBundle g ho hA hB).IsCovered F.toMetricBundle (.refl _) U := by
  choose W hW using fun i => exists_isChartFrame F (hA i)
  obtain ⟨P, hP⟩ := exists_bifoldBundle_of_isChartFrame hW ht
  obtain ⟨B, hB⟩ := exists_isConnection_of_isChartFrame hW hP
  exact ⟨P, B, hB, (exists_isCovered_of_isChartFrame hW hP g ho hA hB).imp fun _ h => ⟨h.1, h.2.1⟩⟩

end FurtherProofs.Orbifold.Official
