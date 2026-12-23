/-
The generators of short orbits are a cycle and a cocycle.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.Cycle
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.ExtremeGenerator
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.ShortSystem

/-!
# The generators of short orbits

In a diagram that reads the boxes of a changed flow the short orbits in one direction are the points
of a generator.  If their integrals are the least ones, this generator is a term of no boundary; if
they are the greatest ones, it is a cycle.

## Main results

* `RimField.FlowBoxes.ReadsBoxes.hatDifferential_apply_state_univ`
* `RimField.FlowBoxes.ReadsBoxes.hatDifferential_single_state_empty`
-/

noncomputable section

open Set Filter Function Topology
open Canon (LinearZeroFlow)
open FloerAnalysis HeegaardFloer Manifold
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField.FlowBoxes.ReadsBoxes

variable {M : Canon.ClosedOrientedManifold 3} {N : ℕ} {B : FlowBoxes M.carrier N} {h : B.Settles}
  {h' : B.reverse.Settles} {H : LinearZeroFlow M} {D : PointedDiagram} {R : FlowReading H D}
  {C : D.Surface × ℝ → M.carrier} (hB : ReadsBoxes h h' R C) {σ u : M.carrier → M.carrier}
include hB

section System

variable {b : Bool} (hub : ∀ w : RimSaddle B.turning,
  u (B.point w.1 (w.2, 0)) = B.point w.1 (shortOrbit (B.isTurning w.1) b w.2 0, 0))
include hub

/-- The short orbits are a system of orbits of the flow that is read. -/
theorem isOrbitSystem (hu : IsOrbitSystem (toLinearZeroFlow h h') σ u) : IsOrbitSystem H σ u := by
  have key : ∀ q ∈ H.zeros 1, ∀ t, H.flow t (u q) = (toLinearZeroFlow h h').flow t (u q) :=
    fun q hq t => by
      obtain ⟨w, hw⟩ := (saddleEquiv h h').surjective ⟨q, hB.zeros_eq ▸ hq⟩
      obtain rfl : B.point w.1 (w.2, 0) = q := congrArg Subtype.val hw
      have hr := isRimOrbit_shortOrbit (B.isTurning w.1) b w.2
      rw [hub, (hB.flow_rim hr).2, FlowBoxes.flow_rim (toLinearZeroFlow h h').isFlow w.1 hr]
  refine ⟨hB.zeros_eq ▸ hu.bijOn, fun q hq => ?_, fun q hq => ?_⟩
  · simp only [key q hq]
    exact hu.tendsto_atBot q (hB.zeros_eq ▸ hq)
  · simp only [key q hq]
    exact hu.tendsto_atTop q (hB.zeros_eq ▸ hq)

/-- The feet of the short orbits are the points of a generator. -/
theorem foot_mem_points {e : Fin D.k ≃ Fin N}
    {hw : ∀ m, D.w m ∈ B.middleFeet C (e m) (Metric.ball 0 1)} {hl : B.HasLines}
    {hl' : B.reverse.HasLines}
    {ho : ∀ i, ∀ x ∈ (B.chart i).source, (Manifold.Orientation.ofOther M.orientation).PreservesAt
      (Manifold.Orientation.euclidean 3) (B.chart i) x} {A : Finset (Fin D.k)}
    (hA : ∀ m, decide (m ∈ A) = b) {q : M.carrier} (hq : q ∈ H.zeros 1) :
    R.foot (u q) ∈ SymmetricProductSpace.points ((hB.toRims e hw hl hl' ho).state A).1 := by
  obtain ⟨w, hw'⟩ := (saddleEquiv h h').surjective ⟨q, hB.zeros_eq ▸ hq⟩
  obtain rfl : B.point w.1 (w.2, 0) = q := congrArg Subtype.val hw'
  rw [Rims.state, SymmetricProductSpace.points_mk, Multiset.mem_coe, List.mem_ofFn]
  refine ⟨(hB.toRims e hw hl hl' ho).low w, ?_⟩
  rw [Rims.statePoint, Equiv.symm_apply_apply, hA, hub]
  rfl

end System

variable {M' : Type*} [TopologicalSpace M'] [T2Space M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
  {o : Manifold.Orientation (𝓡 3) M'} (hD : D.IsDiagramOf o)
  (hM : ∀ f : C(M', Circle), Bruschlinsky.IsNull f) (T : AnalyticData D)
  {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p} (hJ : T.IsPath J)
  (e : Fin D.k ≃ Fin N) (hw : ∀ m, D.w m ∈ B.middleFeet C (e m) (Metric.ball 0 1))
  (hl : B.HasLines) (hl' : B.reverse.HasLines)
  (ho : ∀ i, ∀ x ∈ (B.chart i).source, (Manifold.Orientation.ofOther M.orientation).PreservesAt
    (Manifold.Orientation.euclidean 3) (B.chart i) x)
  {l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  (hu : IsOrbitSystem (toLinearZeroFlow h h') σ u)
  (hleast : ∀ τ y, IsOrbitSystem H τ y → (∀ q ∈ H.zeros 1, ∃ t, H.flow t (y q) = u q) ∨
    ∑ q ∈ H.zeros 1, orbitIntegral H l (u q) < ∑ q ∈ H.zeros 1, orbitIntegral H l (y q))
  {η : (x : D.Surface) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ}
  (hη : IsSmoothForm 𝓘(ℝ, ℂ) η) (hpos : IsAreaNonneg D η) {F G : D.Surface → ℝ}
  (hF : IsPrimitiveAlong D.lower η F) (hG : IsPrimitiveAlong D.upper η G)
include hD hM hJ hu hleast hη hpos hF hG

/-- **The generator of second short crossings** is a term of no boundary, if its orbits have the
least integral. -/
theorem hatDifferential_apply_state_univ (hub : ∀ w : RimSaddle B.turning,
      u (B.point w.1 (w.2, 0)) = B.point w.1 (shortOrbit (B.isTurning w.1) true w.2 0, 0))
    (hFG : ∀ p ∈ H.zeros 1, ∀ q ∈ H.zeros 2, ∀ z ∈ comingFrom R.collar p,
      z ∈ goingTo R.collar q → F z - G z = orbitIntegral H l (R.collar (z, 0)))
    (z : D.Generator →₀ ZMod 2) :
    D.hatDifferential J z ((hB.toRims e hw hl hl' ho).state Finset.univ) = 0 :=
  hatDifferential_apply_eq_zero hD hM T.toNearlySymmetricData hJ hη hpos hF hG (fun _ hy =>
    R.tupleSum_lt_of_isOrbitSystem hFG (hB.isOrbitSystem hub hu) hleast
      (fun _ hq => hB.foot_mem_points hub (by simp) hq) hy) z

/-- **The generator of first short crossings** is a cycle, if its orbits have the greatest
integral. -/
theorem hatDifferential_single_state_empty (hub : ∀ w : RimSaddle B.turning,
      u (B.point w.1 (w.2, 0)) = B.point w.1 (shortOrbit (B.isTurning w.1) false w.2 0, 0))
    (hFG : ∀ p ∈ H.zeros 1, ∀ q ∈ H.zeros 2, ∀ z ∈ comingFrom R.collar p,
      z ∈ goingTo R.collar q → G z - F z = orbitIntegral H l (R.collar (z, 0))) :
    D.hatDifferential J (Finsupp.single ((hB.toRims e hw hl hl' ho).state ∅) 1) = 0 :=
  hatDifferential_single_eq_zero hD hM T.toNearlySymmetricData hJ hη hpos hF hG fun _ hy => by
    have h1 := R.tupleSum_lt_of_isOrbitSystem hFG (hB.isOrbitSystem hub hu) hleast
      (fun _ hq => hB.foot_mem_points (e := e) (hw := hw) (hl := hl) (hl' := hl') (ho := ho)
        (A := ∅) hub (by simp) hq) hy
    linarith

end FurtherProofs.TautFoliation.RimField.FlowBoxes.ReadsBoxes

end
