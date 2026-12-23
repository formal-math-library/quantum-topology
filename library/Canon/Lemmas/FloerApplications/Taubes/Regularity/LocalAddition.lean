/-
Maps like the exponential map of a metric, on closed three-manifolds.
-/
import Canon.Lemmas.Manifold.LocalAddition
import Canon.Lemmas.Manifold.SmoothRetraction

/-!
# Local additions exist

A closed manifold in a Euclidean space is a smooth retract of a neighbourhood. A tangent vector is
added to its base point in the Euclidean space, and the sum is sent back to the manifold.

## Main results

* `FarFloer.Taubes.exists_isLocalAddition`
-/

open Filter
open Manifold (IsLocalAddition)
open scoped ContDiff Manifold Topology

namespace FarFloer.Taubes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A closed three-manifold has a map like the exponential map of a metric. -/
theorem exists_isLocalAddition [CompactSpace M] [T2Space M] :
    ∃ E : TangentBundle (𝓡 3) M → M, IsLocalAddition E := by
  rcases isEmpty_or_nonempty M with h | h
  · exact ⟨fun v => v.1, fun p => h.elim p, fun p => h.elim p, fun p => h.elim p⟩
  obtain ⟨N, ι, U, r, hι, hU, hr, hmem, hrι⟩ := Manifold.exists_smooth_retraction (n := 3) (M := M)
  let D (p : M) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    mfderiv (𝓡 3) (𝓡 N) ι p
  have hF : ContMDiff (𝓡 3).tangent (𝓡 N) ∞
      fun v : TangentBundle (𝓡 3) M => ι v.1 + D v.1 v.2 :=
    (hι.comp (Bundle.contMDiff_proj _)).add
      ((contMDiff_snd_tangentBundle_modelSpace _ _).comp (hι.contMDiff_tangentMap (by simp)))
  have h0 (p : M) : ι p + D p 0 = ι p := by rw [map_zero, add_zero]
  have hU' (p : M) : ι p + D p 0 ∈ U := (h0 p).symm ▸ hmem p
  have hr' {x} (hx : x ∈ U) : ContMDiffAt (𝓡 N) (𝓡 3) ∞ r x := hr.contMDiffAt (hU.mem_nhds hx)
  refine ⟨fun v => r (ι v.1 + D v.1 v.2), fun p => ?_, fun p => (congrArg r (h0 p)).trans (hrι p),
    fun p v => ?_⟩
  · exact (hF.continuous.continuousAt.eventually (hU.mem_nhds (hU' p))).mono fun v hv =>
      (hr' hv).comp v (hF v)
  · let R : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 N) (𝓡 3) r (ι p)
    have h1 (q) (hq : q = ι p) : HasMFDerivAt (𝓡 N) (𝓡 3) r q R := by
      subst hq
      exact ((hr' (hmem p)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := ((h1 _ rfl).comp p ((hι p).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [show r ∘ ι = id from funext hrι, mfderiv_id] at h2
    have h3 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 N) (fun w => ι p + D p w) 0 (D p) :=
      ((D p).hasFDerivAt.const_add (ι p)).hasMFDerivAt
    exact (DFunLike.congr_fun ((h1 _ (h0 p)).comp 0 h3).mfderiv v).trans
      (DFunLike.congr_fun h2 v).symm

end FarFloer.Taubes
