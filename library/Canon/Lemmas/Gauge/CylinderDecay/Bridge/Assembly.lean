/-
The limit of an instanton in temporal gauge on a half cylinder.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Decay
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.Acyclic
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.Coordinates
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.Convergence
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.Flow
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.Presentation

/-!
# The flat limit in temporal gauge

In finitely many coordinate systems an anti-self-dual connection of finite energy in temporal
gauge is a flow of finite energy on a coordinate model.  Its limit is a flat connection of the
bundle, approached exponentially fast.

## Main result

* `Gauge.CylinderDecay.exists_flat_limit`.
-/

open scoped Manifold ContDiff Topology ENNReal Matrix.Norms.L2Operator
open Filter Set MeasureTheory Bundle
open Gauge.MatrixBundle

set_option maxSynthPendingDepth 3

noncomputable section

universe u w

namespace Gauge.CylinderDecay

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} [NormedAlgebra ℝ (Matrix (Fin N) (Fin N) 𝕜)]
  [CompleteSpace (Matrix (Fin N) (Fin N) 𝕜)]
  {G : Submonoid (Matrix (Fin N) (Fin N) 𝕜)} [Fact (G ≤ Matrix.unitaryGroup (Fin N) 𝕜)]
  {P : MatrixBundle.{w} (𝓡 3) M G}

/-- **The flat limit.**  An anti-self-dual connection of finite energy in temporal gauge converges
exponentially to a flat connection if all flat connections are acyclic. -/
theorem exists_flat_limit (L : LieFrame G)
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (o : Manifold.Orientation (𝓡 3) M)
    (hP : ∀ ρ : P.Connection, ρ.IsFlat → Subsingleton (ρ.twistedCohomology 1))
    {A : HalfCylinderConnection P} (h0 : ∀ i t x, A.temporal i t x = 0)
    (hA : A.IsAntiSelfDual g o) (hE : A.energy g < ⊤) :
    ∃ ρ : P.Connection, ρ.IsFlat ∧ A.ConvergesExponentially ρ := by
  obtain ⟨n, ⟨C⟩⟩ := exists_charts o P.isOpen_baseSet P.exists_mem
  obtain ⟨Y, hY, hN⟩ := C.exists_isPresentation g L
  have hflow := hY.isFlow_localForm g (fun γ x _ => congrFun (hN γ) x) h0 hA hE
  obtain ⟨δ, hδ, b, hb, hflat, hdecay⟩ :=
    hflow.exists_exponential_limit (hY.hasAcyclicFlat hP)
  have hcov : ∀ p, ∃ γ, p ∈ (C.ψ γ).source ∧ C.ψ γ p ∈ (C.ψ γ).target := fun p => by
    obtain ⟨γ, hγ⟩ := C.exists_mem_source p
    exact ⟨γ, hγ, (C.ψ γ).map_source hγ⟩
  obtain ⟨ρ, hρ⟩ := C.exists_connection_of_components L
    (V := fun γ => (C.ψ γ).target) (fun γ => (C.ψ γ).open_target) (fun _ => Subset.rfl) hcov b
    (fun γ l => hY.Q_eq γ ▸ hb.smooth γ l) (fun γ δ' x _ hx _ l v => by
      have hO : x ∈ Y.O γ δ' := by rwa [hY.O_eq]
      have h := hb.trans γ δ' x hO l v
      rwa [hY.pd_g_apply L hO, hY.g_eq γ δ' x hO, hY.τ_eq] at h)
  refine ⟨ρ, C.isFlat_of_curv_eq_zero L (V := fun γ => (C.ψ γ).target)
    (fun γ => (C.ψ γ).open_target) (fun _ => Subset.rfl) hcov ρ (fun γ l x hx => ?_), ?_⟩
  · rw [← hflat γ l x (by rwa [hY.Q_eq])]
    have he : ∀ j, localForm L (C.ψ γ) (ρ.form (C.index γ)) j =ᶠ[𝓝 x] b γ j := fun j =>
      eventuallyEq_of_mem ((C.ψ γ).open_target.mem_nhds hx) fun y hy => hρ γ j y hy
    simp only [curv, pd_congr (he _), (he _).self_of_nhds]
  · refine C.convergesExponentially_of_components L h0 hδ fun γ l m K hK hKc => ?_
    obtain ⟨Cst, hCst⟩ := hdecay γ l m K (by rwa [hY.Q_eq]) hKc
    refine ⟨Cst, fun t ht x hx => ?_⟩
    refine le_of_eq_of_le (congrArg norm ?_) (hCst t ht x hx)
    refine ((Filter.eventuallyEq_of_mem ((continuous_snd.isOpen_preimage _
      (C.ψ γ).open_target).mem_nhds (hK hx : (t, x).2 ∈ (C.ψ γ).target))
      fun p hp => ?_).iteratedFDeriv ℝ m).eq_of_nhds
    simp only [hρ γ l p.2 hp]

end Gauge.CylinderDecay

end
