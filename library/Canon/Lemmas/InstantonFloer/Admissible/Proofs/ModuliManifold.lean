/-
The moduli spaces of trajectories of an admissible bundle are oriented manifolds.
-/
import Canon.Lemmas.InstantonFloer.Admissible.ClassIntegrals
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.ModuliManifold

/-!
# The moduli spaces of trajectories

The moduli spaces of trajectories between two generators of the instanton homology of an admissible
bundle are oriented manifolds in the dimensions one to four.  Their charts are the parametrised
pieces through which the integrals over them are defined, and these are the integrals over the
manifolds.

## Main results

* `InstantonFloer.Admissible.OrientationData.exists_moduliManifold`
-/

open scoped Manifold ContDiff
open Set InstantonWeb InstantonFloer.Admissible GaugeAnalysis.Marking FurtherProofs.InstantonKnot

noncomputable section

namespace FurtherProofs.InstantonKnot.Official.IsCarried

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {o : Manifold.Orientation I M} {w : Set M} {a : FloerData o w}
  {d d' : OrientationData a} {τ : a.CriticalClass → FrameZeroForm a.atlas} (h : IsCarried d d' τ)

include h

omit [CompactSpace M] in
/-- **The moduli spaces of trajectories** are carried to each other. -/
theorem bijOn_trajectories (x y : a.CriticalClass) (k : ℤ) :
    BijOn (fun (B : ℝ → FrameOneForm a.atlas) t => carriedForm (τ x) (B t)) (d.trajectories x y k)
      (d'.trajectories x y k) := by
  have h1 {d : OrientationData a} {B} (hB : B ∈ d.trajectories x y k) t :
      (d.rep x).bundle.IsConnection (B t) := by
    obtain ⟨σ, β, -, h6, -⟩ := hB
    exact h6.1 t
  refine ⟨fun B hB => h.mem_trajectories hB, fun B hB B' hB' e => ?_, fun B hB => ?_⟩
  · rw [← h.carriedForm_star (h1 hB), ← h.carriedForm_star (h1 hB')]
    exact funext fun t => congrArg _ (congrFun e t)
  · have h7 := h.symm.carriedForm_star (h1 hB)
    simp only [star_star] at h7
    exact ⟨_, h.symm.mem_trajectories hB, h7⟩

end FurtherProofs.InstantonKnot.Official.IsCarried

namespace InstantonFloer.Admissible.OrientationData

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : Set M} {a : FloerData o w}
  (d : OrientationData a) (x y : a.CriticalClass)

/-- **The moduli spaces of trajectories are oriented manifolds**, and the integrals over them are
the integrals over these manifolds.  For `k = 1, …, 4` there are an oriented manifold `Q` of
dimension `k` and a bijection `F` from `Q` to the moduli space of trajectories of index `k` from `x`
to `y`.  Its derivative `D`, moved to the gauge slices, makes the charts of `Q` parametrised pieces
of the moduli space, and the orientation of `Q` is the coherent one.  The integral over the moduli
space of a form whose pull-back to `Q` is continuous with compact support is the integral of this
pull-back over `Q`. -/
theorem exists_moduliManifold {k : ℕ} (hk0 : k ≠ 0) (hk4 : k ≤ 4) :
    ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) Q)
      (_ : IsManifold (𝓡 k) ∞ Q) (_ : T2Space Q) (_ : SigmaCompactSpace Q)
      (oQ : Manifold.Orientation (𝓡 k) Q) (F : Q → ℝ → FrameOneForm a.atlas)
      (D : (p : Q) → TangentSpace (𝓡 k) p →ₗ[ℝ] FramePairPath a.atlas),
      BijOn F univ (d.trajectories x y k) ∧
      (∀ q, ∃ σ, d.IsParametrisation x y (extChartAt (𝓡 k) q).target
        (F ∘ (extChartAt (𝓡 k) q).symm) (fun s j => D _ (mfderiv (𝓡 k) (𝓡 k)
          (extChartAt (𝓡 k) q).symm s (EuclideanSpace.single j 1))) σ) ∧
      (∀ p u (σ : ℤ), d.IsFrameSign x y (F p) (fun j => D p (u j)) σ →
        σ = Manifold.frameSign (oQ.toFun p) (u ∘ Fin.cast finrank_euclideanSpace_fin)) ∧
      ∀ (Ω : TrajectoryForm a.atlas k) (α : (p : Q) → TangentSpace (𝓡 k) p [⋀^Fin k]→L[ℝ] ℝ) r,
        Manifold.ContinuousInCharts (𝓡 k) α → IsCompact (closure {p | α p ≠ 0}) →
          (∀ p u, α p u = Ω (F p) fun j => D p (u j)) →
            (d.IsModuliIntegral x y Ω r ↔ r = Manifold.integral (𝓡 k) oQ α) := by
  have := a.t2Space
  have := a.compactSpace
  have e := Closed.nonempty_orientedFrame_of_compactSpace o
  obtain ⟨-, σ, ρ, -, h, η, d', τ, ho, hc⟩ := (d.slice e).exists_isOfficial
  obtain ⟨s, rfl⟩ := (d.slice e).classEquiv.surjective x
  obtain ⟨t, rfl⟩ := (d.slice e).classEquiv.surjective y
  obtain ⟨Q, _, _, _, _, _, F, v, hF, hp⟩ := ho.exists_manifold h.2.isInvariant hk0 hk4 s t
  obtain ⟨oQ, D, hD, hD'⟩ := Official.exists_orientation (Q := Q)
    (F := fun q r => carriedForm (fun i z => star (τ ((d.slice e).classEquiv s) i z)) (F q r))
    (v := fun q u j => conjugate (fun i z => star (τ ((d.slice e).classEquiv s) i z)) (v q u j))
    fun q => hc.symm.isParametrisation (hp q)
  have hF' := (hc.symm.bijOn_trajectories _ _ _).comp hF
  exact ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oQ, _, D,
    hF', fun q => ⟨_, hD q⟩, hD', fun Ω α r hα hc hΩ => Official.isModuliIntegral_iff_eq_integral
      (D := fun p => D p) hF' (fun q => ⟨_, hD q⟩) hD' hα hc hΩ⟩

end InstantonFloer.Admissible.OrientationData
