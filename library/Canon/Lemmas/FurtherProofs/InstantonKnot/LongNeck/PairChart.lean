/-
Parametrisations of the solutions near a connection by pairs of parameters.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NearPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FrameCoordinates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ProductParameters
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TranslateChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Volume

/-!
# Parametrisations by pairs of parameters

The solutions near a connection, which need not be a solution, are sums of the connection and of
small forms.  If these have pairs of parameters, then the volume of the space of solutions has a
density in the parameters.

## Main result

* `FurtherProofs.InstantonKnot.Perturbation.isDensityChart_of_isClose`: the density.
-/

open scoped Manifold ContDiff NNReal ENNReal Topology
open Set Manifold MeasureTheory Filter Metric
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {C : ℝ≥0}
  {K : Set (Unit × (M → FormSpace))}

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- Solutions at a small distance are close. -/
theorem Problem.SolutionSpace.isClose {y z : P.problem.SolutionSpace K} {δ : ℝ≥0∞}
    (h : edist y z ≤ δ) : T.IsClose univ y.field z.field δ := by
  obtain ⟨b, hb⟩ := y.isSolution.isField.2
  obtain ⟨c, hc⟩ := z.isSolution.isField.2
  rw [Problem.SolutionSpace.edist_eq, max_le_iff, max_le_iff] at h
  refine ⟨⟨b + c, fun x => norm_sub_le_of_le (hb x) (hc x)⟩, ?_, fun x hx => (hx trivial).elim⟩
  rintro p (rfl | rfl)
  exacts [h.2.1, h.2.2]

variable [P.problem.IsInvariant K] {k k' : ℕ}
  {Θ V B : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k'))}
  {γ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k') → P.problem.SolutionSpace K}
  {θ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k') → F.imaginaryForms.jets}
  {μ : Measure (OrbitSpace F.boundedGaugeGroup (P.problem.SolutionSpace K))}

/-- **The density of the volume** in a parametrisation of the solutions near a connection. -/
theorem Perturbation.isDensityChart_of_isClose (hμ : Problem.IsVolume (k + k') μ)
    (hreg : ∀ z : P.problem.SolutionSpace K, P.IsRegularPoint (k + k') z.field)
    (hC : F.imaginaryForms.IsEmbedded C) (hΘ : IsCompact Θ) (hV : IsOpen V) (hVΘ : V ⊆ Θ)
    {A : M → FormSpace} (hA : F.IsConnection A)
    (hγ : ∀ p ∈ Θ, F.theory.IsTranslate ((), A) ((), θ p) ((), (γ p).field))
    (hθ : ∀ p ∈ Θ, ContDiffAt ℝ 1 θ p)
    (hinj : ∀ p ∈ Θ, ∀ q ∈ Θ, F.IsGaugeEquivalent (γ p).field (γ q).field → p = q) {ρ : ℝ≥0}
    (hρ : 0 < ρ) (hclose : ∀ p ∈ V, ∃ u ∈ F.gaugeGroup,
      T.IsClose univ (F.gaugeTransform u (γ p).field) A ρ)
    (hnear : ∀ B, P.problem.IsSolution ((), B) → (∃ u ∈ F.gaugeGroup,
      T.IsClose univ (F.gaugeTransform u B) A (ρ + ρ)) → ∃ p ∈ Θ, F.IsGaugeEquivalent B (γ p).field)
    (hd : ∀ p ∈ V, (P.frameCoordinates (k + k') (γ p).field ∘L fderiv ℝ θ p ∘L
      EuclideanSpace.finAddEquivProd.toContinuousLinearMap).det ≠ 0)
    (hB : MeasurableSet B) (hBV : B ⊆ V) :
    IsDensityChart μ volume B (fun p => OrbitSpace.mk (γ p)) fun p =>
      |(P.frameCoordinates (k + k') (γ p).field ∘L fderiv ℝ θ p ∘L
        EuclideanSpace.finAddEquivProd.toContinuousLinearMap).det| := by
  set e : EuclideanSpace ℝ (Fin (k + k')) ≃L[ℝ]
    EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k') := EuclideanSpace.finAddEquivProd
  have hderiv (s) : fderiv ℝ (θ ∘ e) s = fderiv ℝ θ (e s) ∘L e.toContinuousLinearMap :=
    e.comp_right_fderiv
  have hθe (s) (hs : e s ∈ Θ) : ContDiffAt ℝ 1 (θ ∘ e) s :=
    (hθ (e s) hs).comp s e.contDiff.contDiffAt
  have h1 : IsOrbitChart F.boundedGaugeGroup edist (Problem.coordinates (k + k')) (e ⁻¹' V)
      (γ ∘ e) := by
    refine Perturbation.isOrbitChart_of_isTranslate hreg hC
      (e.toHomeomorph.isCompact_preimage.2 hΘ) (hV.preimage e.continuous) (preimage_mono hVΘ)
      (z := ((), A)) (j := θ ∘ e) (fun s hs => hγ (e s) hs) hθe (fun s hs t ht h =>
        e.injective (hinj _ hs _ ht (Problem.SolutionSpace.exists_smul_eq_iff.1 h).2))
      (fun s hs => ?_) (fun s hs => ?_)
    · filter_upwards [closedEBall_mem_nhds ((γ ∘ e) s) (ENNReal.coe_pos.2 hρ)] with y hy
      have h2 := QuaternionBundle.exists_isClose_trans y.isSolution.isField.1
        (γ (e s)).isSolution.isField.1 hA ⟨1, one_mem _, by
          rw [QuaternionBundle.gaugeTransform_one]
          exact Problem.SolutionSpace.isClose hy⟩ (hclose (e s) hs)
      obtain ⟨p, hp, h3⟩ := hnear y.field y.isSolution h2
      have h4 : e (e.symm p) ∈ Θ := by rwa [e.apply_symm_apply]
      exact ⟨e.symm p, h4,
        Problem.SolutionSpace.exists_smul_eq_iff.2 ⟨rfl, by
          rw [Function.comp_apply, e.apply_symm_apply]
          exact h3.symm⟩⟩
    · rw [hderiv]
      exact hd (e s) hs
  refine (hμ _ _ h1).comp e.symm.toHomeomorph.toMeasurableEquiv
    ((measurePreserving_finAddEquivProd k k').symm e.toHomeomorph.toMeasurableEquiv) hB
      (fun p hp => ?_) (fun p _ => ?_) fun p hp => ?_
  · show e (e.symm p) ∈ V
    rw [e.apply_symm_apply]
    exact hBV hp
  · exact congrArg (fun q => OrbitSpace.mk (γ q)) (e.apply_symm_apply p).symm
  · have h2 : e (e.symm p) ∈ V := by
      rw [e.apply_symm_apply]
      exact hBV hp
    have h3 := (Perturbation.hasFDerivAt_coordinates (hV.preimage e.continuous) hC
      (γ := γ ∘ e) (j := θ ∘ e) (fun s hs => hγ (e s) (hVΘ hs)) h2
        ((hθe _ (hVΘ h2)).differentiableAt one_ne_zero)).fderiv
    have h4 := congrArg
      (fun D : EuclideanSpace ℝ (Fin (k + k')) →L[ℝ] EuclideanSpace ℝ (Fin (k + k')) => |D.det|) h3
    refine Eq.trans ?_ h4.symm
    rw [hderiv, Function.comp_apply, e.apply_symm_apply]
    rfl

end FurtherProofs.InstantonKnot
