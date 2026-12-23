import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.ProductPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.AmbientMaps

/-!
# Coordinates from functions of the ambient space

Holomorphic functions of the ambient space of a Kähler submanifold restrict to holomorphic
coordinates of it, if its points can be recovered from them.

## Main results

* `SeidelSmith.isProductRegion_preimage`
-/

open EmbeddedKahler Function HeegaardFloer Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace SeidelSmith

variable {E F W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [NormedAddCommGroup W] [NormedSpace ℂ W] {m d : ℕ} {Z X : Type*}
  [TopologicalSpace Z] [ChartedSpace (Fin m → ℂ) Z] [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] {ι' : Z → E} {ι : X → F} {O : Set F}

/-- The derivative of a function of the ambient space. -/
theorem hasMFDerivAt_comp_embedding {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hι : IsKahlerEmbedding (d := d) ι) {g : F → V} {x : X} {g' : F →L[ℝ] V}
    (hg : HasFDerivAt g g' (ι x)) :
    HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) (fun x => g (ι x)) x (g'.comp (differentialAt ι x)) :=
  hg.hasMFDerivAt.comp x ((hι.1.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt

/-- A map to a Kähler submanifold that is the restriction of a smooth map is smooth. -/
theorem contMDiffOn_of_ambient (hι' : IsKahlerEmbedding (d := m) ι')
    (hι : IsKahlerEmbedding (d := d) ι) (hO : IsOpen O) {q : F → E} (hq : ContDiffOn ℝ ∞ q O)
    {π : X → Z} (hπ : ∀ x, ι x ∈ O → ι' (π x) = q (ι x)) :
    ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ π (ι ⁻¹' O) := fun x hx => by
  have h1 : ∀ᶠ x' in 𝓝 x, ι' (π x') = q (ι x') :=
    (hι.1.contMDiff.continuous.continuousAt.eventually_mem (hO.mem_nhds hx)).mono hπ
  have h2 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ (ι' ∘ π) x :=
    ((hq.contDiffAt (hO.mem_nhds hx)).contMDiffAt.comp x (hι.1.contMDiff x)).congr_of_eventuallyEq h1
  exact ((ContMDiffAt.iff_comp_isImmersionAt (hι'.1.isImmersion.isImmersionAt (π x))).2
    ⟨hι'.1.isEmbedding.continuousAt_iff.2 h2.continuousAt, h2⟩).contMDiffWithinAt

variable [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **Holomorphic coordinates from the ambient space.**  The functions `q` and `z` of the ambient
space are coordinates, as `H` recovers the points from them. -/
theorem isProductRegion_preimage [FiniteDimensional ℝ W] (hι' : IsKahlerEmbedding (d := m) ι')
    (hι : IsKahlerEmbedding (d := d) ι) (hO : IsOpen O) {q : F → E} (hq : ContDiffOn ℝ ∞ q O)
    (hqd : DifferentiableOn ℂ q O) {z : F → W} (hz : ContDiffOn ℝ ∞ z O)
    (hzd : DifferentiableOn ℂ z O) {π : X → Z} (hπ : ∀ x, ι x ∈ O → ι' (π x) = q (ι x))
    {H : E × W → F} (hH : ∀ x, ι x ∈ O → DifferentiableAt ℝ H (q (ι x), z (ι x)) ∧
      H (q (ι x), z (ι x)) = ι x)
    (hd : Module.finrank ℝ (Fin d → ℂ) = Module.finrank ℝ ((Fin m → ℂ) × W)) :
    IsProductRegion m d π (fun x => z (ι x)) (ι ⁻¹' O) := by
  have ho : IsOpen (ι ⁻¹' O) := hO.preimage hι.1.contMDiff.continuous
  have hπs := contMDiffOn_of_ambient hι' hι hO hq hπ
  have hzs : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ (fun x => z (ι x)) (ι ⁻¹' O) :=
    hz.contMDiffOn.comp hι.1.contMDiff.contMDiffOn fun x hx => hx
  have hq' : ∀ x, ι x ∈ O → HasFDerivAt q ((fderiv ℂ q (ι x)).restrictScalars ℝ) (ι x) :=
    fun x hx => ((hqd.differentiableAt (hO.mem_nhds hx)).hasFDerivAt).restrictScalars ℝ
  have hz' : ∀ x, ι x ∈ O → HasFDerivAt z ((fderiv ℂ z (ι x)).restrictScalars ℝ) (ι x) :=
    fun x hx => ((hzd.differentiableAt (hO.mem_nhds hx)).hasFDerivAt).restrictScalars ℝ
  have h1 : ∀ x, ι x ∈ O → ∀ v : Fin d → ℂ,
      differentialAt ι' (π x) (pairDeriv (m := m) (d := d) π (fun x => z (ι x)) x v).1 =
        fderiv ℂ q (ι x) (differentialAt ι x v) := fun x hx v => by
    have h3 := (((hι'.1.contMDiff (π x)).mdifferentiableAt (by simp)).hasMFDerivAt).comp x
      ((hπs.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt
    exact DFunLike.congr_fun (hasMFDerivAt_unique h3
      ((hasMFDerivAt_comp_embedding hι (hq' x hx)).congr_of_eventuallyEq
        ((ho.eventually_mem hx).mono hπ))) v
  have h2 : ∀ x, ι x ∈ O → ∀ v : Fin d → ℂ,
      (pairDeriv (m := m) (d := d) π (fun x => z (ι x)) x v).2 =
        fderiv ℂ z (ι x) (differentialAt ι x v) := fun x hx v =>
    DFunLike.congr_fun (hasMFDerivAt_comp_embedding hι (hz' x hx)).mfderiv v
  refine ⟨ho, hπs, hzs, fun x hx => ?_, fun x hx v => Prod.ext ?_ ?_⟩
  · have h3 : Injective (pairDeriv (m := m) (d := d) π (fun x => z (ι x)) x) :=
      (injective_iff_map_eq_zero _).2 fun v hv => by
        have h4 := (hasMFDerivAt_comp_embedding hι ((hH x hx).1.hasFDerivAt.comp (ι x)
          ((hq' x hx).prodMk (hz' x hx)))).congr_of_eventuallyEq
            ((ho.eventually_mem hx).mono fun x hx => (hH x hx).2.symm)
        have h5 := h1 x hx v
        have h6 := h2 x hx v
        rw [hv] at h5 h6
        refine (injective_iff_map_eq_zero _).1 (hι.1.isImmersion.injective_mfderiv (by simp) x) v ?_
        refine (DFunLike.congr_fun h4.mfderiv v).trans ?_
        refine (congrArg (fderiv ℝ H (q (ι x), z (ι x))) (Prod.ext ?_ ?_)).trans (map_zero _)
        · exact h5.symm.trans (map_zero _)
        · exact h6.symm
    exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (pairDeriv (m := m) (d := d) π
      (fun x => z (ι x)) x).toLinearMap h3 hd).toContinuousLinearEquiv, rfl⟩
  · refine hι'.1.isImmersion.injective_mfderiv (by simp) (π x) ?_
    refine (h1 x hx _).trans (Eq.trans ?_ (hι'.2.2 _ _).symm)
    rw [hι.2.2, map_smul, ← h1 x hx]
  · refine (h2 x hx _).trans ?_
    rw [hι.2.2, map_smul, ← h2 x hx]
    rfl

end SeidelSmith
