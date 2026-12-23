/-
Complex charts of Kähler submanifolds.
-/
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.KahlerPhases
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic

/-!
# Kähler submanifolds are complex manifolds

Near each of its points a Kähler submanifold of a Hermitian space has a chart that is the
restriction of a complex linear map.  These charts have holomorphic changes of coordinates.

## Main results

* `FurtherNotions.KahlerFloer.exists_isKahlerEmbedding_complex`
-/

open Set Function EmbeddedKahler SeidelSmith SeidelSmith.StripIndex
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KahlerFloer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} (hι : IsKahlerEmbedding (d := d) ι)
include hι

/-- Near each point a complex linear map is a chart. -/
theorem exists_linear_chart (p : M) :
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ M, p ∈ e.source ∧
      ∃ π : E →L[ℂ] (Fin d → ℂ), ∀ q ∈ e.source, e q = π (ι q) := by
  obtain ⟨π₀, hπ₀⟩ := (complexDifferential hι p).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (injective_mfderiv_of_isKahlerEmbedding hι p))
  let π : E →L[ℂ] (Fin d → ℂ) := LinearMap.toContinuousLinearMap π₀
  have hf : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ fun q => π (ι q) :=
    (π.restrictScalars ℝ).contDiff.contMDiff.comp hι.1.contMDiff
  have hd : ∀ v, (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (fun q => π (ι q)) p :
      (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) v = v := fun v => by
    have h1 := mfderiv_comp p (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, Fin d → ℂ))
      (g := π.restrictScalars ℝ) (π.restrictScalars ℝ).differentiableAt.mdifferentiableAt
      ((hι.1.contMDiff p).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h1
    exact (DFunLike.congr_fun h1 v).trans (LinearMap.congr_fun hπ₀ v)
  obtain ⟨Φ, hp, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall hf) (x := p)
    ⟨fun v w h => (hd v).symm.trans (h.trans (hd w)), fun v => ⟨v, hd v⟩⟩
  exact ⟨Φ.toOpenPartialHomeomorph, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    Φ.contMDiffOn_toFun Φ.contMDiffOn_invFun, hp, π, fun q hq => (hΦ hq).symm⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- In such a chart the embedding is holomorphic. -/
theorem contDiffOn_comp_symm {e : OpenPartialHomeomorph M (Fin d → ℂ)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ M) {π : E →L[ℂ] (Fin d → ℂ)}
    (hπ : ∀ q ∈ e.source, e q = π (ι q)) : ContDiffOn ℂ ω (ι ∘ e.symm) e.target := by
  refine StableMappingClass.Moduli.contDiffOn_omega_of_differentiableOn e.open_target fun u hu => ?_
  let B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e.symm u
  have hA : HasFDerivAt (ι ∘ e.symm) ((differentialAt ι (e.symm u)).comp B) u :=
    (((hι.1.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt.comp u
      (((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
        (e.open_target.mem_nhds hu)).mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
  have hB : ∀ v, π (differentialAt ι (e.symm u) (B v)) = v := fun v => by
    have h1 := (π.restrictScalars ℝ).hasFDerivAt.comp u hA
    have h2 : π.restrictScalars ℝ ∘ ι ∘ e.symm =ᶠ[𝓝 u] id := by
      filter_upwards [e.open_target.mem_nhds hu] with w hw
      exact (hπ _ (e.map_target hw)).symm.trans (e.right_inv hw)
    exact DFunLike.congr_fun ((h1.congr_of_eventuallyEq h2.symm).unique (hasFDerivAt_id u)) v
  let T : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) := π.toLinearMap ∘ₗ complexDifferential hι (e.symm u)
  have hT : Surjective T := fun v => ⟨B v, hB v⟩
  let T' := LinearEquiv.ofBijective T ⟨LinearMap.injective_iff_surjective.2 hT, hT⟩
  exact (hasFDerivAt_of_restrictScalars ℝ hA
    (f' := LinearMap.toContinuousLinearMap (complexDifferential hι (e.symm u) ∘ₗ T'.symm))
    (ContinuousLinearMap.ext fun v => congrArg (differentialAt ι (e.symm u))
      (T'.symm_apply_eq.2 (hB v).symm))).differentiableAt.differentiableWithinAt

/-- A space with the topology of the submanifold has such charts. -/
theorem exists_complex_charts {N : Type*} [TopologicalSpace N] (Ψ : N ≃ₜ M) :
    ∃ (_ : ChartedSpace (Fin d → ℂ) N) (_ : IsManifold 𝓘(ℂ, Fin d → ℂ) ω N),
      IsKahlerEmbedding (d := d) (ι ∘ Ψ) := by
  choose e he hp π hπ using exists_linear_chart hι
  let _ : ChartedSpace (Fin d → ℂ) N :=
    { atlas := {χ | ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ M,
        (∃ π : E →L[ℂ] (Fin d → ℂ), ∀ q ∈ e.source, e q = π (ι q)) ∧
          χ = Ψ.transOpenPartialHomeomorph e}
      chartAt x := Ψ.transOpenPartialHomeomorph (e (Ψ x))
      mem_chart_source x := hp (Ψ x)
      chart_mem_atlas x := ⟨_, he _, ⟨_, hπ _⟩, rfl⟩ }
  have hN : IsManifold 𝓘(ℂ, Fin d → ℂ) ω N := by
    refine isManifold_of_contDiffOn 𝓘(ℂ, Fin d → ℂ) ω N ?_
    rintro _ _ ⟨e₁, he₁, ⟨π₁, hπ₁⟩, rfl⟩ ⟨e₂, he₂, ⟨π₂, hπ₂⟩, rfl⟩
    have h := π₂.contDiff.comp_contDiffOn (contDiffOn_comp_symm hι he₁ hπ₁)
    refine (h.mono fun u hu => hu.1.1).congr fun u hu => ?_
    have h2 : e₁.symm u ∈ e₂.source := by simpa using hu.1.2
    exact (congrArg e₂ (Ψ.apply_symm_apply _)).trans (hπ₂ _ h2)
  have h1 : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Ψ := fun x => by
    have h := (contMDiffOn_symm_of_mem_maximalAtlas (he (Ψ x))).comp
      (contMDiffOn_chart (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) (x := x)) fun y hy =>
        (e (Ψ x)).map_source hy
    exact (h.congr fun y hy => ((e (Ψ x)).left_inv hy).symm).contMDiffAt
      (chart_source_mem_nhds _ x)
  have h2 : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Ψ.symm := fun q => by
    have h := (contMDiffOn_chart_symm (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) (x := Ψ.symm q)).comp
      (contMDiffOn_of_mem_maximalAtlas (he (Ψ (Ψ.symm q)))) fun y hy =>
        (e (Ψ (Ψ.symm q))).map_source hy
    refine (h.congr fun y hy => congrArg Ψ.symm ((e (Ψ (Ψ.symm q))).left_inv hy).symm).contMDiffAt
      ((e (Ψ (Ψ.symm q))).open_source.mem_nhds ?_)
    simpa using hp (Ψ (Ψ.symm q))
  let φ : N ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ M := ⟨Ψ.toEquiv, h1, h2⟩
  refine ⟨inferInstance, hN, hι.1.comp_diffeomorph φ, by
    rw [Ψ.surjective.range_comp]; exact hι.2.1, fun p v => ?_⟩
  have h3 := ((contDiffOn_comp_symm hι (he (Ψ p)) (hπ (Ψ p))).contDiffAt
    ((e (Ψ p)).open_target.mem_nhds ((e (Ψ p)).map_source (hp (Ψ p))))).differentiableAt (by simp)
  have h4 : differentialAt (d := d) (ι ∘ Ψ) p = (fderiv ℂ (ι ∘ (e (Ψ p)).symm)
      (e (Ψ p) (Ψ p))).restrictScalars ℝ := by
    have h5 : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) (ι ∘ Ψ) p :=
      ((hι.1.comp_diffeomorph φ).contMDiff p).mdifferentiableAt (by simp)
    rw [← h3.fderiv_restrictScalars ℝ, differentialAt, h5.mfderiv]
    simp only [mfld_simps, fderivWithin_univ]
    exact congrArg (fderiv ℝ · _) (funext fun u => congrArg ι (Ψ.apply_symm_apply _))
  rw [h4]
  simp

/-- **Kähler submanifolds are complex manifolds**: each is the image of one. -/
theorem exists_isKahlerEmbedding_complex :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (Fin d → ℂ) N)
      (_ : IsManifold 𝓘(ℂ, Fin d → ℂ) ω N) (κ : N → E),
      IsKahlerEmbedding (d := d) κ ∧ range κ = range ι := by
  obtain ⟨C, hC, h⟩ := exists_complex_charts hι (Homeomorph.refl M)
  exact ⟨M, inferInstance, C, hC, _, h, rfl⟩

end FurtherNotions.KahlerFloer
