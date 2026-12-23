/-
Sections along a holomorphic curve that move its critical values.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.NormalQuotients
import Canon.Lemmas.Manifold.VectorFieldThrough

/-!
# Sections that move the critical values

At each critical point of a holomorphic curve two vector fields, multiplied by a cut-off function on
the surface, complete the multiples of the given section to the tangent space.

## Main results

* `FarFloer.Taubes.IsTransverseFrame.contMDiff_sectionVariation`: the equation along sections that
  are vector fields near the critical points.
* `FarFloer.Taubes.IsTransverseFrame.exists_isCriticalFamily`: the sections.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {e η : v.Domain → ℝ × Space} {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {z₀ : v.Domain}

/-- The linearised equation vanishes at a critical point along a vector field. -/
theorem IsPullbackAt.linearisedEquation_eq_zero
    (hv : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) v.map z₀) (h : IsPullbackAt v η z₀)
    (h0 : curveDeriv v z₀ = 0) : linearisedEquation α J v η z₀ = 0 := by
  obtain ⟨c, V, hV, hη⟩ := h
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun y => (v.map y).2) z₀ (0 : ℂ →L[ℝ] Space) := by
    have h2 : v.projDeriv z₀ = 0 :=
      ContinuousLinearMap.ext fun a => congrArg (fun L : ℂ →L[ℝ] ℝ × Space => (L a).2) h0
    exact h2 ▸ (mdifferentiableAt_snd.comp z₀ hv).hasMFDerivAt
  obtain ⟨L, hL⟩ : ∃ L : Space →L[ℝ] Space, HasMFDerivAt (𝓡 3) 𝓘(ℝ, Space)
      (fun x => tangentCoordChange (𝓡 3) x (v.map z₀).2 x (V x)) (v.map z₀).2 L :=
    ⟨_, ((Bundle.contMDiffAt_totalSpace.1 (hV (v.map z₀).2)).2.mdifferentiableAt
      (by simp)).hasMFDerivAt⟩
  have h2 := hL.comp z₀ h1
  have h3 : alongDeriv v η z₀ = 0 := by
    have h4 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun _ => c) z₀ (0 : ℂ →L[ℝ] ℝ) :=
      hasMFDerivAt_const c z₀
    have h5 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space) _ z₀ _ := ⟨h4.1.prodMk h2.1, h4.2.prodMk h2.2⟩
    refine alongDeriv_eq ((h5.congr_of_eventuallyEq (hη.mono fun y hy => ?_)).congr_mfderiv ?_)
    · simp only [sectionInChart, hy]
      rfl
    · exact ContinuousLinearMap.ext fun a => Prod.ext rfl (map_zero L)
  refine ContinuousLinearMap.ext fun h => ?_
  rw [linearisedEquation_apply, h3, h0]
  simp

/-- The linearised equation along a section that is zero near a point vanishes there. -/
theorem linearisedEquation_eq_zero (h : ∀ᶠ z in 𝓝 z₀, η z = 0) :
    linearisedEquation α J v η z₀ = 0 := by
  have h1 : alongDeriv v η z₀ = 0 := alongDeriv_eq ((hasMFDerivAt_const (0 : ℝ × Space)
    z₀).congr_of_eventuallyEq (h.mono fun y hy => by
      simp only [sectionInChart, hy]
      exact Prod.ext rfl (map_zero _)))
  refine ContinuousLinearMap.ext fun a => ?_
  rw [linearisedEquation_apply, h1, h.self_of_nhds]
  simp

/-- Two vectors complete the complex multiples of a vector to the tangent space. -/
theorem exists_forall_eq_complexLine_add (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (x : M) {e : ℝ × Space} (he : e ≠ 0) : ∃ w : Fin 2 → ℝ × Space, ∀ u, ∃ (c : ℂ) (a : Fin 2 → ℝ),
      u = complexLine α J x e c + ∑ j, a j • w j := by
  have h1 : Function.Injective (complexLine α J x e) := by
    refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    have h2 := quotientMap_complexLine hα hJ x e e c
    rwa [hc, map_zero, quotientMap_self hα hJ x he, mul_one, eq_comm] at h2
  obtain ⟨K, hK⟩ := (complexLine α J x e).toLinearMap.range.exists_isCompl
  have h2 := Submodule.finrank_add_eq_of_isCompl hK
  rw [LinearMap.finrank_range_of_inj h1, finrank_real_complex, Module.finrank_prod,
    Module.finrank_self, finrank_euclideanSpace_fin] at h2
  let b := Module.finBasisOfFinrankEq ℝ K (show Module.finrank ℝ K = 2 by omega)
  refine ⟨fun j => b j, fun u => ?_⟩
  obtain ⟨⟨_, c, rfl⟩, k, rfl⟩ := Submodule.mem_sup'.1 (hK.sup_eq_top ▸ Submodule.mem_top (x := u))
  exact ⟨c, b.repr k, congrArg _ ((congrArg K.subtype (b.sum_repr k)).symm.trans
    (map_sum K.subtype _ _))⟩

/-- The section has no zeros. -/
theorem IsTransverseFrame.ne_zero (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hv : IsTransverseFrame α J v σ l e X T A) (hz₀ : z₀ ∈ v.interior) : e z₀ ≠ 0 := by
  have := hv.isCurve.2.1
  obtain ⟨t, -, ht, hti, ht0⟩ := hv.exists_quotientFunction hα hJ hv.isSmoothAlong
  refine fun h0 => one_ne_zero (α := ℂ) ?_
  have := Parametrisation.neBot_nhdsNE z₀
  have h1 := (ht.continuousOn.continuousAt (isOpen_punctured.mem_nhds hz₀)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {z₀}ᶜ))
  rw [ht0 z₀ hz₀ h0] at h1
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
  filter_upwards [eventually_mem_immersedPart_of_mem (J := ⟨J, hJ⟩) hα hv.isCurve hz₀] with z hz
  rw [hti z hz, normalQuotient, ← quotientMap_apply, quotientMap_self hα hJ _
    (hv.normalPart_ne_zero z hz)]

theorem normalQuotient_zero {z : v.Domain} : normalQuotient α J v e z 0 = 0 := by
  rw [normalQuotient, map_zero, ← quotientMap_apply, map_zero]

/-- The change of the equation under a section with compact support, and equal to vector fields near
the critical points, is smooth. -/
theorem IsTransverseFrame.contMDiff_sectionVariation (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hv : IsTransverseFrame α J v σ l e X T A)
    (hη : IsSmoothAlong v η v.interior) (hη1 : tsupport η ⊆ v.interior)
    (hη2 : ∀ z ∈ v.interior \ immersedPart v, IsPullbackAt v η z) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (sectionVariation α J v e X η) := by
  have := hv.isCurve.2.1
  have := hv.isCurve.2.2.2.1
  have hvs := hv.isCurve.2.2.2.2.1
  obtain ⟨t, -, ht, hti, ht0⟩ := hv.exists_quotientFunction hα hJ (hη.linearisedEquation hα hJ hvs
    hv.isCurve.2.2.2.2.2.1 hv.isSurfaceField.contDiffOn)
  intro z
  by_cases hz : z ∈ v.interior
  · refine (ht.contMDiffAt (isOpen_punctured.mem_nhds hz)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_punctured.mem_nhds hz] with y hy
    by_cases hyi : y ∈ immersedPart v
    · exact (hti y hyi).symm
    · have h1 : curveDeriv v y = 0 := by_contra fun h0 => hyi ⟨hy,
        injective_curveDeriv (J := ⟨J, hJ⟩) hα (hv.isCurve.2.2.2.2.2.1 y hy) h0⟩
      have h2 := (hη2 y ⟨hy, hyi⟩).linearisedEquation_eq_zero (α := α) (J := J)
        ((hvs.contMDiffAt (isOpen_punctured.mem_nhds hy)).mdifferentiableAt (by simp)) h1
      rw [ht0 y hy (by rw [h2, zero_apply]), sectionVariation, h2, zero_apply, normalQuotient_zero]
  · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_eventually_nhds.2
      (notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hη1 h))] with y hy
    rw [sectionVariation, linearisedEquation_eq_zero hy, zero_apply, normalQuotient_zero]

/-- **Sections that move the critical values.** -/
theorem IsTransverseFrame.exists_isCriticalFamily [CompactSpace M] [T2Space M]
    {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hv : IsTransverseFrame α J.1 v σ l e X T A) :
    ∃ τ : Fin (2 * (v.interior \ immersedPart v).ncard) → v.Domain → ℝ × Space,
      IsCriticalFamily α J.1 v e X τ := by
  classical
  have := hv.isCurve.2.1
  have := hv.isCurve.2.2.2.1
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
  set Z := v.interior \ immersedPart v
  have hZ : Z.Finite := finite_diff_immersedPart hα hn hv.isCurve
  have : Fintype Z := hZ.fintype
  have hvs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun z => (v.map z).2) v.interior :=
    contMDiff_snd.comp_contMDiffOn hv.isCurve.2.2.2.2.1
  -- a cut-off function at each critical point
  have hχ (z₀ : Z) : ∃ χ : SmoothBumpFunction 𝓘(ℝ, ℂ) (z₀ : v.Domain),
      tsupport χ ⊆ v.interior ∩ (Z \ {(z₀ : v.Domain)})ᶜ := by
    have h := (isOpen_punctured.inter (hZ.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds
      (show (z₀ : v.Domain) ∈ v.interior ∩ (Z \ {(z₀ : v.Domain)})ᶜ from ⟨z₀.2.1, by simp⟩)
    obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℂ))
      (z₀ : v.Domain)).mem_iff.1 h
    exact ⟨f, hf⟩
  choose χ hχ using hχ
  have he (z₀ : Z) : e z₀ ≠ 0 := hv.ne_zero hα J.2 z₀.2.1
  choose w hw using fun z₀ : Z =>
    exists_forall_eq_complexLine_add hα J.2 (v.map (z₀ : v.Domain)).2 (he z₀)
  choose V hV hVw using fun q : Z × Fin 2 =>
    Manifold.exists_contMDiff_vectorField_apply_eq (I := 𝓡 3) (v.map (q.1 : v.Domain)).2
      (w q.1 q.2).2
  let η (q : Z × Fin 2) (z : v.Domain) : ℝ × Space := ((w q.1 q.2).1, V q (v.map z).2)
  let φ : Fin (2 * Z.ncard) ≃ Z × Fin 2 := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq])).symm
  have hχ0 {z₀ : Z} {z : v.Domain} (hz : z ∈ Z) (h : z ≠ z₀) : ∀ᶠ y in 𝓝 z, χ z₀ y = 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun h1 => (hχ z₀ h1).2 ⟨hz, h⟩
  have hηs (q : Z × Fin 2) : IsSmoothAlong v (η q) v.interior :=
    ⟨contMDiffOn_const, (hV q).comp_contMDiffOn hvs⟩
  have hτs (i) : IsSmoothAlong v (fun z => χ (φ i).1 z • η (φ i) z) v.interior :=
    (hηs _).smul isOpen_punctured (χ (φ i).1).contMDiff.contMDiffOn
  have hτt (i) : tsupport (fun z => χ (φ i).1 z • η (φ i) z) ⊆ v.interior :=
    (tsupport_smul_subset_left _ _).trans fun z hz => (hχ _ hz).1
  have hτp (i) (z₀ : v.Domain) (hz₀ : z₀ ∈ Z) :
      IsPullbackAt v (fun z => χ (φ i).1 z • η (φ i) z) z₀ := by
    obtain h | h := eq_or_ne z₀ (φ i).1
    · refine ⟨(w (φ i).1 (φ i).2).1, V (φ i), hV _, ?_⟩
      rw [h]
      filter_upwards [(χ (φ i).1).eventuallyEq_one] with z hz
      exact (congrArg (· • η (φ i) z) hz).trans (one_smul ℝ _)
    · exact ⟨0, fun _ => 0, fun x => Manifold.contMDiffAt_zero_along contMDiffAt_id,
        (hχ0 hz₀ h).mono fun y hy => (congrArg (· • η (φ i) y) hy).trans (zero_smul ℝ _)⟩
  refine ⟨fun i z => χ (φ i).1 z • η (φ i) z, hτs, hτt, hτp,
    fun i => hv.contMDiff_sectionVariation hα J.2 (hτs i) (hτt i) (hτp i), fun ζ => ?_⟩
  choose c a ha using fun z₀ : Z => hw z₀ (ζ z₀)
  refine ⟨fun i => a (φ i).1 (φ i).2, fun z => if h : z ∈ Z then c ⟨z, h⟩ else 0, fun z hz => ?_⟩
  have h1 : frameSection α J.1 v e (fun z => if h : z ∈ Z then c ⟨z, h⟩ else 0) () z =
      complexLine α J.1 (v.map z).2 (e z) (c ⟨z, hz⟩) :=
    congrArg (complexLine α J.1 (v.map z).2 (e z)) (dif_pos hz)
  rw [h1, φ.sum_comp (fun q => a q.1 q.2 • χ q.1 z • η q z), Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem ⟨z, hz⟩ (Finset.mem_univ _) fun z₀ _ h => ?_]
  · refine (ha ⟨z, hz⟩).trans (congrArg _ (Finset.sum_congr rfl fun j _ => congrArg _ ?_))
    have h2 : η (⟨z, hz⟩, j) z = w ⟨z, hz⟩ j := Prod.ext rfl (hVw (⟨z, hz⟩, j))
    exact ((congrArg (· • η (⟨z, hz⟩, j) z) (χ ⟨z, hz⟩).eq_one).trans (one_smul ℝ _)).trans h2
      |>.symm
  · have h2 : χ z₀ z = 0 := (hχ0 hz fun h3 => h (Subtype.ext h3.symm)).self_of_nhds
    exact Finset.sum_eq_zero fun j _ => by rw [h2, zero_smul, smul_zero]

end FarFloer.Taubes
