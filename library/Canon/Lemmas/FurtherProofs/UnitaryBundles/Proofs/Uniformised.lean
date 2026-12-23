/-
Every compact Riemann surface of genus at least two is uniformised by a marked Fuchsian group.
-/
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Genus
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Proofs.FuchsianLift
import Canon.Lemmas.FurtherProofs.UnitaryBundles.SmoothCoverings
import Canon.Lemmas.Surface.SmoothClassification
import Canon.Lemmas.Teichmuller.ShearHolonomy

/-!
# Uniformisation by marked Fuchsian groups

A compact Riemann surface of genus at least two is diffeomorphic to the quotient of the upper
half-plane by the group of a point of Teichmüller space.  A homeomorphism of the half-plane makes
the quotient map holomorphic and conjugates the group to another Fuchsian group, which is the image
of the mirror image of a point of Teichmüller space.

## Main results

* `UnitaryBundles.exists_diffeomorph_riemannSurface`
* `UnitaryBundles.exists_smoothQuotient`
* `UnitaryBundles.exists_isUniformisation`
-/

open Complex Filter FurtherTheory.Faithful FlatConnection FockGoncharov Function
open LowDimensionalTopology.TwistedHodge Kleinian.Uniformisation LaszloLoops Module QuantumRep.SUn
open FurtherProofs.LaszloSection Set StableMappingClass.Moduli Topology
open UpperHalfPlane hiding I
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace UnitaryBundles

variable {g : ℕ}

/-- **Closed Riemann surfaces of one genus are diffeomorphic**, with the sense of rotation. -/
theorem exists_diffeomorph_riemannSurface {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (hX : Surface.IsOfType X g 0 0) (hY : Surface.IsOfType Y g 0 0) :
    ∃ e : X ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y, ∀ x,
      0 < (fderiv ℝ (chartAt ℂ (e x) ∘ e ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)).det := by
  obtain ⟨oX, hoX⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation X
  obtain ⟨oY, hoY⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation Y
  have hmX : ∀ x : X, chartAt ℂ x x ∈ planeCoords.source := fun _ => mem_univ _
  have hmY : ∀ y : Y, chartAt ℂ y y ∈ planeCoords.source := fun _ => mem_univ _
  have := Manifold.ModelChange.isManifold 𝓘(ℝ, ℂ) (𝓡 2) contMDiffOn_planeCoords.1
    contMDiffOn_planeCoords.2 X hmX
  have := Manifold.ModelChange.isManifold 𝓘(ℝ, ℂ) (𝓡 2) contMDiffOn_planeCoords.1
    contMDiffOn_planeCoords.2 Y hmY
  let Φ := Manifold.ModelChange.diffeomorph 𝓘(ℝ, ℂ) (𝓡 2) contMDiffOn_planeCoords.1
    contMDiffOn_planeCoords.2 X hmX
  let Ψ := Manifold.ModelChange.diffeomorph 𝓘(ℝ, ℂ) (𝓡 2) contMDiffOn_planeCoords.1
    contMDiffOn_planeCoords.2 Y hmY
  obtain ⟨o, ho, -⟩ :=
    Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp) oX Φ
  obtain ⟨o', ho', -⟩ :=
    Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp) oY Ψ
  obtain ⟨e, he⟩ := Surface.exists_diffeomorph_of_isOfType o o'
    (hX.of_homeomorph Φ.toHomeomorph.symm) (hY.of_homeomorph Ψ.toHomeomorph.symm)
  obtain ⟨f, hf⟩ : ∃ f : X ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y, oX.Preserves oY f :=
    ⟨_, (ho.diffeomorph_trans he).diffeomorph_trans ho'.diffeomorph_symm⟩
  refine ⟨f, fun x => ?_⟩
  obtain ⟨A, hA, hAo⟩ := hf x
  let b := Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)
  let A' : ℂ ≃ₗ[ℝ] ℂ := A
  have h1 : (b.map A').orientation = b.orientation := by
    rw [show finCongr A.finrank_eq = Equiv.refl (Fin (finrank ℝ ℂ)) from
      Equiv.ext fun _ => Fin.ext rfl, hoX, hoY] at hAo
    refine (Basis.orientation_map b A').trans (Eq.trans ?_ hAo)
    exact (DFunLike.congr_fun (_root_.Orientation.reindex_refl (R := ℝ) (ι := Fin (finrank ℝ ℂ))
      (M := ℂ)) _).symm
  have h2 : 0 < LinearMap.det (A' : ℂ →ₗ[ℝ] ℂ) :=
    (Basis.orientation_comp_linearEquiv_eq_iff_det_pos b A').1 h1
  have h3 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x =
      fderiv ℝ (chartAt ℂ (f x) ∘ f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
    rw [(f.contMDiff.mdifferentiable (by simp) x).mfderiv]
    simp only [writtenInExtChartAt, extChartAt, mfld_simps, fderivWithin_univ]
    rfl
  exact (congrArg (fun L : ℂ →ₗ[ℝ] ℂ => 0 < LinearMap.det L)
    (LinearMap.ext fun v => (DFunLike.congr_fun h3 v).symm.trans (hA v).symm)).mpr h2

/-- **A closed Riemann surface of genus at least two as a smooth quotient** of the half-plane by a
Fuchsian group. -/
theorem exists_smoothQuotient (hg : 2 ≤ g) {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y] (hY : Surface.IsOfType Y g 0 0) :
    ∃ (j : RelatorGroup g →* SL(2, ℝ)) (p : ℂ → Y), IsProperCocompact j ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p {z | 0 < z.im} ∧
      (∀ z : ℂ, 0 < z.im → 0 < (fderiv ℝ (chartAt ℂ (p z) ∘ p) z).det) ∧
      (∀ z : ℍ, ∃ U ∈ 𝓝 (z : ℂ), InjOn p U) ∧ (∀ y, ∃ z : ℍ, p z = y) ∧
      ∀ z w : ℍ, p z = p w ↔ ∃ γ, j γ • z = w := by
  obtain ⟨ι, hι⟩ := exists_isTeichmullerPoint hg
  obtain ⟨X, _, _, P, _, _, _, hP⟩ := exists_isUniformisation_mirrorMarking hg hι
  obtain ⟨g', hX, _, hr⟩ := exists_isOfType_and_finrank_H1 X
  obtain rfl : g' = g := by
    rw [finrank_H1_eq_two_mul_finrank (X := X) fun _ hσ h ↦ (exists_dbar_eq_iff hσ).2 h,
      finrank_holomorphicOneForms_eq hg hι hP] at hr
    omega
  obtain ⟨e, he⟩ := exists_diffeomorph_riemannSurface hX hY
  refine ⟨mirrorHom (inflate ι), e ∘ P, isProperCocompact_mirrorHom hg hι, ?_, fun z hz => ?_,
    fun z => ?_, fun y => ?_, fun z w => e.injective.eq_iff.trans (apply_eq_iff hg hι hP z w)⟩
  · refine e.contMDiff.comp_contMDiffOn fun z hz => ?_
    have h := contMDiffWithinAt_iff.1 (contMDiffOn_omega_of_mdifferentiableOn
      (isOpen_lt continuous_const Complex.continuous_im) (fun w hw =>
        (hP.mdifferentiableAt ⟨w, hw⟩).mdifferentiableWithinAt) z hz)
    exact contMDiffWithinAt_iff.2 ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩
  · obtain ⟨c, hc, h0, -, hcP⟩ := hP.exists_coordinate ⟨z, hz⟩
    have h1 : c.symm 0 = P z := by rw [hcP, add_zero]
    obtain ⟨h2, h3⟩ : DifferentiableAt ℂ (chartAt ℂ (P z) ∘ P) z ∧
        deriv (chartAt ℂ (P z) ∘ P) z ≠ 0 := by
      have h2 := differentiableAt_coordChange hc (IsManifold.chart_mem_maximalAtlas (P z))
        (h1 ▸ c.map_target h0) (mem_chart_source ℂ (P z))
      rw [← h1, c.right_inv h0, h1, show chartAt ℂ (P z) ∘ c.symm =
        fun s => (chartAt ℂ (P z) ∘ P) (z + s) from funext fun s => congrArg _ (hcP s),
        deriv_comp_const_add, add_zero] at h2
      refine ⟨?_, h2.2⟩
      have h3 := DifferentiableAt.comp z (f := fun w => w - z) (by simpa using h2.1)
        (differentiableAt_id.sub_const _)
      simpa [Function.comp_def] using h3
    have h4 := he (P z)
    rw [det_fderiv, sub_pos] at h4
    have h5 : DifferentiableAt ℝ (chartAt ℂ (e (P z)) ∘ e ∘ (chartAt ℂ (P z)).symm)
        (chartAt ℂ (P z) (P z)) := by
      by_contra h
      simp [wirtinger, wirtingerBar, fderiv_zero_of_not_differentiableAt h] at h4
    obtain ⟨h6, h7⟩ := wirtinger_comp_right h5 h2
    have h8 : chartAt ℂ ((e ∘ P) z) ∘ (e ∘ P) =ᶠ[𝓝 z]
        (chartAt ℂ (e (P z)) ∘ e ∘ (chartAt ℂ (P z)).symm) ∘ (chartAt ℂ (P z) ∘ P) := by
      filter_upwards [(hP.mdifferentiableAt ⟨z, hz⟩).continuousAt
        ((chartAt ℂ (P z)).open_source.mem_nhds (mem_chart_source ℂ (P z)))] with w hw
      simp [(chartAt ℂ (P z)).left_inv hw]
    rw [det_fderiv, (wirtinger_congr h8).1, (wirtinger_congr h8).2, h6, h7, map_mul, map_mul,
      normSq_conj, sub_pos]
    exact mul_lt_mul_of_pos_right h4 (normSq_pos.2 h3)
  · exact (hP.injOn z).imp fun U hU => ⟨hU.1, e.injective.injOn.comp hU.2 (mapsTo_univ _ _)⟩
  · exact (hP.surjective (e.symm y)).imp fun z hz => by simp [hz]

/-- **Every compact Riemann surface of genus at least two is uniformised by the mirror image of a
point of Teichmüller space.** -/
theorem exists_isUniformisation (hg : 2 ≤ g) {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y] (hY : Surface.IsOfType Y g 0 0) :
    ∃ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (P : ℂ → Y), IsTeichmullerPoint h ∧
      IsUniformisation (mirrorMarking h) P := by
  obtain ⟨j, p, hj, hs, hpos, hinj, hsurj, hp⟩ := exists_smoothQuotient hg hY
  obtain ⟨K, hK, hKU, hcov⟩ := hj.2
  have hM (γ : RelatorGroup g) (u : ℍ) : p ↑(j γ • u) = p u := ((hp u _).2 ⟨γ, rfl⟩).symm
  obtain ⟨Φ, hΦ, hN⟩ := exists_homeomorph_holomorphic hs hpos (K := (↑) ⁻¹' K)
    (isOpenEmbedding_coe.isInducing.isCompact_preimage' hK (range_coe ▸ hKU)) fun z => by
      obtain ⟨γ, h⟩ := hcov z z.im_pos
      exact ⟨j γ, hM γ, by rwa [mem_preimage, ← moebius_coe]⟩
  choose N hN using fun γ => hN (j γ) (hM γ)
  -- the group of the holomorphic map
  let σ : RelatorGroup g →* PSL(2, ℝ) := MonoidHom.mk' (fun γ => (N γ : PSL(2, ℝ))) fun a b => by
    rw [← QuotientGroup.mk_mul]
    refine Teichmuller.sl2_mk_eq_mk_of_forall_smul_eq fun u => ?_
    rw [mul_smul, hN, hN, hN, Φ.symm_apply_apply, map_mul, mul_smul]
  have hσ (M : SL(2, ℝ)) (γ) (h : σ γ = M) (u : ℍ) : M • u = Φ (j γ • Φ.symm u) := by
    rw [← hN, FurtherTheory.Faithful.Marking.smul_eq_of_mk_eq h]
  have hfree (γ) (z : ℍ) (h : j γ • z = z) : γ = 1 :=
    eq_one_of_moebius_eq_self hj (fun _ => isOfFinOrder_relatorGroup hg) z.im_pos
      ((moebius_coe _ z).trans (congrArg _ h))
  have hfib (z w : ℍ) : p (Φ.symm z) = p (Φ.symm w) ↔
      ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) ∈ σ.range ∧ M • z = w := by
    refine (hp _ _).trans ⟨fun ⟨γ, h⟩ => ⟨N γ, ⟨γ, rfl⟩, ?_⟩, ?_⟩
    · rw [hN, h, Φ.apply_symm_apply]
    · rintro ⟨M, ⟨γ, h⟩, rfl⟩
      exact ⟨γ, by rw [hσ M γ h, Φ.symm_apply_apply]⟩
  have hloc (z : ℍ) : ∃ V ∈ 𝓝 z, InjOn (fun u : ℍ => p (Φ.symm u)) V := by
    obtain ⟨V, hV, h⟩ := hinj (Φ.symm z)
    exact ⟨_, (continuous_coe.comp Φ.symm.continuous).continuousAt.preimage_mem_nhds hV,
      fun u hu v hv e => Φ.symm.injective (UpperHalfPlane.ext (h hu hv e))⟩
  have hσ' : IsDiscreteFaithful σ := by
    refine ⟨(injective_iff_map_eq_one σ).2 fun γ hγ => hfree γ UpperHalfPlane.I ?_, ?_⟩
    · have h := hσ 1 γ hγ (Φ UpperHalfPlane.I)
      rw [one_smul, Φ.symm_apply_apply] at h
      exact (Φ.injective h).symm
    · obtain ⟨V, hV, hVi⟩ := hloc UpperHalfPlane.I
      refine FurtherTheory.Faithful.Marking.discreteTopology_of_nhds _
        (U := (QuotientGroup.mk : SL(2, ℝ) → _) '' {N | N • UpperHalfPlane.I ∈ interior V}) ?_ ?_ ?_
      · exact QuotientGroup.isOpenMap_coe _ (isOpen_interior.preimage (by fun_prop))
      · exact ⟨1, by simpa using mem_interior_iff_mem_nhds.2 hV, rfl⟩
      · rintro _ ⟨γ, rfl⟩ ⟨M, hM, hMγ⟩
        have h := hVi (interior_subset hM) (mem_of_mem_nhds hV)
          ((hfib _ _).2 ⟨M, ⟨γ, hMγ.symm⟩, rfl⟩).symm
        rw [hσ M γ hMγ.symm, ← Φ.eq_symm_apply] at h
        rw [hfree γ _ h, map_one]
  obtain ⟨h, hh, hr⟩ := exists_range_mirrorMarking hg hσ'
  refine ⟨h, _, hh, ⟨hΦ, fun z => ?_, fun y => ?_, fun z w => ?_⟩⟩
  · obtain ⟨V, hV, hVi⟩ := hloc z
    refine ⟨_, isOpenEmbedding_coe.image_mem_nhds.2 hV, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    simp only [ofComplex_apply] at huv
    exact congrArg _ (hVi hu hv huv)
  · obtain ⟨z, hz⟩ := hsurj y
    exact ⟨Φ z, by simp [hz]⟩
  · simp only [ofComplex_apply]
    rw [hfib, ← hr]
    constructor
    · rintro ⟨M, ⟨_, ⟨y, rfl⟩, hy⟩, rfl⟩
      exact ⟨y, FurtherTheory.Faithful.Marking.smul_eq_of_mk_eq hy z⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, ⟨_, ⟨y, rfl⟩, rfl⟩, rfl⟩

end UnitaryBundles
