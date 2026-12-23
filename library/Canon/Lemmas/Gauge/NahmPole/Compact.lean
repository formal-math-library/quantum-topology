/-
Compactness of cut-off readings of the weighted space of the Nahm pole.
-/
import Canon.Lemmas.Analysis.NahmPole.Rellich
import Canon.Lemmas.Gauge.NahmPole.Complete

/-!
# Compact readings of the weighted space

An element of `y^λ H¹₀` is recorded in a chart by `u = y^{-λ} (a, ϕ)` and `y ∂u`, both square
integrable.  So for a cut-off `χ` with compact support the reading `χ y u` depends compactly on
the element: it gains a power of `y` at the boundary and a derivative away from it.

## Main results

* `KapustinWitten.EdgeSobolev.exists_chartJet`: the jets in a chart as a bounded map.
* `KapustinWitten.EdgeSobolev.exists_isCompactOperator_reading`: the compactness.
-/

open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {𝒰 : Atlas P o} {lam : ℝ}

/-- The jets of an element in one chart, as a bounded linear map. -/
theorem EdgeSobolev.exists_chartJet (c : Fin 𝒰.size) :
    ∃ R : EdgeSobolev 𝒰 lam →L[ℝ] Lp (OneJet 𝔸 × OneJet 𝔸) 2 (volume.restrict (𝒰.region c)),
      ∀ f, ⇑(R f) = f.rep c :=
  ⟨(ContinuousLinearMap.proj c).comp (edgeSobolevSubmodule 𝒰 lam).subtypeL, fun _ => rfl⟩

omit [CompleteSpace 𝔸] in
/-- **The weak derivatives of `u = y^{-λ} a` are `y⁻¹` times its edge derivatives.** -/
theorem Atlas.IsWeightedForm.integral_fderiv_smul {j : Fin 𝒰.size → Coord → OneJet 𝔸}
    (h : 𝒰.IsWeightedForm lam j) (c : Fin 𝒰.size)
    (hj : MemLp (j c) 2 (volume.restrict (𝒰.region c))) (μ ν : Fin 4) {f : Coord → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfs : HasCompactSupport f) (hfU : tsupport f ⊆ 𝒰.region c) :
    ∫ z in 𝒰.region c, fderiv ℝ f z (Pi.single μ 1) • (j c z).1 ν =
      -∫ z in 𝒰.region c, f z • (z 3)⁻¹ • (j c z).2 μ ν := by
  have hpos : ∀ z ∈ tsupport f, 0 < z 3 := fun z hz => (hfU hz).2
  set g : Coord → ℝ := fun z => f z * z 3 ^ (-lam) with hg_def
  have hgs : HasCompactSupport g := hfs.mul_right
  have hgU : tsupport g ⊆ 𝒰.region c := tsupport_mul_subset_left.trans hfU
  have hg : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport f
    · exact hf.contDiffAt.mul ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.rpow_const_of_ne
        (hpos z hz).ne')
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
      simp [hg_def, hy]
  have key := h.2.1 c g hg hgs hgU μ ν
  set δ : ℝ := if μ = 3 then lam else 0
  have e1 : ∫ z in 𝒰.region c, fderiv ℝ g z (Pi.single μ 1) • (unweight lam (z 3) (j c z)).1 ν =
      ∫ z in 𝒰.region c, (fderiv ℝ f z (Pi.single μ 1) • (j c z).1 ν -
        (f z * (z 3)⁻¹ * δ) • (j c z).1 ν) := by
    refine setIntegral_congr_fun (𝒰.isOpen_region c).measurableSet fun z hz => ?_
    have hz3 : (0 : ℝ) < z 3 := hz.2
    have hd := (hf.differentiable (by simp) z).hasFDerivAt.mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).hasFDerivAt.rpow_const
        (x := z) (p := -lam) (Or.inl (show z 3 ≠ 0 from hz3.ne')))
    rw [show fderiv ℝ g z = _ from hd.fderiv]
    simp only [unweight, Pi.smul_apply, smul_smul, ← sub_smul]
    congr 1
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply]
    have q1 : z 3 ^ (-lam) * z 3 ^ lam = 1 := by
      rw [← Real.rpow_add hz3, neg_add_cancel, Real.rpow_zero]
    have q2 : z 3 ^ (-lam - 1) * z 3 ^ lam = (z 3)⁻¹ := by
      rw [← Real.rpow_add hz3, ← Real.rpow_neg_one]
      congr 1
      ring
    by_cases hμ : μ = 3
    · subst hμ
      simp only [δ, if_pos rfl, Pi.single_eq_same]
      linear_combination (fderiv ℝ f z (Pi.single 3 1)) * q1 - f z * lam * q2
    · simp only [δ, if_neg hμ, Pi.single_eq_of_ne' hμ]
      linear_combination (fderiv ℝ f z (Pi.single μ 1)) * q1
  have e2 : ∫ z in 𝒰.region c, g z • (unweight lam (z 3) (j c z)).2 μ ν =
      ∫ z in 𝒰.region c, (f z • (z 3)⁻¹ • (j c z).2 μ ν +
        (f z * (z 3)⁻¹ * δ) • (j c z).1 ν) := by
    refine setIntegral_congr_fun (𝒰.isOpen_region c).measurableSet fun z hz => ?_
    have hz3 : (0 : ℝ) < z 3 := hz.2
    have q : z 3 ^ (-lam) * z 3 ^ (lam - 1) = (z 3)⁻¹ := by
      rw [← Real.rpow_add hz3, ← Real.rpow_neg_one]
      congr 1
      ring
    simp only [unweight, hg_def, smul_add, smul_smul, δ]
    simp only [mul_assoc]
    simp only [← mul_assoc (z 3 ^ (-lam)), q]
  let L₁ : OneJet 𝔸 →L[ℝ] 𝔸 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => 𝔸) ν).comp
    (ContinuousLinearMap.fst ℝ (Fin 4 → 𝔸) (Fin 4 → Fin 4 → 𝔸))
  let L₂ : OneJet 𝔸 →L[ℝ] 𝔸 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => 𝔸) ν).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → 𝔸) μ).comp
      (ContinuousLinearMap.snd ℝ (Fin 4 → 𝔸) (Fin 4 → Fin 4 → 𝔸)))
  have i1 : IntegrableOn (fun z => fderiv ℝ f z (Pi.single μ 1) • (j c z).1 ν) (𝒰.region c) :=
    memLp_one_iff_integrable.1 ((L₁.comp_memLp' hj).smul (p := 2)
      (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hfs.fderiv_apply ℝ _)))
  have hy : MemLp (fun z => f z * (z 3)⁻¹) 2 (volume.restrict (𝒰.region c)) := by
    simpa [Real.rpow_neg_one] using
      memLp_mul_rpow hf.continuous hfs (fun z hz => hpos z hz) (-1) (𝒰.region c)
  have i2 : IntegrableOn (fun z => (f z * (z 3)⁻¹ * δ) • (j c z).1 ν) (𝒰.region c) :=
    memLp_one_iff_integrable.1 ((L₁.comp_memLp' hj).smul (p := 2) (hy.mul_const δ))
  have i3 : IntegrableOn (fun z => f z • (z 3)⁻¹ • (j c z).2 μ ν) (𝒰.region c) := by
    refine (memLp_one_iff_integrable.1 ((L₂.comp_memLp' hj).smul (p := 2) hy)).congr
      (ae_of_all _ fun z => ?_)
    simp [L₂, smul_smul]
  rw [e1, e2, integral_sub i1 i2, integral_add i3 i2, neg_add, sub_eq_add_neg] at key
  exact add_right_cancel key

/-- **Compact readings.**  For a smooth `χ` with compact support that meets `y > 0` only in the
region of a chart, `f ↦ χ y u` is compact into `L²`, read by any linear map into an inner product
space. -/
theorem EdgeSobolev.exists_isCompactOperator_reading (c : Fin 𝒰.size) {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (L : (Fin 4 → 𝔸) × (Fin 4 → 𝔸) →L[ℝ] F) {χ : Coord → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : HasCompactSupport χ) (hχU : tsupport χ ∩ {z | 0 < z 3} ⊆ 𝒰.region c) :
    ∃ T : EdgeSobolev 𝒰 lam →L[ℝ] Lp F 2 (volume : Measure Coord), IsCompactOperator T ∧
      ∀ f, T f =ᵐ[volume] (𝒰.region c).indicator
        fun z => (χ z * z 3) • L ((f.rep c z).1.1, (f.rep c z).2.1) := by
  set ν₀ := volume.restrict (𝒰.region c)
  obtain ⟨R, hR⟩ : ∃ R : EdgeSobolev 𝒰 lam →L[ℝ] Lp (OneJet 𝔸 × OneJet 𝔸) 2 ν₀,
      ∀ f, ⇑(R f) = f.rep c := EdgeSobolev.exists_chartJet c
  let Pu : OneJet 𝔸 × OneJet 𝔸 →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸) :=
    (ContinuousLinearMap.fst ℝ _ _).prodMap (ContinuousLinearMap.fst ℝ _ _)
  let Pw : Fin 4 → OneJet 𝔸 × OneJet 𝔸 →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸) := fun μ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → 𝔸) μ).comp
      (ContinuousLinearMap.snd ℝ _ _)).prodMap
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → 𝔸) μ).comp
      (ContinuousLinearMap.snd ℝ _ _))
  let U' := ((L.comp Pu).compLpL 2 ν₀).comp R
  let W' := fun μ => ((L.comp (Pw μ)).compLpL 2 ν₀).comp R
  have hu : ∀ f, U' f =ᵐ[ν₀] fun z => L (Pu (f.rep c z)) := fun f => by
    filter_upwards [(L.comp Pu).coeFn_compLpL (R f)] with z hz
    rw [ContinuousLinearMap.comp_apply, hz, hR]
    rfl
  have hw : ∀ μ f, W' μ f =ᵐ[ν₀] fun z => L (Pw μ (f.rep c z)) := fun μ f => by
    filter_upwards [(L.comp (Pw μ)).coeFn_compLpL (R f)] with z hz
    rw [ContinuousLinearMap.comp_apply, hz, hR]
    rfl
  have hweak : ∀ f μ, ∀ φ : Coord → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ 𝒰.region c →
      ∫ z in 𝒰.region c, fderiv ℝ φ z (Pi.basisFun ℝ (Fin 4) μ) • U' f z =
        -∫ z in 𝒰.region c, φ z • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) z)⁻¹ •
          W' μ f z := by
    intro f μ φ hφ hφs hφU
    have hmem : MemLp (f.rep c) 2 ν₀ := hR f ▸ Lp.memLp (R f)
    have hd : MemLp (fun z => fderiv ℝ φ z (Pi.single μ 1)) 2 ν₀ :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hφs.fderiv_apply ℝ _)
    have hy : MemLp (fun z => φ z * z 3 ^ (-1 : ℝ)) 2 ν₀ :=
      memLp_mul_rpow hφ.continuous hφs (fun z hz => (hφU hz).2) (-1) _
    set A : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸) :=
      fun z => fderiv ℝ φ z (Pi.single μ 1) • Pu (f.rep c z)
    set B : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸) :=
      fun z => φ z • (z 3)⁻¹ • Pw μ (f.rep c z)
    have hA : Integrable A ν₀ :=
      memLp_one_iff_integrable.1 ((Pu.comp_memLp' hmem).smul (p := 2) hd)
    have hB : Integrable B ν₀ :=
      (memLp_one_iff_integrable.1 (((Pw μ).comp_memLp' hmem).smul (p := 2) hy)).congr
        (ae_of_all _ fun z => by simp [B, smul_smul, Real.rpow_neg_one])
    have hmain : ∫ z, A z ∂ν₀ = -∫ z, B z ∂ν₀ := by
      refine Prod.ext (funext fun ν => ?_) (funext fun ν => ?_)
      · let p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸) →L[ℝ] 𝔸 :=
          (ContinuousLinearMap.proj ν).comp (ContinuousLinearMap.fst ℝ _ _)
        change p (∫ z, A z ∂ν₀) = -p (∫ z, B z ∂ν₀)
        rw [← p.integral_comp_comm hA, ← p.integral_comp_comm hB]
        exact f.isWeightedForm_rep.1.integral_fderiv_smul c
          ((ContinuousLinearMap.fst ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' hmem) μ ν hφ hφs hφU
      · let p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸) →L[ℝ] 𝔸 :=
          (ContinuousLinearMap.proj ν).comp (ContinuousLinearMap.snd ℝ _ _)
        change p (∫ z, A z ∂ν₀) = -p (∫ z, B z ∂ν₀)
        rw [← p.integral_comp_comm hA, ← p.integral_comp_comm hB]
        exact f.isWeightedForm_rep.2.integral_fderiv_smul c
          ((ContinuousLinearMap.snd ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' hmem) μ ν hφ hφs hφU
    have h1 : ∫ z, fderiv ℝ φ z (Pi.basisFun ℝ (Fin 4) μ) • U' f z ∂ν₀ = L (∫ z, A z ∂ν₀) := by
      rw [← L.integral_comp_comm hA]
      refine integral_congr_ae ?_
      filter_upwards [hu f] with z hz
      simp [hz, A]
    have h2 : ∫ z, φ z • (z 3)⁻¹ • W' μ f z ∂ν₀ = L (∫ z, B z ∂ν₀) := by
      rw [← L.integral_comp_comm hB]
      refine integral_congr_ae ?_
      filter_upwards [hw μ f] with z hz
      simp [hz, B]
    simp only [ContinuousLinearMap.proj_apply]
    rw [h1, h2, hmain, map_neg]
  obtain ⟨T, hT, hTe⟩ := NahmPole.exists_isCompactOperator_edge
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) (Pi.basisFun ℝ (Fin 4))
    (𝒰.isOpen_region c) (fun z hz => hz.2) U' W' hweak hχ hχs hχU
  refine ⟨T, hT, fun f => (hTe f).trans ?_⟩
  filter_upwards [(ae_restrict_iff' (𝒰.isOpen_region c).measurableSet).1 (hu f)] with z hz
  by_cases hzU : z ∈ 𝒰.region c
  · simp only [indicator_of_mem hzU, hz hzU, ContinuousLinearMap.proj_apply]
    rfl
  · simp [indicator_of_notMem hzU]

end KapustinWitten
