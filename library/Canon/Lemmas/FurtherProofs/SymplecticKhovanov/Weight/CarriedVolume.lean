/-
Complex volume forms carried along by local diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Grading
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.DiscsInSubmanifold
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedPair

/-!
# Carried volume forms

A local diffeomorphism with complex linear derivatives carries continuous complex volume forms to
continuous ones.  So gradings of two subsets of a manifold `M` for volume forms of `M` are gradings
in every manifold `X` that extends `M`, for volume forms with poles outside `M`.

## Main results

* `SeidelSmith.StripIndex.IsContinuousVolumeAt.carried`: carried forms are continuous.
* `SeidelSmith.StripIndex.exists_carriedVolume`: they exist.
* `SeidelSmith.StripIndex.IsPhasedPair.isPhasedPairOff_image`: gradings in an extension.
-/

open Set Filter Function HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open Manifold (IsChartExtension)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith.StripIndex

variable {d : ℕ} {N X : Type*} [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ N] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {i : N → X} {z : N}
  {ν : N → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {ν' : X → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ}

/-- Carried volume forms in the charts. -/
private theorem volumeInChart_carried {x : X} {s : (Fin d → ℂ) → N} {a : Fin d → ℂ}
    (hs : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ s a)
    (hi : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ i (s a))
    (ha : ∀ᶠ b in 𝓝 a, b ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).target ∧
      i (s b) = (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm b)
    (hz : s a ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    (h : ∀ w : Fin d → Fin d → ℂ,
      ν' (i (s a)) (fun k => mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) i (s a) (w k)) = ν (s a) w)
    (v : Fin d → Fin d → ℂ) : volumeInChart ν' x (a, v) =
      volumeInChart ν z (extChartAt 𝓘(ℝ, Fin d → ℂ) z (s a),
        fun k => fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ s) a (v k)) := by
  set ex := extChartAt 𝓘(ℝ, Fin d → ℂ) x with hex
  set ez := extChartAt 𝓘(ℝ, Fin d → ℂ) z with hez
  obtain ⟨ha3, ha4⟩ := ha.self_of_nhds
  let Ds : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) s a
  let Di : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) i (s a)
  have hq : ex.symm a ∈ ex.source := ex.map_target ha3
  have hi' := hi.mdifferentiableAt (by simp)
  have hs' := hs.mdifferentiableAt (by simp)
  have e1 : chartDeriv x (ex.symm a) * (Di * Ds) = 1 := by
    have h2 : ex ∘ i ∘ s =ᶠ[𝓝 a] id := ha.mono fun b hb => by
      rw [Function.comp_apply, Function.comp_apply, hb.2, ex.right_inv hb.1, id]
    have h3 : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ex (i (s a)) :=
      mdifferentiableAt_extChartAt (by rwa [ha4, ← extChartAt_source 𝓘(ℝ, Fin d → ℂ)])
    rw [← ha4]
    exact ((mfderiv_comp a h3 (hi'.comp a hs')).trans
      (congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => ContinuousLinearMap.comp _ L)
        (mfderiv_comp a hi' hs'))).symm.trans (h2.mfderiv_eq.trans mfderiv_id)
  have e2 : chartDeriv z (s a) * Ds = fderiv ℝ (ez ∘ s) a :=
    ((mfderiv_comp a (mdifferentiableAt_extChartAt (by
      rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)])) hs').symm.trans mfderiv_eq_fderiv)
  have e3 : Ring.inverse (chartDeriv x (ex.symm a)) = Di * Ds := by
    rw [← Ring.inverse_mul_cancel_left _ (Di * Ds) (isUnit_chartDeriv (d := d) hq), e1, mul_one]
  have e4 : Ring.inverse (chartDeriv z (s a)) * fderiv ℝ (ez ∘ s) a = Ds := by
    rw [← e2, Ring.inverse_mul_cancel_left _ _ (isUnit_chartDeriv (d := d) hz)]
  rw [volumeInChart, volumeInChart]
  simp only
  rw [← hex, e3, ← ha4, ← hez, ez.left_inv hz]
  exact (h fun k => Ds (v k)).trans (congrArg (ν (s a)) (funext fun k =>
    (DFunLike.congr_fun e4 (v k)).symm))

/-- **Carried volume forms are continuous.** -/
theorem IsContinuousVolumeAt.carried (hν : IsContinuousVolumeAt ν z)
    (hi : IsLocalDiffeomorphAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ i z)
    (h : ∀ᶠ q in 𝓝 z, ∀ w : Fin d → Fin d → ℂ,
      ν' (i q) (fun k => mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) i q (w k)) = ν q w) :
    IsContinuousVolumeAt ν' (i z) := by
  intro v
  obtain ⟨Φ, hz, hΦ⟩ := hi
  set ex := extChartAt 𝓘(ℝ, Fin d → ℂ) (i z) with hex
  set ez := extChartAt 𝓘(ℝ, Fin d → ℂ) z with hez
  have hzt : i z ∈ Φ.target := hΦ hz ▸ Φ.map_source hz
  -- the inverse of the map in the chart at its value
  let s : (Fin d → ℂ) → N := fun a => Φ.symm (ex.symm a)
  have hs₀ : s (ex (i z)) = z := by
    change Φ.symm (ex.symm (ex (i z))) = z
    rw [hex, extChartAt_to_inv, hΦ hz]
    exact Φ.left_inv hz
  have hex₀ : ex.target ∈ 𝓝 (ex (i z)) := extChartAt_target_mem_nhds (i z)
  have hev : ∀ᶠ a in 𝓝 (ex (i z)), a ∈ ex.target ∧ ex.symm a ∈ Φ.target :=
    Filter.Eventually.and hex₀ ((continuousAt_extChartAt_symm (i z)).eventually_mem
      (Φ.open_target.mem_nhds (by rwa [extChartAt_to_inv])))
  have hs : ∀ᶠ a in 𝓝 (ex (i z)), ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ s a ∧
      ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ i (s a) ∧
      a ∈ ex.target ∧ i (s a) = ex.symm a := by
    filter_upwards [hev] with a ha
    have hsa : s a ∈ Φ.source := Φ.map_target ha.2
    refine ⟨?_, (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hsa)).congr_of_eventuallyEq
      (eventually_of_mem (Φ.open_source.mem_nhds hsa) hΦ), ha.1, (hΦ hsa).trans (Φ.right_inv ha.2)⟩
    exact (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds ha.2)).comp a
      ((contMDiffOn_extChartAt_symm (i z)).contMDiffAt
        ((isOpen_extChartAt_target (i z)).mem_nhds ha.1))
  have hsc : ContinuousAt s (ex (i z)) := hs.self_of_nhds.1.continuousAt
  have hg : ContDiffAt ℝ ∞ (ez ∘ s) (ex (i z)) := by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp _ ?_ hs.self_of_nhds.1)
    rw [hs₀]
    exact contMDiffAt_extChartAt
  have h1 : ContinuousAt (fun a : (Fin d → ℂ) × (Fin d → Fin d → ℂ) =>
      ((ez ∘ s) a.1, fun k => fderiv ℝ (ez ∘ s) a.1 (a.2 k))) (ex (i z), v) := by
    have h2 := (hg.fderiv_right (m := 0) (by simp)).continuousAt
    exact (ContinuousAt.comp' (x := (ex (i z), v)) hg.continuousAt continuousAt_fst).prodMk
      (continuousAt_pi.2 fun k => (ContinuousAt.comp' (x := (ex (i z), v)) h2
        continuousAt_fst).clm_apply (by fun_prop))
  have h2 := hν fun k => fderiv ℝ (ez ∘ s) (ex (i z)) (v k)
  rw [← hez] at h2
  refine (ContinuousAt.comp' (f := fun a : (Fin d → ℂ) × (Fin d → Fin d → ℂ) =>
    ((ez ∘ s) a.1, fun k => fderiv ℝ (ez ∘ s) a.1 (a.2 k)))
    (by simpa only [Function.comp_apply, hs₀] using h2) h1).congr_of_eventuallyEq ?_
  have h3 := hsc.eventually (p := fun q => q ∈ ez.source ∧ ∀ w : Fin d → Fin d → ℂ,
    ν' (i q) (fun k => mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) i q (w k)) = ν q w) (by
      rw [hs₀]
      exact Filter.Eventually.and (extChartAt_source_mem_nhds z) h)
  have h4 : Tendsto Prod.fst (𝓝 (ex (i z), v)) (𝓝 (ex (i z))) := continuousAt_fst
  filter_upwards [h4.eventually hs.eventually_nhds, h4.eventually h3] with a ha ha'
  exact volumeInChart_carried ha.self_of_nhds.1 ha.self_of_nhds.2.1
    (ha.mono fun b hb => hb.2.2) ha'.1 ha'.2 a.2

/-- **Volume forms are carried along** by injective local diffeomorphisms with complex linear
derivatives. -/
theorem exists_carriedVolume (hi : IsLocalDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ i)
    (hinj : Injective i)
    (hI : IntertwinesPaths i (complexStructurePath (d := d) N) (complexStructurePath (d := d) X))
    (hν : ∀ z, IsContinuousVolumeAt ν z) (h0 : ∀ z, ν z ≠ 0) :
    ∃ ν' : X → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ, ∀ z, IsContinuousVolumeAt ν' (i z) ∧ ν' (i z) ≠ 0 ∧
      ∀ w : Fin d → Fin d → ℂ,
        ν' (i z) (fun k => mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) i z (w k)) = ν z w := by
  classical
  let D (z : N) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) i z
  have hD (z : N) : Bijective (D z) := by
    have h1 := ((hi z).mfderivToContinuousLinearEquiv (by simp)).bijective
    rwa [← ContinuousLinearEquiv.coe_coe, (hi z).mfderivToContinuousLinearEquiv_coe] at h1
  have hDI (z : N) (c : ℂ) (v : Fin d → ℂ) : D z (c • v) = c • D z v := by
    have h1 : D z (Complex.I • v) = Complex.I • D z v := hI 0 (left_mem_Icc.2 zero_le_one) z v
    conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    conv_rhs => rw [← Complex.re_add_im c, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    rw [map_add, map_smul, map_smul, h1]
  let L (z : N) : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) := LinearEquiv.ofBijective
    { toFun := D z
      map_add' := map_add _
      map_smul' := hDI z } (hD z)
  let ν' : X → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ := fun x =>
    if h : ∃ z, i z = x then (ν h.choose).compLinearMap (L h.choose).symm.toLinearMap else 0
  have hν' (z : N) : ν' (i z) = (ν z).compLinearMap (L z).symm.toLinearMap := by
    have h : ∃ z', i z' = i z := ⟨z, rfl⟩
    simp only [ν', dif_pos h, hinj h.choose_spec]
  have heq (z : N) (w : Fin d → Fin d → ℂ) : ν' (i z) (fun k => D z (w k)) = ν z w := by
    rw [hν']
    exact congrArg (ν z) (funext fun k => (L z).symm_apply_apply (w k))
  refine ⟨ν', fun z => ⟨(hν z).carried (hi z) (.of_forall heq), fun h => h0 z ?_, heq z⟩⟩
  ext w
  rw [← heq, h]
  rfl

/-- **Gradings in an extension.** -/
theorem IsPhasedPair.isPhasedPairOff_image {j : N → X} (hj : IsChartExtension (Fin d → ℂ) j)
    {Tα Tβ : Set N} {gα gβ : N → ℝ} (h : IsPhasedPair ν Tα Tβ gα gβ) :
    IsPhasedPairOff (range j)ᶜ (extend j ν 0) (j '' Tα) (j '' Tβ) (extend j gα 0)
      (extend j gβ 0) := by
  have hjν (q : N) : extend j ν 0 (j q) = ν q := hj.isOpenEmbedding.injective.extend_apply _ _ _
  have hjr (g : N → ℝ) (q : N) : extend j g 0 (j q) = g q :=
    hj.isOpenEmbedding.injective.extend_apply _ _ _
  have hc {T : Set N} {g : N → ℝ} (hg : ContinuousOn g T) :
      ContinuousOn (extend j g 0) (j '' T) := by
    rintro _ ⟨q, hq, rfl⟩
    have h1 : Tendsto (extend j g 0 ∘ j) (𝓝[T] q) (𝓝 (extend j g 0 (j q))) := by
      rw [hjr, show extend j g 0 ∘ j = g from funext (hjr g)]
      exact hg q hq
    rw [ContinuousWithinAt, ← hj.isOpenEmbedding.map_nhdsWithin_eq]
    exact h1
  have hph {T : Set N} {g : N → ℝ} (hg : ∀ z ∈ T, ∀ v : Fin d → Fin d → ℂ,
      (∀ i, v i ∈ tangentVectors T z) →
        ∃ c : ℝ, ν z v = c * Complex.exp ((Real.pi * g z : ℝ) * Complex.I)) :
      ∀ z ∈ j '' T, ∀ v : Fin d → Fin d → ℂ, (∀ i, v i ∈ tangentVectors (j '' T) z) →
        ∃ c : ℝ, extend j ν 0 z v =
          c * Complex.exp ((Real.pi * extend j g 0 z : ℝ) * Complex.I) := by
    rintro _ ⟨z, hz, rfl⟩ v hv
    rw [hj.tangentVectors_image] at hv
    rw [hjν, hjr]
    exact hg z hz v hv
  refine ⟨fun z hz => ?_, fun z hz => ?_, ?_, ?_, hc h.continuousOn_fst, hc h.continuousOn_snd,
    hph h.phase_fst, hph h.phase_snd⟩
  · obtain ⟨q, rfl⟩ := not_not.1 hz
    have : Nonempty N := ⟨q⟩
    refine (h.isPhasedPairOff.continuousAt q (notMem_empty q)).carried
      ⟨⟨(hj.isOpenEmbedding.toOpenPartialHomeomorph j).toPartialEquiv,
        (hj.isOpenEmbedding.toOpenPartialHomeomorph j).open_source,
        (hj.isOpenEmbedding.toOpenPartialHomeomorph j).open_target,
        (hj.contMDiff ∞).contMDiffOn, by simpa using hj.contMDiffOn_symm ∞⟩, mem_univ q,
        fun _ _ => rfl⟩ (.of_forall fun q w => ?_)
    rw [hjν, hj.mfderiv_eq]
    rfl
  · obtain ⟨q, rfl⟩ := not_not.1 hz
    exact hjν q ▸ h.ne_zero q
  · rintro _ ⟨q, -, rfl⟩ h
    exact h (mem_range_self q)
  · rintro _ ⟨q, -, rfl⟩ h
    exact h (mem_range_self q)

end SeidelSmith.StripIndex
