/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SlabBand
import Canon.Skein.Relative

/-!
# A 2-handle over a disc in a thickened surface

For a smoothly embedded closed disc in a surface `F`, the disc times an interval `[a, b]` is a
2-handle attached to the complement of the open disc, times the unit interval.  With `a = 0` and
`b = 1` the handle fills the hole: a thickened surface is obtained from the thickening of the
surface without an open disc by attaching a 2-handle along the boundary circle of the disc.

## Main results

* `FurtherTheory.TwoHandle.isTwoHandle_disc_prod_Icc`: the disc times `[a, b]` is a 2-handle.
* `FurtherTheory.TwoHandle.isTwoHandleAttachment_disc_prod_univ`: the thickened surface `F × [0, 1]`
  is the thickening of `F` without an open disc, with one 2-handle attached.
-/

open Set
open scoped Manifold ContDiff

namespace FurtherTheory.TwoHandle

open Skein Skein.DiscHandle

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {a b : ℝ} {D : EuclideanSpace ℝ (Fin 2) → F}

/-- The map of the solid cylinder `D² × [-1, 1]` into the thickened surface `F × [0, 1]` given by a
map `D` of the plane into `F`: the disc factor is mapped by `D` and the interval `[-1, 1]` is mapped
affinely onto `[a, b]`. -/
noncomputable def discIccMap (a b : ℝ) (D : EuclideanSpace ℝ (Fin 2) → F)
    (p : EuclideanSpace ℝ (Fin 3)) : F × unitInterval :=
  (D (planeProj p), projIcc 0 1 zero_le_one ((a + b) / 2 + (b - a) / 2 * p 2))

theorem discIccMap_height_mem (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {z : ℝ} (hz : |z| ≤ 1) :
    (a + b) / 2 + (b - a) / 2 * z ∈ Icc (0 : ℝ) 1 := by
  have h := abs_le.1 hz
  constructor <;> nlinarith [h.1, h.2]

omit [TopologicalSpace F] in
theorem discIccMap_snd (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : |p 2| ≤ 1) :
    ((discIccMap a b D p).2 : ℝ) = (a + b) / 2 + (b - a) / 2 * p 2 := by
  rw [discIccMap, projIcc_of_mem _ (discIccMap_height_mem ha hab hb hp)]

theorem contMDiffOn_discIccMap (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hD : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod (𝓡∂ 1)) ∞ (discIccMap a b D)
      standardHandle := by
  have haff : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin 3) => ((a + b) / 2 + (b - a) / 2 * p 2 : ℝ)) := by
    fun_prop
  exact (hD.comp planeProj.contMDiff).contMDiffOn.prodMk
    (contMDiffOn_projIcc.comp haff.contMDiff.contMDiffOn fun p hp =>
      discIccMap_height_mem ha hab hb hp.2)

theorem injective_mfderivWithin_discIccMap (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hD : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (hinj : ∀ q, Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J D q))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardHandle) :
    Function.Injective (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod (𝓡∂ 1))
      (discIccMap a b D) standardHandle p) := by
  have hU := SlabBand.uniqueMDiffOn_solidCylinder p hp
  set κ : F × unitInterval → F × ℝ := Prod.map id Subtype.val with hκdef
  have hκ : ContMDiff (J.prod (𝓡∂ 1)) (J.prod 𝓘(ℝ, ℝ)) ∞ κ :=
    contMDiff_id.prodMap contMDiff_subtypeVal_Icc
  have hchain : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod 𝓘(ℝ, ℝ))
      (κ ∘ discIccMap a b D) standardHandle p =
      (mfderiv (J.prod (𝓡∂ 1)) (J.prod 𝓘(ℝ, ℝ)) κ (discIccMap a b D p)).comp
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod (𝓡∂ 1)) (discIccMap a b D)
          standardHandle p) :=
    mfderiv_comp_mfderivWithin p (hκ.mdifferentiableAt (by simp))
      ((contMDiffOn_discIccMap ha hab hb hD p hp).mdifferentiableWithinAt (by simp)) hU
  have hA : HasMFDerivWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J (fun q => D (planeProj q))
      standardHandle p ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J D (planeProj p)).comp
        planeProj) :=
    ((hD.mdifferentiableAt (by simp)).hasMFDerivAt).comp_hasMFDerivWithinAt p
      planeProj.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  have hB : HasMFDerivWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ)
      (fun q : EuclideanSpace ℝ (Fin 3) => ((a + b) / 2 + (b - a) / 2 * q 2 : ℝ))
      standardHandle p
      (((b - a) / 2 : ℝ) • (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) :=
    (((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
      (x := p)).const_smul ((b - a) / 2 : ℝ)).const_add ((a + b) / 2 : ℝ)
      |>.hasMFDerivAt.hasMFDerivWithinAt
  have hcongr : ∀ q ∈ standardHandle, (κ ∘ discIccMap a b D) q =
      (D (planeProj q), ((a + b) / 2 + (b - a) / 2 * q 2 : ℝ)) := fun q hq =>
    Prod.ext rfl (discIccMap_snd (D := D) ha hab hb hq.2)
  have hder := ((hA.prodMk hB).congr_of_eventuallyEq (f₁ := κ ∘ discIccMap a b D)
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hcongr) (hcongr p hp)).mfderivWithin hU
  intro (v : EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)) hvw
  have h1 : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod 𝓘(ℝ, ℝ))
      (κ ∘ discIccMap a b D) standardHandle p v =
      mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod 𝓘(ℝ, ℝ))
        (κ ∘ discIccMap a b D) standardHandle p w := by
    rw [hchain]
    exact congrArg (mfderiv (J.prod (𝓡∂ 1)) (J.prod 𝓘(ℝ, ℝ)) κ (discIccMap a b D p)) hvw
  rw [hder] at h1
  have h2 := Prod.ext_iff.1 h1
  have h3 : planeProj v = planeProj w := hinj _ h2.1
  have h4 : v 2 = w 2 := mul_left_cancel₀ (by linarith : (0 : ℝ) < (b - a) / 2).ne' h2.2
  change v = w
  ext i
  fin_cases i
  · exact congrFun (congrArg (fun u : EuclideanSpace ℝ (Fin 2) => (u : Fin 2 → ℝ)) h3) 0
  · exact congrFun (congrArg (fun u : EuclideanSpace ℝ (Fin 2) => (u : Fin 2 → ℝ)) h3) 1
  · exact h4

omit [TopologicalSpace F] in
theorem injOn_discIccMap (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hD : Function.Injective D) :
    InjOn (discIccMap a b D) standardHandle := by
  intro p hp q hq h
  have h1 : planeProj p = planeProj q := hD (Prod.ext_iff.1 h).1
  have h2 := congrArg (fun x => (x.2 : ℝ)) h
  simp only [discIccMap_snd ha hab hb hp.2, discIccMap_snd ha hab hb hq.2] at h2
  ext i
  fin_cases i
  · exact congrFun (congrArg (fun u : EuclideanSpace ℝ (Fin 2) => (u : Fin 2 → ℝ)) h1) 0
  · exact congrFun (congrArg (fun u : EuclideanSpace ℝ (Fin 2) => (u : Fin 2 → ℝ)) h1) 1
  · exact mul_left_cancel₀ (by linarith : (0 : ℝ) < (b - a) / 2).ne' (add_left_cancel h2)

omit [TopologicalSpace F] in
theorem image_discIccMap (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (A : Set (EuclideanSpace ℝ (Fin 2))) {Z : Set ℝ} (hZ : Z ⊆ Icc (-1) 1) :
    discIccMap a b D '' {p | planeProj p ∈ A ∧ p 2 ∈ Z} =
      (D '' A) ×ˢ {t : unitInterval | ∃ z ∈ Z, (t : ℝ) = (a + b) / 2 + (b - a) / 2 * z} := by
  ext x
  constructor
  · rintro ⟨p, ⟨hpA, hpZ⟩, rfl⟩
    exact ⟨⟨_, hpA, rfl⟩, p 2, hpZ, discIccMap_snd ha hab hb (abs_le.2 (hZ hpZ))⟩
  · rintro ⟨⟨q, hqA, hq⟩, z, hzZ, hz⟩
    refine ⟨!₂[q 0, q 1, z], ⟨by rwa [planeProj_mk], hzZ⟩, Prod.ext ?_ (Subtype.ext ?_)⟩
    · rw [← hq]
      exact congrArg D (planeProj_mk q z)
    · rw [discIccMap_snd ha hab hb (abs_le.2 (hZ hzZ)), hz]
      rfl

/-- For a smooth embedding `D` of the plane in a surface `F` and `0 ≤ a < b ≤ 1`, the closed disc
times `[a, b]` is a 2-handle attached to the complement of the open disc times `[0, 1]` along the
boundary circle of the disc at the middle height. -/
theorem isTwoHandle_disc_prod_Icc [T2Space F] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    IsTwoHandle (J.prod (𝓡∂ 1)) ((D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval))
      ((D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | (t : ℝ) ∈ Icc a b})
      ((D '' Metric.sphere 0 1) ×ˢ {t : unitInterval | (t : ℝ) = (a + b) / 2}) := by
  have hDinj : Function.Injective D := hD.isEmbedding.injective
  have hsq : ∀ p : EuclideanSpace ℝ (Fin 3), ‖planeProj p‖ = 1 ↔ p 0 * p 0 + p 1 * p 1 = 1 := by
    intro p
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, planeProj_apply_zero, planeProj_apply_one]
    constructor <;> intro h <;> nlinarith
  have hH : standardHandle = {p | planeProj p ∈ Metric.closedBall 0 1 ∧ p 2 ∈ Icc (-1 : ℝ) 1} := by
    ext p
    simp only [standardHandle, mem_ofPred_eq, mem_closedBall_zero_iff, norm_planeProj_le_one_iff,
      mem_Icc, abs_le]
  have hA : {p : EuclideanSpace ℝ (Fin 3) | p 0 * p 0 + p 1 * p 1 = 1 ∧ |p 2| ≤ 1} =
      {p | planeProj p ∈ Metric.sphere 0 1 ∧ p 2 ∈ Icc (-1 : ℝ) 1} := by
    ext p
    simp only [mem_ofPred_eq, mem_sphere_zero_iff_norm, hsq, mem_Icc, abs_le]
  have hC : {p : EuclideanSpace ℝ (Fin 3) | p 0 * p 0 + p 1 * p 1 = 1 ∧ p 2 = 0} =
      {p | planeProj p ∈ Metric.sphere 0 1 ∧ p 2 ∈ ({0} : Set ℝ)} := by
    ext p
    simp only [mem_ofPred_eq, mem_sphere_zero_iff_norm, hsq, mem_singleton_iff]
  have hT : {t : unitInterval | ∃ z ∈ Icc (-1 : ℝ) 1, (t : ℝ) = (a + b) / 2 + (b - a) / 2 * z} =
      {t : unitInterval | (t : ℝ) ∈ Icc a b} := by
    ext t
    simp only [mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, hz⟩
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      have h3 : 0 < b - a := by linarith
      refine ⟨(2 * (t : ℝ) - (a + b)) / (b - a), ⟨?_, ?_⟩, by field_simp; ring⟩
      · rw [le_div_iff₀ h3]
        linarith
      · rw [div_le_iff₀ h3]
        linarith
  have hdim : Module.finrank ℝ (E' × EuclideanSpace ℝ (Fin 1)) = 3 := by
    have : Module.Finite ℝ E' := Module.finite_of_finrank_pos (by omega)
    rw [Module.finrank_prod, hJ, finrank_euclideanSpace_fin]
  refine ⟨hdim, discIccMap a b D, contMDiffOn_discIccMap ha hab hb hD.contMDiff, fun p hp =>
    injective_mfderivWithin_discIccMap ha hab hb hD.contMDiff
      (injective_mfderiv_of_isImmersion (by simp) hD.isImmersion) hp,
    injOn_discIccMap ha hab hb hDinj, ?_, ?_, ?_⟩
  · rw [hH, image_discIccMap ha hab hb _ subset_rfl, hT]
  · rw [hA, image_discIccMap ha hab hb _ subset_rfl, hT, ← Metric.closedBall_sdiff_ball,
      image_sdiff hDinj]
    ext x
    simp only [mem_inter_iff, mem_prod, mem_ofPred_eq, mem_compl_iff, mem_univ, and_true,
      mem_sdiff]
    tauto
  · rw [hC, image_discIccMap ha hab hb _ (by simp)]
    congr 1
    ext t
    simp

/-- A thickened surface from the thickening of the surface without an open disc: for a smooth
embedding `D` of the plane in a surface `F`, attaching the closed disc times `[0, 1]` to the
complement of the open disc times `[0, 1]`, along the boundary circle of the disc at height `1/2`,
gives the whole of `F × [0, 1]`. -/
theorem isTwoHandleAttachment_disc_prod_univ [T2Space F] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) :
    IsTwoHandleAttachment (J.prod (𝓡∂ 1))
      ((D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval))
      ((D '' Metric.closedBall 0 1) ×ˢ (univ : Set unitInterval))
      ((D '' Metric.sphere 0 1) ×ˢ {t : unitInterval | (t : ℝ) = 1 / 2}) univ := by
  have h := isTwoHandle_disc_prod_Icc hJ hD le_rfl zero_lt_one le_rfl
  have h1 : {t : unitInterval | (t : ℝ) ∈ Icc (0 : ℝ) 1} = univ := eq_univ_of_forall fun t => t.2
  rw [h1, zero_add] at h
  refine ⟨h, ?_⟩
  rw [← union_prod, eq_comm, ← univ_prod_univ]
  congr 1
  exact eq_univ_of_forall fun x => or_iff_not_imp_left.2 fun hx =>
    image_mono Metric.ball_subset_closedBall (not_not.1 hx)

end FurtherTheory.TwoHandle
