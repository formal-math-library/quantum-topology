/-
Charts onto the plane of boxes in bands.
-/
import Canon.Lemmas.FloerAnalysis.CPT.PlanarCurl
import Canon.Lemmas.FloerAnalysis.EN.SurfaceArea
import Canon.Lemmas.FloerAnalysis.ISO.BandOrientation
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphChart

/-!
# Charts of boxes

Coordinates onto the plane of a box in a band, narrower than a turn, are the inverse of a chart of
the surface, positive when their orientation is that of the band.

## Main results

* `FurtherProofs.BorderedGlue.planeDet_band_pos`: the coordinates of a box are oriented.
* `FurtherProofs.BorderedGlue.exists_chart_of_planeDet_pos`: oriented coordinates are the inverse
  of a chart.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function FloerAnalysis FloerAnalysis.Isotopy

noncomputable section

namespace FurtherProofs.BorderedGlue

/-- The determinant from the images of `1` and `i`. -/
theorem planeDet_eq_det (D : ℂ →L[ℝ] ℂ) : CPT.planeDet D = D.det := by
  rw [det_eq_im_conj_mul]
  simp only [CPT.planeDet, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- A real linear map of the plane with non-zero determinant is bijective. -/
theorem bijective_of_planeDet_ne_zero {D : ℂ →L[ℝ] ℂ} (h : CPT.planeDet D ≠ 0) : Bijective D :=
  (LinearMap.equivOfDetNeZero (D : ℂ →ₗ[ℝ] ℂ) ((planeDet_eq_det D).symm.trans_ne h)).bijective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {G : ℝ × ℝ → S}
  {Ψ : ℝ × ℝ → ℝ × ℝ} {e : ℝ}

/-- Coordinates of a band composed with oriented ones of the strip are oriented. -/
theorem planeDet_band_pos (hG : IsBand G) (he : 0 < e ↔ IsPositiveAt G 0) (he0 : e ≠ 0) {z : ℂ}
    (hz : |(Ψ (z.re, z.im)).2| < 1) (hd : ∃ Ψ' : ℝ × ℝ →L[ℝ] ℝ × ℝ,
      HasFDerivAt Ψ Ψ' (z.re, z.im) ∧
        0 < e * ((Ψ' (1, 0)).1 * (Ψ' (0, 1)).2 - (Ψ' (1, 0)).2 * (Ψ' (0, 1)).1)) :
    0 < CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => G (Ψ (z.re, z.im))) z) := by
  obtain ⟨Ψ', hΨ', hpos⟩ := hd
  set q := Ψ (z.re, z.im) with hq
  set D := fderiv ℝ (fun r => chartAt ℂ (G q) (G r)) q
  have hD : HasFDerivAt (fun r => chartAt ℂ (G q) (G r)) D q :=
    ((HS.contDiffAt_chart_band hG (mem_chart_source ℂ (G q))).differentiableAt
      one_ne_zero).hasFDerivAt
  have hR : HasFDerivAt (fun z : ℂ => (z.re, z.im)) (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) z :=
    Complex.equivRealProdCLM.hasFDerivAt
  have h1 : HasFDerivAt ((fun r => chartAt ℂ (G q) (G r)) ∘ Ψ) (D.comp Ψ') (z.re, z.im) :=
    HasFDerivAt.comp (z.re, z.im) hD hΨ'
  have hc : HasFDerivAt (((fun r => chartAt ℂ (G q) (G r)) ∘ Ψ) ∘ fun z : ℂ => (z.re, z.im))
      ((D.comp Ψ').comp (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) z :=
    HasFDerivAt.comp z h1 hR
  have hm : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => G (Ψ (z.re, z.im))) z
      ((D.comp Ψ').comp (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) := by
    refine ⟨hG.contMDiff.continuous.continuousAt.comp' (ContinuousAt.comp (g := Ψ)
      (f := fun z : ℂ => (z.re, z.im)) (x := z) hΨ'.continuousAt hR.continuousAt), ?_⟩
    simp only [mfld_simps]
    exact hc.hasFDerivWithinAt
  have hne : signedArea (D (1, 0)) (D (0, 1)) ≠ 0 := by
    have h : D = bandDeriv G q := by
      rw [bandDeriv, (hG.contMDiff.mdifferentiableAt (by simp)).mfderiv]
      simp [mfld_simps, Function.comp_def]
      rfl
    rw [h]
    exact signedArea_unit_ne_zero (hG.bandDeriv_injective hz)
  have harea : 0 < signedArea (D (1, 0)) (D (0, 1)) ↔ 0 < e :=
    (hG.bandArea_pos_iff hz).trans he.symm
  have hlin : ∀ v : ℝ × ℝ, D v = v.1 • D (1, 0) + v.2 • D (0, 1) := fun v => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have hdet : CPT.planeDet ((D.comp Ψ').comp (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) =
      ((Ψ' (1, 0)).1 * (Ψ' (0, 1)).2 - (Ψ' (1, 0)).2 * (Ψ' (0, 1)).1) *
        signedArea (D (1, 0)) (D (0, 1)) := by
    simp only [CPT.planeDet, ContinuousLinearMap.comp_apply, signedArea,
      ContinuousLinearEquiv.coe_coe, Complex.equivRealProdCLM_apply, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im]
    rw [hlin (Ψ' (1, 0)), hlin (Ψ' (0, 1))]
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  refine lt_of_lt_of_eq (lt_of_lt_of_eq ?_ hdet.symm) (congrArg CPT.planeDet hm.mfderiv).symm
  rcases lt_or_gt_of_ne he0 with h | h
  · have h1 := lt_of_le_of_ne (not_lt.1 fun h' => h.not_gt (harea.1 h')) hne
    exact mul_pos_of_neg_of_neg (neg_of_mul_pos_right hpos h.le) h1
  · exact mul_pos (pos_of_mul_pos_right hpos h.le) (harea.2 h)

omit [RiemannSurface S] in
/-- **The chart of an oriented parametrisation by the plane.** -/
theorem exists_chart_of_planeDet_pos [IsManifold 𝓘(ℝ, ℂ) ∞ S] {φ : ℂ → S}
    (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ) (hinj : Injective φ)
    (hdet : ∀ z, 0 < CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z)) :
    ∃ c : OpenPartialHomeomorph S ℂ, c.target = univ ∧ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S ∧
      ⇑c.symm = φ ∧ ∀ a ∈ c.source, 0 < CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c a) := by
  obtain ⟨e, hs, -, he, h1, h2⟩ := Manifold.exists_openPartialHomeomorph_of_injOn (I := 𝓘(ℝ, ℂ))
    (J := 𝓘(ℝ, ℂ)) (n := ∞) isOpen_univ hinj.injOn fun z _ =>
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hφ y)
        (bijective_of_planeDet_ne_zero (hdet z).ne')
  refine ⟨e.symm, hs, e.symm.mem_maximalAtlas_of_contMDiffOn h2 h1, he, fun a ha => ?_⟩
  obtain ⟨z, rfl⟩ : ∃ z, φ z = a := ⟨e.symm a, he ▸ e.right_inv ha⟩
  have h := mfderiv_comp (I'' := 𝓘(ℝ, ℂ)) (g := e.symm) z
    ((h2.contMDiffAt (e.open_target.mem_nhds ha)).mdifferentiableAt (by simp))
    ((hφ z).mdifferentiableAt (by simp))
  have hid : ⇑e.symm ∘ φ = id := funext fun z => by
    rw [comp_apply, ← he]
    exact e.left_inv (hs.symm ▸ mem_univ z)
  rw [hid, mfderiv_id] at h
  refine pos_of_mul_pos_left (lt_of_lt_of_eq ?_ ((congrArg CPT.planeDet h).trans
    (CPT.planeDet_comp _ _))) (hdet z).le
  exact one_pos.trans_eq CPT.planeDet_id.symm

end FurtherProofs.BorderedGlue

end
