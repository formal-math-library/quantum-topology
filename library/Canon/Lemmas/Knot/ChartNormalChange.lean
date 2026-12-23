/-
The unit normals of two flattening charts of a surface differ by the local sign of the planar
part of the transition map.
-/
import Canon.Lemmas.Knot.ChartNormal
import Canon.Lemmas.Knot.PlanarPart
import Canon.Lemmas.Topology.LocalDegreeNormed
import Canon.Lemmas.Topology.PlanarSign

/-!
# Change of the flattening chart

Two charts `φ`, `φ'` of the smooth structure of `ℝ³` which both carry a surface `S` into the
coordinate plane `y₀ = 0` give `S` the same unit normal (`Knot.chartNormal`) up to a sign: the
local sign (`Complex.localSign`) of the planar part of the transition map `φ' ∘ φ⁻¹`, the map of
the plane `y₀ = 0` to itself read in its last two coordinates.

## Main results

* `Knot.chartNormal_eq_localSign_smul`: the normals of two flattening charts of `S` at a point
  of `S` differ by the local sign of the planar part of the transition map.

The transition map `T = φ' ∘ φ⁻¹` maps the plane to the plane near `φ q`, so its derivative `M`
there maps the plane to itself: `M` is block triangular, with a corner entry `a` and a planar
block which is the derivative of the planar part.  Hence `∇φ'₀ = a ∇φ₀`, and the Jacobian of
`φ'` is `a` times the Jacobian of the planar part times the Jacobian of `φ`; the sign of the
Jacobian of the planar part is its local sign.
-/

open scoped Manifold ContDiff
open Set Topology Filter

noncomputable section

namespace Knot

/-- **Change of the flattening chart.**  Two flattening charts of the same surface at a point
give the same normal up to the local sign of the planar part of the transition map. -/
theorem chartNormal_eq_localSign_smul
    {φ φ' : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hφ' : φ' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : φ '' (φ.source ∩ S) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0})
    (hS' : φ' '' (φ'.source ∩ S) = φ'.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0})
    {q : EuclideanSpace ℝ (Fin 3)} (hqS : q ∈ S)
    (hq : q ∈ φ.source) (hq' : q ∈ φ'.source) :
    chartNormal φ q =
      Complex.localSign (planarPart (φ' ∘ φ.symm)) (complexPlaneProj (φ q)) •
        chartNormal φ' q := by
  have hpt : φ q ∈ φ.target := φ.map_source hq
  have hp0 : φ q 0 = 0 := by
    have h : φ q ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} :=
      hS ▸ mem_image_of_mem φ ⟨hq, hqS⟩
    exact h.2
  have hsymm : φ.symm (φ q) = q := φ.left_inv hq
  -- the derivatives
  have hA' : HasFDerivAt φ' (fderiv ℝ φ' q) (φ.symm (φ q)) := by
    rw [hsymm]
    exact (differentiableAt_chart hφ' hq').hasFDerivAt
  have hB : HasFDerivAt φ.symm (fderiv ℝ φ.symm (φ q)) (φ q) :=
    (differentiableAt_chart_symm hφ hpt).hasFDerivAt
  obtain ⟨M, hMdef⟩ : ∃ M : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      M = (fderiv ℝ φ' q).comp (fderiv ℝ φ.symm (φ q)) :=
    ⟨_, rfl⟩
  have hM : HasFDerivAt (φ' ∘ φ.symm) M (φ q) := hMdef ▸ hA'.comp (φ q) hB
  have hMA : ∀ x, M (fderiv ℝ φ q x) = fderiv ℝ φ' q x := fun x => by
    rw [hMdef]
    show fderiv ℝ φ' q (fderiv ℝ φ.symm (φ q) (fderiv ℝ φ q x)) = fderiv ℝ φ' q x
    rw [fderiv_chart_symm_comp hφ hq]
  -- the transition map keeps the plane near `φ q`
  have hnear : ∀ᶠ y in 𝓝 (φ q), y 0 = 0 → (φ' (φ.symm y)) 0 = 0 := by
    have h1 : ∀ᶠ y in 𝓝 (φ q), y ∈ φ.target := φ.open_target.mem_nhds hpt
    have h2 : ∀ᶠ y in 𝓝 (φ q), φ.symm y ∈ φ'.source :=
      (φ.continuousAt_symm hpt).preimage_mem_nhds (φ'.open_source.mem_nhds (hsymm.symm ▸ hq'))
    filter_upwards [h1, h2] with y hy hy' hy0
    have hmem : y ∈ φ '' (φ.source ∩ S) := hS ▸ ⟨hy, hy0⟩
    obtain ⟨x, ⟨hx, hxS⟩, rfl⟩ := hmem
    rw [φ.left_inv hx] at hy' ⊢
    have h : φ' x ∈ φ'.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} :=
      hS' ▸ mem_image_of_mem φ' ⟨hy', hxS⟩
    exact h.2
  -- so its derivative maps the plane to the plane
  have hplane : ∀ v : EuclideanSpace ℝ (Fin 3), v 0 = 0 → M v 0 = 0 := by
    intro v hv
    have hline : HasDerivAt (fun s : ℝ => φ q + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (φ q)
    have hM' : HasFDerivAt (φ' ∘ φ.symm) M (φ q + (0 : ℝ) • v) := by simpa using hM
    have h0 : HasDerivAt ((φ' ∘ φ.symm) ∘ fun s : ℝ => φ q + s • v) (M v) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := φ' ∘ φ.symm) (f := fun s : ℝ => φ q + s • v) (0 : ℝ)
        hM' hline
    have h1 : HasDerivAt (fun s : ℝ => ((φ' ∘ φ.symm) (φ q + s • v)) 0) (M v 0) 0 :=
      (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h0
    have h2 : (fun s : ℝ => ((φ' ∘ φ.symm) (φ q + s • v)) 0) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      have hc : Tendsto (fun s : ℝ => φ q + s • v) (𝓝 0) (𝓝 (φ q)) := by
        have := hline.continuousAt.tendsto
        simpa using this
      filter_upwards [hc.eventually hnear] with s hs
      exact hs (by simp [hp0, hv])
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h2)
  -- the corner entry
  have hMv : ∀ v : EuclideanSpace ℝ (Fin 3), M v 0 = M (EuclideanSpace.single 0 1) 0 * v 0 := by
    intro v
    have h0 : (v - v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = 0 := by simp
    calc M v 0 = M (v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (v - v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) 0 := by rw [add_sub_cancel]
      _ = v 0 * M (EuclideanSpace.single 0 1) 0 +
          M (v - v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 := by
        rw [map_add, map_smul]
        simp
      _ = M (EuclideanSpace.single 0 1) 0 * v 0 := by rw [hplane _ h0]; ring
  have hgrad : gradient (fun x => φ' x 0) q =
      M (EuclideanSpace.single 0 1) 0 • gradient (fun x => φ x 0) q := by
    refine ext_inner_right ℝ fun w => ?_
    rw [inner_gradient_chart_zero hφ' hq', inner_smul_left, inner_gradient_chart_zero hφ hq,
      ← hMA, hMv]
    simp
  -- the determinants
  have hdetA' : (fderiv ℝ φ' q).det = M.det * (fderiv ℝ φ q).det := by
    have h : fderiv ℝ φ' q = M.comp (fderiv ℝ φ q) :=
      ContinuousLinearMap.ext fun x => (hMA x).symm
    rw [h]
    simp [ContinuousLinearMap.det, LinearMap.det_comp]
  have hdetM := EuclideanSpace.det_of_forall_apply_zero M hplane
  -- the planar part and its derivative
  have hincl : complexPlaneIncl (complexPlaneProj (φ q)) = φ q :=
    complexPlaneIncl_complexPlaneProj hp0
  have hτ : HasFDerivAt (planarPart (φ' ∘ φ.symm))
      (complexPlaneProjL.comp (M.comp complexPlaneInclL)) (complexPlaneProj (φ q)) := by
    have hM' : HasFDerivAt (φ' ∘ φ.symm) M (complexPlaneInclL (complexPlaneProj (φ q))) := by
      rw [complexPlaneInclL_apply, hincl]
      exact hM
    have h2 := complexPlaneProjL.hasFDerivAt.comp (complexPlaneProj (φ q))
      (hM'.comp (complexPlaneProj (φ q)) complexPlaneInclL.hasFDerivAt)
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp [planarPart, complexPlaneProjL_apply, complexPlaneInclL_apply]
  have hdetτ : (complexPlaneProjL.comp (M.comp complexPlaneInclL)).det =
      M (EuclideanSpace.single 1 1) 1 * M (EuclideanSpace.single 2 1) 2 -
        M (EuclideanSpace.single 2 1) 1 * M (EuclideanSpace.single 1 1) 2 := by
    have h1 : complexPlaneInclL 1 = EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [complexPlaneInclL]
    have hI : complexPlaneInclL Complex.I = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [complexPlaneInclL]
    rw [Complex.det_continuousLinearMap]
    simp [h1, hI, complexPlaneProjL]
  have hcontτ : ∀ᶠ z in 𝓝 (complexPlaneProj (φ q)),
      ContinuousAt (planarPart (φ' ∘ φ.symm)) z := by
    have hci := continuous_complexPlaneIncl
    have hcp := continuous_complexPlaneProj
    have h1 : ∀ᶠ z in 𝓝 (complexPlaneProj (φ q)), complexPlaneIncl z ∈ φ.target :=
      hci.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds (hincl.symm ▸ hpt))
    have h2 : ∀ᶠ z in 𝓝 (complexPlaneProj (φ q)), φ.symm (complexPlaneIncl z) ∈ φ'.source := by
      have hc : ContinuousAt (fun z => φ.symm (complexPlaneIncl z)) (complexPlaneProj (φ q)) :=
        ContinuousAt.comp (f := complexPlaneIncl) (g := φ.symm)
          (φ.continuousAt_symm (hincl.symm ▸ hpt)) hci.continuousAt
      refine hc.preimage_mem_nhds (φ'.open_source.mem_nhds ?_)
      rw [hincl, hsymm]
      exact hq'
    filter_upwards [h1, h2] with z hz hz'
    exact hcp.continuousAt.comp (ContinuousAt.comp (f := fun z => φ.symm (complexPlaneIncl z))
      (g := φ') (φ'.continuousAt hz')
      (ContinuousAt.comp (f := complexPlaneIncl) (g := φ.symm) (φ.continuousAt_symm hz)
        hci.continuousAt))
  -- the signs
  have hdet' := det_fderiv_chart_ne_zero hφ' hq'
  rw [hdetA', hdetM, ← hdetτ] at hdet'
  have ha : M (EuclideanSpace.single 0 1) 0 ≠ 0 := fun h => hdet' (by rw [h]; ring)
  have hd : (complexPlaneProjL.comp (M.comp complexPlaneInclL)).det ≠ 0 :=
    fun h => hdet' (by rw [h]; ring)
  have hsign : Complex.localSign (planarPart (φ' ∘ φ.symm)) (complexPlaneProj (φ q)) =
      (SignType.sign (complexPlaneProjL.comp (M.comp complexPlaneInclL)).det : ℝ) := by
    rcases lt_or_gt_of_ne hd with h | h
    · rw [Complex.localSign_eq_neg_one_of_hasFDerivAt hτ h, sign_neg h]
      simp
    · rw [Complex.localSign_eq_one_of_hasFDerivAt hτ hcontτ h, sign_pos h]
      simp
  rw [hsign, chartNormal, chartNormal, hgrad, hdetA', hdetM, ← hdetτ, norm_smul, sign_mul,
    sign_mul]
  generalize M (EuclideanSpace.single 0 1) 0 = a at ha ⊢
  generalize (complexPlaneProjL.comp (M.comp complexPlaneInclL)).det = d at hd ⊢
  generalize gradient (fun x => φ x 0) q = g
  generalize (fderiv ℝ φ q).det = D
  have h1 : (SignType.sign d : ℝ) * (SignType.sign d : ℝ) = 1 := by
    rcases lt_or_gt_of_ne hd with h | h
    · simp [sign_neg h]
    · simp [sign_pos h]
  have h2 : (SignType.sign a : ℝ) * a = ‖a‖ := by
    rw [Real.norm_eq_abs]
    exact sign_mul_self a
  have h4 : ‖a‖ * ‖a‖⁻¹ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.2 ha)
  simp only [smul_smul]
  congr 1
  push_cast
  rw [mul_inv]
  linear_combination (-((SignType.sign D : ℝ) * ‖g‖⁻¹ * (SignType.sign a : ℝ) * a * ‖a‖⁻¹)) * h1 +
    (-((SignType.sign D : ℝ) * ‖g‖⁻¹ * ‖a‖⁻¹)) * h2 + (-((SignType.sign D : ℝ) * ‖g‖⁻¹)) * h4

end Knot
