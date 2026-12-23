/-
Riemann maps of Jordan discs through the point at infinity.
-/
import Canon.Lemmas.Kleinian.Gluing.FiniteAreaCriterion
import Canon.Lemmas.Kleinian.JordanExtension
import Canon.Lemmas.Kleinian.Uniformisation.Dilatation

/-!
# Half-plane maps

A Jordan disc with the point at infinity on its boundary is the image of the upper half-plane
under a holomorphic bijection which extends to a homeomorphism of the closed half-plane of the
plane onto the closure and takes infinity to infinity.

## Main definitions and results

* `Kleinian.Gluing.IsHalfPlaneMap`: such maps.
* `Kleinian.Gluing.IsJordanDisc.compl_closure`: the other side of the curve.
* `Kleinian.Gluing.exists_isHalfPlaneMap`: their existence, starting from any Riemann map.
-/

open Set Filter Topology Hyperbolic Complex Kleinian.Uniformisation
open scoped MatrixGroups OnePoint UpperHalfPlane

noncomputable section

namespace Kleinian.Gluing

/-- The closed upper half of the plane. -/
def closedHalfPlane : Set ℂ :=
  {z | 0 ≤ z.im}

/-- The open half-plane lies in the closed one. -/
theorem mem_closedHalfPlane_of_pos {z : ℂ} (hz : 0 < z.im) : z ∈ closedHalfPlane :=
  show 0 ≤ z.im from hz.le

/-- The real line lies in the closed half-plane. -/
theorem ofReal_mem_closedHalfPlane (t : ℝ) : (t : ℂ) ∈ closedHalfPlane := by
  simp [closedHalfPlane]

/-- A holomorphic bijection of the upper half-plane onto a set of the plane, continuous and
injective up to the line and tending to infinity at infinity, with the line going onto the
frontier. -/
structure IsHalfPlaneMap (R : ℂ → ℂ) (W : Set ℂ) : Prop where
  /-- It is holomorphic. -/
  differentiableOn : DifferentiableOn ℂ R {z | 0 < z.im}
  /-- It is continuous up to the line. -/
  continuousOn : ContinuousOn R closedHalfPlane
  /-- It is injective up to the line. -/
  injOn : InjOn R closedHalfPlane
  /-- It goes to infinity at infinity. -/
  tendsto : Tendsto R (cocompact ℂ ⊓ 𝓟 closedHalfPlane) (cocompact ℂ)
  /-- The half-plane goes onto the set. -/
  image_upper : R '' {z | 0 < z.im} = W
  /-- The line goes onto the frontier. -/
  image_line : range (fun t : ℝ => R t) = frontier W

namespace IsHalfPlaneMap

variable {R : ℂ → ℂ} {W : Set ℂ}

/-- The set is open. -/
theorem isOpen (h : IsHalfPlaneMap R W) : IsOpen W :=
  h.image_upper ▸ (isDilatationOn_zero (isOpen_lt continuous_const continuous_im) h.differentiableOn
    (fun z hz => StableMappingClass.Moduli.deriv_ne_zero_of_injOn
      (isOpen_lt continuous_const continuous_im) h.differentiableOn
      (h.injOn.mono fun _ hw => mem_closedHalfPlane_of_pos hw) hz)
    (μ := 0) fun _ _ => rfl).isOpen_image (isOpen_lt continuous_const continuous_im)

/-- The closed half-plane goes onto the closure. -/
theorem image_closedHalfPlane (h : IsHalfPlaneMap R W) : R '' closedHalfPlane = closure W := by
  have e : closedHalfPlane = {z : ℂ | 0 < z.im} ∪ range ((↑) : ℝ → ℂ) := by
    ext z
    simp only [closedHalfPlane, mem_ofPred_eq, mem_union, mem_range]
    refine ⟨fun hz => hz.lt_or_eq.imp_right fun h0 => ⟨z.re, Complex.ext rfl (by simpa using h0)⟩,
      fun hz => hz.elim le_of_lt fun ⟨t, ht⟩ => by rw [← ht]; simp⟩
  rw [e, image_union, h.image_upper, ← range_comp, closure_eq_self_union_frontier,
    ← h.image_line]
  rfl

end IsHalfPlaneMap

/-- The other side of a Jordan disc is a Jordan disc with the same boundary. -/
theorem IsJordanDisc.compl_closure {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U) :
    IsJordanDisc (closure U)ᶜ ∧ frontier (closure U)ᶜ = frontier U := by
  obtain ⟨ψ, rfl⟩ := hU
  have hc : conjSphere '' ((↑) '' {z : ℂ | 0 < z.im}) = lowerSphere := by
    refine Subset.antisymm mapsTo_conjSphere_upper.image_subset fun x hx => ?_
    exact ⟨_, mapsTo_conjSphere_lower hx, conjSphere_conjSphere x⟩
  have he : (closure (ψ '' ((↑) '' {z : ℂ | 0 < z.im})))ᶜ = ψ '' lowerSphere := by
    rw [← ψ.image_closure, closure_coe_upper,
      show closedUpper = lowerSphereᶜ from Set.ext fun p => by
        induction p using OnePoint.rec <;> simp [infty_mem_closedUpper],
      ψ.image_compl, compl_compl]
  rw [he]
  refine ⟨⟨conjSphere.trans ψ, by rw [← hc, ← image_comp]; rfl⟩, ?_⟩
  rw [← ψ.image_frontier, ← ψ.image_frontier, ← hc, ← conjSphere.image_frontier,
    frontier_coe_upper]
  refine congrArg (ψ '' ·) ((image_congr fun x hx => ?_).trans (image_id _))
  refine conjSphere_eq_self ?_ ?_ <;> induction x using OnePoint.rec <;>
    first | exact infty_notMem_upperSphere | exact infty_notMem_lowerSphere | simp_all

/-- The real Möbius transformation taking `∞` to a given point of the completed line. -/
theorem exists_apply_infty_eq {y : OnePoint ℂ} (hy : y ∈ realCircle) :
    ∃ g : SL(2, ℝ), moebiusAtInfinity (Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) g) ∞ = y := by
  induction y using OnePoint.rec with
  | infty => exact ⟨1, by simp [moebiusAtInfinity_infty]⟩
  | coe z =>
    refine ⟨⟨!![z.re, -1; 1, 0], by simp [Matrix.det_fin_two]⟩, ?_⟩
    have hz : (z.re : ℂ) = z := Complex.ext rfl (by simpa using (coe_mem_realCircle.1 hy).symm)
    rw [moebiusAtInfinity_infty, if_neg]
    · show ((((z.re : ℝ) : ℂ) / ((1 : ℝ) : ℂ) : ℂ) : OnePoint ℂ) = _
      rw [ofReal_one, div_one, hz]
    · show ¬((1 : ℝ) : ℂ) = 0
      simp

/-- **Existence.**  A Jordan disc through infinity has a half-plane map which is a given Riemann
map composed with a real Möbius transformation on the right and a Möbius one on the left. -/
theorem exists_isHalfPlaneMap {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U)
    (hinf : (∞ : OnePoint ℂ) ∈ frontier U) {A : SL(2, ℂ)} {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h {z | 0 < z.im}) (hi : InjOn h {z | 0 < z.im})
    (him : ((↑) ∘ h) '' {z : ℂ | 0 < z.im} = moebiusAtInfinity A '' U) :
    ∃ (R : ℂ → ℂ) (W : Set ℂ) (g : SL(2, ℝ)), (↑) '' W = U ∧ IsHalfPlaneMap R W ∧
      ∀ z : ℍ, moebiusAtInfinity A (R z : OnePoint ℂ) = (h ↑(g • z) : OnePoint ℂ) := by
  set H : Set ℂ := {z | 0 < z.im}
  set m := moebiusHomeomorph A
  have hHo : IsOpen H := isOpen_lt continuous_const continuous_im
  have himg : ((↑) '' (h '' H) : Set (OnePoint ℂ)) = m '' U := by rw [← image_comp]; exact him
  have hmU : IsJordanDisc (m '' U) := by
    have := hU.sphereMap_image (moebius A)
    rwa [show sphereMap (moebius A) = m from funext (sphereMap_moebius A)] at this
  obtain ⟨F₀, hFc, hFi, hFh, hFJ, hFcl⟩ := exists_riemann_extension
    hmU.isSimpleClosedCurve_frontier (J := frontier (m '' U)) (W := h '' H)
    (by rw [← OnePoint.isOpen_image_coe, himg]; exact hmU.isOpen)
    (fun z hz hzJ => disjoint_left.1 (disjoint_frontier_iff_isOpen.2 hmU.isOpen) hzJ
      (himg ▸ mem_image_of_mem _ hz))
    (by rw [himg]) hd hi.bijOn_image
  obtain ⟨y, hy, hFy⟩ : ∃ y ∈ realCircle, F₀ y = m ∞ := by
    have : m ∞ ∈ F₀ '' realCircle := by
      rw [hFJ, ← m.image_frontier]
      exact mem_image_of_mem _ hinf
    obtain ⟨y, hy, hy'⟩ := this
    exact ⟨y, hy, hy'⟩
  obtain ⟨g, hg⟩ := exists_apply_infty_eq hy
  set N := moebiusHomeomorph (Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) g)
  have hden : ∀ z : ℍ, (g 1 0 : ℂ) * z + g 1 1 ≠ 0 := fun z =>
    UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) z
  have hNg : ∀ z : ℍ, N (z : ℂ) = ((g • z : ℍ) : ℂ) := fun z => by
    rw [moebiusHomeomorph_apply, moebiusAtInfinity_coe_div]
    · rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      simp
    · exact hden z
  have hNu : N '' ((↑) '' H) = ((↑) '' H) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, (g • (⟨z, hz⟩ : ℍ)).im_pos, (hNg ⟨z, hz⟩).symm⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨_, mem_image_of_mem _ (g⁻¹ • (⟨z, hz⟩ : ℍ)).im_pos, ?_⟩
      rw [hNg, smul_inv_smul]
  have hNc : N '' closedUpper = closedUpper := by
    rw [← closure_coe_upper, N.image_closure, hNu]
  set F : OnePoint ℂ → OnePoint ℂ := fun x => m.symm (F₀ (N x))
  have hNmaps : MapsTo N closedUpper closedUpper := fun x hx => hNc ▸ mem_image_of_mem N hx
  have hc : ContinuousOn F closedUpper :=
    m.symm.continuous.comp_continuousOn (hFc.comp N.continuous.continuousOn hNmaps)
  have hinj : InjOn F closedUpper := fun a ha b hb e =>
    N.injective (hFi (hNmaps ha) (hNmaps hb) (m.symm.injective e))
  have hF : F ∞ = ∞ := by
    show m.symm (F₀ (N ∞)) = ∞
    rw [moebiusHomeomorph_apply _ (∞ : OnePoint ℂ), hg, hFy, m.symm_apply_apply]
  have hmem : ∀ z : ℂ, z ∈ closedHalfPlane → (z : OnePoint ℂ) ∈ closedUpper := fun z hz =>
    coe_mem_closedUpper.2 hz
  set R : ℂ → ℂ := fun z => (F z).getD 0
  have hR : ∀ z ∈ closedHalfPlane, (R z : OnePoint ℂ) = F z := fun z hz => by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 fun e =>
      OnePoint.coe_ne_infty z (hinj (hmem z hz) infty_mem_closedUpper (e.trans hF.symm))
    rw [show R z = w by simp only [R, ← hw]; rfl, hw]
  set W : Set ℂ := R '' H
  have hRh : ∀ z : ℍ, moebiusAtInfinity A (R z : OnePoint ℂ) = (h ↑(g • z) : OnePoint ℂ) :=
    fun z => by
      rw [hR _ (mem_closedHalfPlane_of_pos z.im_pos), ← moebiusHomeomorph_apply]
      show m (m.symm (F₀ (N (z : ℂ)))) = _
      rw [m.apply_symm_apply, hNg, hFh _ (g • z).im_pos]
  have hWU : ((↑) '' W : Set (OnePoint ℂ)) = U := by
    have e1 : ((↑) '' W : Set (OnePoint ℂ)) = F '' ((↑) '' H) := by
      rw [image_image, image_image]
      exact image_congr fun z hz => hR z (mem_closedHalfPlane_of_pos hz)
    rw [e1, ← image_image (fun x => m.symm x) (fun x => F₀ (N x)), ← image_image F₀ N, hNu,
      show F₀ '' ((↑) '' H) = ((↑) '' (h '' H) : Set (OnePoint ℂ)) by
        rw [image_image, image_image]
        exact image_congr hFh, himg,
      ← image_comp, show (fun x => m.symm x) ∘ m = id from funext m.symm_apply_apply, image_id]
  have hcont : ContinuousOn R closedHalfPlane := by
    rw [continuousOn_iff_continuous_domRestrict,
      OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
    exact (hc.comp_continuous (OnePoint.continuous_coe.comp continuous_subtype_val)
      fun z => hmem _ z.2).congr fun z => (hR _ z.2).symm
  refine ⟨R, W, g, hWU, ⟨?_, hcont, fun a ha b hb e => OnePoint.coe_injective
    (hinj (hmem a ha) (hmem b hb) (by rw [← hR a ha, e, hR b hb])), ?_, rfl, ?_⟩, hRh⟩
  · -- holomorphic: a fractional linear map of `h ∘ g`
    set φ : ℂ → ℂ := fun z => (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)
    have hφ : DifferentiableOn ℂ φ H :=
      ((differentiableOn_id.const_mul _).add_const _).div
        ((differentiableOn_id.const_mul _).add_const _) fun z hz => hden ⟨z, hz⟩
    have hφg : ∀ z : ℍ, φ z = ↑(g • z) := fun z => by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      rfl
    have hφm : MapsTo φ H H := fun z hz => by
      rw [show φ z = _ from hφg ⟨z, hz⟩]
      exact (g • (⟨z, hz⟩ : ℍ)).im_pos
    have hval : ∀ z ∈ H, (R z : OnePoint ℂ) = moebiusAtInfinity A⁻¹ (h (φ z) : OnePoint ℂ) :=
      fun z hz => by
        rw [show φ z = _ from hφg ⟨z, hz⟩, ← hRh ⟨z, hz⟩, moebiusAtInfinity_inv_apply]
    have hne : ∀ z ∈ H, A⁻¹ 1 0 * h (φ z) + A⁻¹ 1 1 ≠ 0 := fun z hz h0 =>
      OnePoint.coe_ne_infty (R z) ((hval z hz).trans (moebiusAtInfinity_coe_pole h0))
    refine DifferentiableOn.congr ?_ fun z hz => OnePoint.coe_injective
      ((hval z hz).trans (moebiusAtInfinity_coe_div (hne z hz)))
    exact (((hd.comp hφ hφm).const_mul _).add_const _).div
      (((hd.comp hφ hφm).const_mul _).add_const _) hne
  · rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]
    have h1 : Tendsto F (𝓝[closedUpper] ∞) (𝓝 ∞) := by
      have := hc ∞ infty_mem_closedUpper
      rwa [ContinuousWithinAt, hF] at this
    refine (h1.comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_comap.mono_left inf_le_left, ?_⟩)).congr' ?_
    · exact mem_inf_of_right fun z hz => hmem z hz
    · exact mem_inf_of_right fun z hz => (hR z hz).symm
  · have hfr : frontier W = ((↑) : ℂ → OnePoint ℂ) ⁻¹' frontier U := by
      rw [← hWU, OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_frontier_eq_frontier_preimage
        OnePoint.continuous_coe, OnePoint.coe_injective.preimage_image]
    have hNr : N '' realCircle = realCircle := by
      rw [← frontier_coe_upper, N.image_frontier, hNu]
    have hFr : F '' realCircle = frontier U := by
      rw [← image_image (fun x => m.symm x) (fun x => F₀ (N x)), ← image_image F₀ N, hNr, hFJ,
        ← m.image_frontier, ← image_comp,
        show (fun x => m.symm x) ∘ m = id from funext m.symm_apply_apply, image_id]
    rw [hfr, ← hFr]
    ext w
    simp only [mem_range, mem_preimage, mem_image]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(t : ℂ), by simp, (hR _ (ofReal_mem_closedHalfPlane t)).symm⟩
    · rintro ⟨x, hx, hxw⟩
      induction x using OnePoint.rec with
      | infty => exact absurd (hF.symm.trans hxw).symm (OnePoint.coe_ne_infty w)
      | coe z =>
        refine ⟨z.re, OnePoint.coe_injective ?_⟩
        rw [hR _ (ofReal_mem_closedHalfPlane _), ← hxw,
          show ((z.re : ℂ)) = z from Complex.ext rfl (by simpa using (coe_mem_realCircle.1 hx).symm)]

end Kleinian.Gluing
