/-
Smooth maps of the half-plane to a Riemann surface become holomorphic after a homeomorphism.
-/
import Canon.Lemmas.Kleinian.Uniformisation.HalfPlaneAutomorphism
import Canon.Lemmas.Kleinian.Uniformisation.Uniformised.Symmetric
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane

/-!
# Holomorphic maps from smooth ones

A smooth map of the upper half-plane to a Riemann surface that keeps the sense of rotation has a
dilatation, which does not depend on the coordinate of the surface.  If the map is invariant under
a cocompact group of Möbius transformations, the dilatation is bounded by a number less than one,
and a homeomorphism of the half-plane with that dilatation makes the map holomorphic.

## Main definitions

* `UnitaryBundles.surfaceDilatation`: the dilatation of a map to a Riemann surface.

## Main results

* `UnitaryBundles.exists_homeomorph_holomorphic`
-/

open Complex Filter Kleinian.Uniformisation Set StableMappingClass.Moduli Topology
open UpperHalfPlane hiding I
open scoped ComplexConjugate ContDiff Manifold MatrixGroups

noncomputable section

namespace UnitaryBundles

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- Changes of coordinates are holomorphic with non-zero derivative. -/
theorem differentiableAt_coordChange {φ ψ : OpenPartialHomeomorph Y ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) {y : Y}
    (hy : y ∈ φ.source) (hy' : y ∈ ψ.source) :
    DifferentiableAt ℂ (ψ ∘ φ.symm) (φ y) ∧ deriv (ψ ∘ φ.symm) (φ y) ≠ 0 := by
  have key {φ ψ : OpenPartialHomeomorph Y ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y)
      (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hy : y ∈ φ.source) (hy' : y ∈ ψ.source) :
      DifferentiableAt ℂ (ψ ∘ φ.symm) (φ y) := by
    refine ((ContMDiffAt.comp (φ y) ?_ (contMDiffAt_symm_of_mem_maximalAtlas hφ
      (φ.map_source hy))).mdifferentiableAt (by simp)).differentiableAt
    rw [φ.left_inv hy]
    exact contMDiffAt_of_mem_maximalAtlas hψ hy'
  refine ⟨key hφ hψ hy hy', fun h => ?_⟩
  have h1 : (φ ∘ ψ.symm) ∘ (ψ ∘ φ.symm) =ᶠ[𝓝 (φ y)] id := by
    have h2 : φ.target ∩ φ.symm ⁻¹' ψ.source ∈ 𝓝 (φ y) :=
      (φ.isOpen_inter_preimage_symm ψ.open_source).mem_nhds
        ⟨φ.map_source hy, by rwa [mem_preimage, φ.left_inv hy]⟩
    filter_upwards [h2] with w hw
    simp [ψ.left_inv hw.2, φ.right_inv hw.1]
  have h2 := h1.deriv_eq
  have h3 : (ψ ∘ φ.symm) (φ y) = ψ y := congrArg ψ (φ.left_inv hy)
  rw [deriv_comp _ (h3 ▸ key hψ hφ hy' hy) (key hφ hψ hy hy'), h, mul_zero, deriv_id] at h2
  exact zero_ne_one h2

/-- The dilatation of a map of the plane to a Riemann surface. -/
def surfaceDilatation (p : ℂ → Y) (z : ℂ) : ℂ := dilatation (chartAt ℂ (p z) ∘ p) z

variable [IsManifold 𝓘(ℂ) ω Y] {p : ℂ → Y} {U : Set ℂ}

/-- A smooth map to a Riemann surface that keeps the sense of rotation has its dilatation in every
coordinate. -/
theorem isDilatationOn_chart (hU : IsOpen U) (hp : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p U)
    (hpos : ∀ z ∈ U, 0 < (fderiv ℝ (chartAt ℂ (p z) ∘ p) z).det) (y : Y) :
    IsOpen (U ∩ p ⁻¹' (chartAt ℂ y).source) ∧
      ContDiffOn ℝ ∞ (chartAt ℂ y ∘ p) (U ∩ p ⁻¹' (chartAt ℂ y).source) ∧
        IsDilatationOn (surfaceDilatation p) (chartAt ℂ y ∘ p)
          (U ∩ p ⁻¹' (chartAt ℂ y).source) := by
  have hs {y : Y} : ContDiffOn ℝ ∞ (chartAt ℂ y ∘ p) (U ∩ p ⁻¹' (chartAt ℂ y).source) :=
    fun z hz => ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞)
      (IsManifold.chart_mem_maximalAtlas y) hz.2).comp z
        (hp.contMDiffAt (hU.mem_nhds hz.1))).contDiffAt.contDiffWithinAt
  have ho {y : Y} : IsOpen (U ∩ p ⁻¹' (chartAt ℂ y).source) :=
    hp.continuousOn.isOpen_inter_preimage hU (chartAt ℂ y).open_source
  have hw {z : ℂ} (hz : z ∈ U ∩ p ⁻¹' (chartAt ℂ y).source) : ∃ c : ℂ, c ≠ 0 ∧
      wirtinger (chartAt ℂ y ∘ p) z = c * wirtinger (chartAt ℂ (p z) ∘ p) z ∧
        wirtingerBar (chartAt ℂ y ∘ p) z = c * wirtingerBar (chartAt ℂ (p z) ∘ p) z := by
    have hy := mem_chart_source ℂ (p z)
    obtain ⟨h1, h2⟩ := differentiableAt_coordChange (IsManifold.chart_mem_maximalAtlas (p z))
      (IsManifold.chart_mem_maximalAtlas y) hy hz.2
    have h3 : chartAt ℂ y ∘ p =ᶠ[𝓝 z]
        (chartAt ℂ y ∘ (chartAt ℂ (p z)).symm) ∘ (chartAt ℂ (p z) ∘ p) := by
      filter_upwards [ho.mem_nhds (⟨hz.1, hy⟩ : z ∈ U ∩ p ⁻¹' (chartAt ℂ (p z)).source)] with w hw
      simp [(chartAt ℂ (p z)).left_inv hw.2]
    obtain ⟨h4, h5⟩ := wirtinger_comp_left
      ((hs.contDiffAt (ho.mem_nhds ⟨hz.1, hy⟩)).differentiableAt (by simp)) h1
    exact ⟨_, h2, (wirtinger_congr h3).1.trans h4, (wirtinger_congr h3).2.trans h5⟩
  refine ⟨ho, hs, hs.of_le (by simp), fun z hz => ?_, fun z hz => ?_⟩ <;>
    obtain ⟨c, hc, h1, h2⟩ := hw hz <;> have h3 := hpos z hz.1 <;> rw [det_fderiv, sub_pos] at h3
  · rw [h1, h2, map_mul, map_mul]
    exact mul_lt_mul_of_pos_left h3 (normSq_pos.2 hc)
  · rw [h1, h2, surfaceDilatation, dilatation]
    field_simp [wirtinger_ne_zero_of_normSq_lt h3]

/-- The dilatation is smooth. -/
theorem contDiffOn_surfaceDilatation (hU : IsOpen U) (hp : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p U)
    (hpos : ∀ z ∈ U, 0 < (fderiv ℝ (chartAt ℂ (p z) ∘ p) z).det) :
    ContDiffOn ℝ ∞ (surfaceDilatation p) U := fun z hz => by
  obtain ⟨ho, hs, hd⟩ := isDilatationOn_chart hU hp hpos (p z)
  have h := contDiffOn_wirtinger ho hs
  exact (((h.2.mul (h.1.inv fun w hw => hd.wirtinger_ne_zero hw)).congr fun w hw =>
    (hd.eq_dilatation hw).trans (div_eq_mul_inv _ _)).contDiffAt
      (ho.mem_nhds ⟨hz, mem_chart_source ℂ (p z)⟩)).contDiffWithinAt

/-- Along a holomorphic change of variable that keeps the map the dilatation is invariant. -/
theorem surfaceDilatation_comp (hU : IsOpen U) (hp : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p U)
    (hpos : ∀ z ∈ U, 0 < (fderiv ℝ (chartAt ℂ (p z) ∘ p) z).det) {γ : ℂ → ℂ}
    (hγ : DifferentiableOn ℂ γ U) (hm : MapsTo γ U U) (h : ∀ z ∈ U, p (γ z) = p z) {z : ℂ}
    (hz : z ∈ U) (h0 : deriv γ z ≠ 0) :
    surfaceDilatation p (γ z) * conj (deriv γ z) = surfaceDilatation p z * deriv γ z := by
  obtain ⟨ho, hs, hd⟩ := isDilatationOn_chart hU hp hpos (p z)
  have hz' : γ z ∈ U ∩ p ⁻¹' (chartAt ℂ (p z)).source :=
    ⟨hm hz, by rw [mem_preimage, h z hz]; exact mem_chart_source ℂ (p z)⟩
  obtain ⟨h1, h2⟩ := wirtinger_comp_right (hd.differentiableAt ho hz')
    (hγ.differentiableAt (hU.mem_nhds hz))
  have h3 : (chartAt ℂ (p z) ∘ p) ∘ γ =ᶠ[𝓝 z] chartAt ℂ (p z) ∘ p := by
    filter_upwards [hU.mem_nhds hz] with w hw using congrArg (chartAt ℂ (p z)) (h w hw)
  rw [(wirtinger_congr h3).1] at h1
  rw [(wirtinger_congr h3).2] at h2
  rw [hd.eq_dilatation hz', hd.eq_dilatation ⟨hz, mem_chart_source ℂ (p z)⟩, dilatation, dilatation,
    h1, h2]
  field_simp [hd.wirtinger_ne_zero hz']

/-- **Uniformisation.**  A smooth map of the upper half-plane to a Riemann surface which keeps the
sense of rotation and is invariant under a cocompact group of Möbius transformations becomes
holomorphic after a homeomorphism of the half-plane, which conjugates these transformations to
Möbius transformations. -/
theorem exists_homeomorph_holomorphic (hp : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p {z | 0 < z.im})
    (hpos : ∀ z : ℂ, 0 < z.im → 0 < (fderiv ℝ (chartAt ℂ (p z) ∘ p) z).det) {K : Set ℍ}
    (hK : IsCompact K)
    (hcov : ∀ z : ℍ, ∃ M : SL(2, ℝ), (∀ u : ℍ, p ↑(M • u) = p u) ∧ M • z ∈ K) :
    ∃ Φ : ℍ ≃ₜ ℍ,
      (∀ z : ℍ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w => p (Φ.symm (ofComplex w))) z) ∧
        ∀ M : SL(2, ℝ), (∀ u : ℍ, p ↑(M • u) = p u) →
          ∃ N : SL(2, ℝ), ∀ u : ℍ, N • u = Φ (M • Φ.symm u) := by
  set U : Set ℂ := {z | 0 < z.im}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_im
  have hUo : U ⊆ offLine := fun w hw => (show 0 < w.im from hw).ne'
  set μ := surfaceDilatation p
  -- the Möbius transformations as maps of the plane
  let γ (M : SL(2, ℝ)) (w : ℂ) : ℂ := (M • ofComplex w : ℍ)
  have hγ (M : SL(2, ℝ)) : DifferentiableOn ℂ (γ M) U := mdifferentiable_iff.1
    (mdifferentiable_coe.comp (mdifferentiable_smul (g := (M : GL (Fin 2) ℝ)) (by simp)))
  have hγm (M : SL(2, ℝ)) : MapsTo (γ M) U U := fun w _ => (M • ofComplex w).im_pos
  have hγi (M : SL(2, ℝ)) : EqOn (γ M⁻¹ ∘ γ M) id U := fun w hw => by
    simp [γ, ofComplex_apply_of_im_pos hw]
  have hγ' (M : SL(2, ℝ)) : ∀ z ∈ U, deriv (γ M) z ≠ 0 := fun z hz h0 => by
    have h1 := ((hγi M).eventuallyEq_of_mem (hU.mem_nhds hz)).deriv_eq
    rw [deriv_comp _ ((hγ M⁻¹).differentiableAt (hU.mem_nhds (hγm M hz)))
      ((hγ M).differentiableAt (hU.mem_nhds hz)), h0, mul_zero, deriv_id] at h1
    exact zero_ne_one h1
  have hμγ (M : SL(2, ℝ)) (hM : ∀ u : ℍ, p ↑(M • u) = p u) : ∀ z ∈ U,
      μ (γ M z) * conj (deriv (γ M) z) = μ z * deriv (γ M) z := fun z hz =>
    surfaceDilatation_comp hU hp hpos (hγ M) (hγm M) (fun w hw => by
      simpa [γ, ofComplex_apply_of_im_pos hw] using hM ⟨w, hw⟩) hz (hγ' M z hz)
  -- the homeomorphism with the dilatation of `p`
  have hμ := contDiffOn_surfaceDilatation hU hp hpos
  obtain ⟨k, -, hk1, hk⟩ := exists_norm_le_of_compact_orbits hμ.continuousOn
    (fun w hw => (isDilatationOn_chart hU hp hpos (p w)).2.2.norm_lt_one
      ⟨hw, mem_chart_source ℂ (p w)⟩)
    (hK.image continuous_coe) (image_subset_iff.2 fun u _ => u.im_pos) fun w hw => by
      obtain ⟨M, hM, h⟩ := hcov ⟨w, hw⟩
      refine ⟨_, mem_image_of_mem _ h, ?_⟩
      rw [← ofComplex_apply_of_im_pos hw]
      exact (norm_eq_of_invariant (hγ' M w hw) (hμγ M hM w hw)).symm
  obtain ⟨h, -, -, hs, hh, -, him⟩ := exists_symmetric_lineSolution hk1
    (contDiffOn_symmetricExtension hμ) (fun z hz => norm_symmetricExtension_le hk hz)
    fun z hz => symmetricExtension_conj μ hz
  have hhU : IsDilatationOn μ h U := (hh.mono hUo).congr fun v hv => if_pos hv
  have him' (z : ℍ) : 0 < (h.symm z).im := (him _).1 (by simpa using z.im_pos)
  let Φ : ℍ ≃ₜ ℍ :=
    { toFun z := ⟨h z, (him z).2 z.im_pos⟩
      invFun z := ⟨h.symm z, him' z⟩
      left_inv z := UpperHalfPlane.ext (h.symm_apply_apply _)
      right_inv z := UpperHalfPlane.ext (h.apply_symm_apply _)
      continuous_toFun := continuous_induced_rng.2 (h.continuous.comp continuous_coe)
      continuous_invFun := continuous_induced_rng.2 (h.symm.continuous.comp continuous_coe) }
  refine ⟨Φ, fun z => ?_, fun M hM => ?_⟩
  · obtain ⟨ho, -, hd⟩ := isDilatationOn_chart hU hp hpos (p (h.symm z))
    set φ := chartAt ℂ (p (h.symm z))
    have hz : h.symm z ∈ U ∩ p ⁻¹' φ.source := ⟨him' z, mem_chart_source ℂ _⟩
    have h1 := ((hhU.mono inter_subset_left).differentiableAt_of_eventuallyEq_comp hd ho hz
      (k := φ ∘ p ∘ h.symm) (Eventually.of_forall fun v => by simp)).1
    rw [h.apply_symm_apply] at h1
    refine ((((contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω)
      (IsManifold.chart_mem_maximalAtlas _) (φ.map_source hz.2)).mdifferentiableAt (by simp)).comp
        (z : ℂ) h1.mdifferentiableAt)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds z.im_pos, (ho.preimage h.symm.continuous).mem_nhds hz] with v hv hv'
    simpa [Φ, ofComplex_apply_of_im_pos hv] using (φ.left_inv hv'.2).symm
  · have hG (M : SL(2, ℝ)) (hM : ∀ u : ℍ, p ↑(M • u) = p u) :
        DifferentiableOn ℂ (fun v => (Φ (M • Φ.symm (ofComplex v)) : ℂ)) U := by
      refine ((hhU.differentiableOn_comp_symm h (hhU.comp_right hU hU (hγ M) (hγ' M) (hγm M)
        (hμγ M hM)) hU).1.mono fun v hv => ⟨h.symm v, him' ⟨v, hv⟩, h.apply_symm_apply v⟩).congr
          fun v hv => ?_
      simp [Φ, γ, ofComplex_apply_of_im_pos hv, ofComplex_apply_of_im_pos (him' ⟨v, hv⟩)]
    obtain ⟨N, hN⟩ := exists_smul_eq_of_differentiableOn
      ((Φ.symm.toEquiv.trans (MulAction.toPerm M)).trans Φ.toEquiv) (hG M hM)
      (hG M⁻¹ fun u => by rw [← hM, smul_inv_smul])
    exact ⟨N, fun u => (hN u).symm⟩

end UnitaryBundles
