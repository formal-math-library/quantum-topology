/-
Attracting fixed points are dense on the boundaries of the discs of gluing data.
-/
import Canon.Lemmas.Kleinian.ConicalCriterion
import Canon.Lemmas.Kleinian.Gluing.AttractingPoints
import Canon.Lemmas.Kleinian.Gluing.CylinderPeriod
import Canon.Lemmas.Kleinian.Uniformisation.HalfPlaneAutomorphism
import Canon.Lemmas.Kleinian.Uniformisation.JordanDomain
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Attracting fixed points on the boundary of a disc of finite area

Read in the half-plane of a Riemann map, a disc modulo its stabiliser has finite hyperbolic area,
whereas every neighbourhood of a real point has infinite area.  So infinitely many elements of the
stabiliser return each neighbourhood of a boundary point of the disc, and the convergence property
gives attracting fixed points there.

## Main results

* `Kleinian.Gluing.infinite_setOf_returns`: infinitely many returns;
* `Kleinian.Gluing.GluingData.IsValid.frontier_subset_closure_attracting`: the boundary of each disc
  is in the closure of the attracting points of its stabiliser.
-/

open Set Filter Topology Hyperbolic Complex MeasureTheory Kleinian.Uniformisation
open scoped MatrixGroups ENNReal UpperHalfPlane

noncomputable section

namespace Kleinian.Gluing

/-- The boundary of a Jordan disc is a simple closed curve. -/
theorem IsJordanDisc.isSimpleClosedCurve_frontier {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U) :
    Surface.IsSimpleClosedCurve (frontier U) := by
  obtain ⟨ψ, rfl⟩ := hU
  let e := (Uniformisation.sphereMoebius Uniformisation.cayley).symm.trans ψ
  refine ⟨fun z => e ((z : ℂ) : OnePoint ℂ), e.isEmbedding.comp
    (OnePoint.isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal), ?_⟩
  rw [← ψ.image_frontier, Uniformisation.frontier_coe_upper, show Uniformisation.realCircle =
    (Uniformisation.sphereMoebius Uniformisation.cayley).symm ''
      ((↑) '' Metric.sphere (0 : ℂ) 1) by
    rw [← Uniformisation.image_cayley_realCircle, ← image_comp]; simp, ← image_comp, ← image_comp]
  ext x
  simp only [mem_range, mem_image, mem_sphere_zero_iff_norm, Function.comp_apply, e,
    Homeomorph.trans_apply]
  exact ⟨fun ⟨z, hz⟩ => ⟨z, z.norm_coe, hz⟩,
    fun ⟨z, hz, h⟩ => ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, h⟩⟩

/-- The image of a Jordan disc by an isometry is a Jordan disc. -/
theorem IsJordanDisc.sphereMap_image {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U)
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) : IsJordanDisc (sphereMap g '' U) := by
  obtain ⟨ψ, rfl⟩ := hU
  exact ⟨ψ.trans (sphereHomeomorph g), by rw [← image_comp]; rfl⟩

/-- The neighbourhood of a real point in the upper half-plane has infinite area. -/
theorem volume_setOf_dist_lt_eq_top (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    volume {z : ℍ | dist (z : ℂ) x < ε} = ∞ := by
  -- discs of radius `r` centred at height `2 r`, for `r` in a geometric progression
  set r : ℕ → ℝ := fun k => ε / 4 * (1 / 8) ^ k with hr
  set c : ℕ → ℂ := fun k => x + (2 * r k : ℝ) * I with hc
  have hr0 : ∀ k, 0 < r k := fun k => by positivity
  have hrε : ∀ k, r k ≤ ε / 4 := fun k => by
    simpa [hr] using mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ ε / 4)
      (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num) : ((1 : ℝ) / 8) ^ k ≤ 1)
  have him : ∀ k, ∀ z ∈ Metric.ball (c k) (r k), r k < z.im ∧ z.im < 3 * r k := fun k z hz => by
    have h := (Complex.abs_im_le_norm (z - c k)).trans_lt (mem_ball_iff_norm.1 hz)
    have hci : (c k).im = 2 * r k := by simp [hc]
    rw [sub_im, hci, abs_lt] at h
    constructor <;> linarith
  set S : ℕ → Set ℍ := fun k => UpperHalfPlane.coe ⁻¹' Metric.ball (c k) (r k)
  have hsub : ∀ k, S k ⊆ {z : ℍ | dist (z : ℂ) x < ε} := fun k z hz => by
    have h1 : dist (c k) (x : ℂ) = 2 * r k := by
      simp [hc, abs_of_pos (hr0 k)]
    calc dist (z : ℂ) x ≤ dist (z : ℂ) (c k) + dist (c k) (x : ℂ) := dist_triangle _ _ _
      _ < ε := by linarith [Metric.mem_ball.1 hz, hrε k]
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
    refine disjoint_left.2 fun z hzi hzj => ?_
    have h1 := (him i _ hzi).1
    have h2 := (him j _ hzj).2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have h3 : r (i + d + 1) ≤ r i / 8 := by
      simp only [hr, pow_succ, pow_add]
      have hd : ((1 : ℝ) / 8) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hpos : 0 ≤ ε / 4 * (1 / 8) ^ i := by positivity
      nlinarith
    linarith [hr0 i]
  have hvol : ∀ k, ENNReal.ofReal (Real.pi / 9) ≤ volume (S k) := fun k => by
    have hcoe : UpperHalfPlane.coe '' S k = Metric.ball (c k) (r k) :=
      image_preimage_eq_of_subset fun z hz => ⟨⟨z, (hr0 k).trans (him k z hz).1⟩, rfl⟩
    rw [UpperHalfPlane.volume_eq_lintegral, hcoe]
    refine le_trans ?_ (setLIntegral_mono' measurableSet_ball
      (f := fun _ => ENNReal.ofReal (1 / (9 * r k ^ 2))) fun z hz => ?_)
    · rw [setLIntegral_const, Complex.volume_ball, ← ENNReal.ofReal_pow (hr0 k).le,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have := (hr0 k).ne'
      simp
      field_simp
    · obtain ⟨h1, h2⟩ := him k z hz
      have hz0 : 0 < z.im := (hr0 k).trans h1
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      push_cast
      rw [Real.norm_eq_abs, abs_of_pos hz0, div_pow, one_pow]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  refine eq_top_iff.2 ?_
  calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, ENNReal.ofReal (Real.pi / 9) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (by simp [Real.pi_pos])).symm
    _ ≤ ∑' k, volume (S k) := ENNReal.tsum_le_tsum hvol
    _ = volume (⋃ k, S k) := (measure_iUnion hdisj fun k =>
        UpperHalfPlane.measurable_coe measurableSet_ball).symm
    _ ≤ _ := measure_mono (iUnion_subset hsub)

/-- A map that a Möbius transformation carries into the image of an injective holomorphic map of
the upper half-plane lifts to a holomorphic map into the half-plane. -/
theorem exists_pullback {h f : ℂ → ℂ} (hd : DifferentiableOn ℂ h {z | 0 < z.im})
    (hi : InjOn h {z | 0 < z.im}) (hf : DifferentiableOn ℂ f {z | 0 < z.im}) {M : SL(2, ℂ)}
    (hM : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity M (f z : OnePoint ℂ) ∈
      ((↑) '' (h '' {z | 0 < z.im}) : Set (OnePoint ℂ))) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ {z | 0 < z.im} ∧ MapsTo φ {z | 0 < z.im} {z | 0 < z.im} ∧
      ∀ z : ℂ, 0 < z.im → ((h (φ z) : ℂ) : OnePoint ℂ) = moebiusAtInfinity M (f z : OnePoint ℂ) := by
  set H : Set ℂ := {z | 0 < z.im}
  let fr : ℂ → ℂ := fun w => (M 0 0 * w + M 0 1) / (M 1 0 * w + M 1 1)
  have hne : ∀ z ∈ H, M 1 0 * f z + M 1 1 ≠ 0 := fun z hz h0 => by
    obtain ⟨u, -, hu⟩ := hM z hz
    rw [moebiusAtInfinity_coe_pole h0] at hu
    exact OnePoint.coe_ne_infty u hu
  have hmem : ∀ z ∈ H, fr (f z) ∈ h '' H := fun z hz => by
    obtain ⟨u, hu, hu'⟩ := hM z hz
    rw [moebiusAtInfinity_coe_div (hne z hz)] at hu'
    rw [show fr (f z) = u from (OnePoint.coe_injective hu').symm]
    exact hu
  refine ⟨fun z => Function.invFunOn h H (fr (f z)), ?_, fun z hz =>
    Function.invFunOn_mem (hmem z hz), fun z hz => ?_⟩
  · refine (differentiableOn_invFunOn (isOpen_lt continuous_const continuous_im) hd hi).comp ?_
      fun z hz => hmem z hz
    exact ((hf.const_mul _).add_const _).div ((hf.const_mul _).add_const _) hne
  · rw [Function.invFunOn_eq (hmem z hz), moebiusAtInfinity_coe_div (hne z hz)]

/-- Holomorphic bijections of the upper half-plane onto sets of which a Möbius transformation
takes one to the other differ by a real Möbius transformation. -/
theorem exists_smul_eq_of_image_eq {R f : ℂ → ℂ} (hR : DifferentiableOn ℂ R {z | 0 < z.im})
    (hRi : InjOn R {z | 0 < z.im}) (hf : DifferentiableOn ℂ f {z | 0 < z.im})
    (hfi : InjOn f {z | 0 < z.im}) {M : SL(2, ℂ)}
    (hM : moebiusAtInfinity M '' ((↑) '' (f '' {z | 0 < z.im})) =
      ((↑) '' (R '' {z | 0 < z.im}))) :
    ∃ x : SL(2, ℝ), ∀ z : ℍ,
      (R ↑(x • z) : OnePoint ℂ) = moebiusAtInfinity M (f z : OnePoint ℂ) := by
  obtain ⟨φ, hd1, hφ, h1⟩ := exists_pullback hR hRi hf (M := M) fun z hz =>
    hM.subset (mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem f hz)))
  obtain ⟨φ', hd2, hφ', h2⟩ := exists_pullback hf hfi hR (M := M⁻¹) fun z hz => by
    obtain ⟨u, hu, hu'⟩ := hM.ge (mem_image_of_mem _ (mem_image_of_mem R hz))
    rwa [← hu', moebiusAtInfinity_inv_apply]
  let G : ℍ ≃ ℍ :=
    { toFun := fun z => ⟨φ z, hφ z.im_pos⟩
      invFun := fun z => ⟨φ' z, hφ' z.im_pos⟩
      left_inv := fun z => UpperHalfPlane.ext (hfi (hφ' (hφ z.im_pos)) z.im_pos
        (OnePoint.coe_injective (by
          rw [h2 _ (hφ z.im_pos), h1 _ z.im_pos, moebiusAtInfinity_inv_apply])))
      right_inv := fun z => UpperHalfPlane.ext (hRi (hφ (hφ' z.im_pos)) z.im_pos
        (OnePoint.coe_injective (by
          rw [h1 _ (hφ' z.im_pos), h2 _ z.im_pos, moebiusAtInfinity_apply_inv]))) }
  obtain ⟨x, hx⟩ := exists_smul_eq_of_differentiableOn G
    (hd1.congr fun z hz => by
      show φ (UpperHalfPlane.ofComplex z : ℂ) = _
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz])
    (hd2.congr fun z hz => by
      show φ' (UpperHalfPlane.ofComplex z : ℂ) = _
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz])
  exact ⟨x, fun z => by rw [← hx z]; exact h1 z z.im_pos⟩

/-- **Infinitely many returns**: in a disc of finite area every open set that meets the boundary
meets infinitely many of its translates inside the disc. -/
theorem infinite_setOf_returns {G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hG : DiscreteTopology (G.comap moebius)) {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U)
    (hfa : HasFiniteArea G U) {O : Set (OnePoint ℂ)} (hO : IsOpen O)
    (hOU : (O ∩ frontier U).Nonempty) :
    {γ : SL(2, ℂ) | γ ∈ (G ⊓ setStabiliser U).comap moebius ∧
      (moebiusAtInfinity γ '' (O ∩ U) ∩ (O ∩ U)).Nonempty}.Infinite := by
  intro hfin
  obtain ⟨A, h, D, hd, hi, him, hDsub, hDm, hDfin, hcov⟩ := hfa
  set H : Set ℂ := {z | 0 < z.im}
  set m := moebiusAtInfinity A
  have hmU : IsJordanDisc (m '' U) := by
    have := hU.sphereMap_image (moebius A)
    rwa [show sphereMap (moebius A) = m from funext (sphereMap_moebius A)] at this
  have himg : ((↑) '' (h '' H) : Set (OnePoint ℂ)) = m '' U := by rw [← image_comp]; exact him
  have hWo : IsOpen (h '' H) := by
    rw [← OnePoint.isOpen_image_coe, himg]
    exact hmU.isOpen
  obtain ⟨F, hFc, -, hFh, hFJ, -⟩ := exists_riemann_extension hmU.isSimpleClosedCurve_frontier
    hWo (fun z hz hzJ => disjoint_left.1 (disjoint_frontier_iff_isOpen.2 hmU.isOpen) hzJ
      (himg ▸ mem_image_of_mem _ hz))
    (by rw [himg]) hd hi.bijOn_image
  have hO' : IsOpen (m '' O) := (moebiusHomeomorph A).isOpenMap _ hO
  obtain ⟨y, hy, hFy⟩ : ∃ y ∈ realCircle, F y ∈ m '' O := by
    obtain ⟨u, hu, hu'⟩ := hOU
    have : m u ∈ F '' realCircle := by
      rw [hFJ, show m = moebiusHomeomorph A from rfl, ← Homeomorph.image_frontier]
      exact mem_image_of_mem _ hu'
    obtain ⟨y, hy, hy'⟩ := this
    exact ⟨y, hy, hy' ▸ mem_image_of_mem m hu⟩
  obtain ⟨V, hV, hVF⟩ := _root_.continuousOn_iff'.1 hFc _ hO'
  have hyV : y ∈ V := ((Set.ext_iff.1 hVF y).1 ⟨hFy, by
    rw [← closure_coe_upper]
    exact frontier_subset_closure (frontier_coe_upper.symm ▸ hy)⟩).1
  obtain ⟨x, hx⟩ : ∃ x : ℝ, ((x : ℂ) : OnePoint ℂ) ∈ V := by
    induction y using OnePoint.rec with
    | infty =>
      have ht : Tendsto (fun t : ℝ => ((t : ℂ) : OnePoint ℂ)) atTop (𝓝 (OnePoint.infty : OnePoint ℂ)) := by
        refine OnePoint.tendsto_coe_infty.comp ?_
        rw [coclosedCompact_eq_cocompact]
        exact Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact.mono_left
          atTop_le_cocompact
      exact (ht.eventually_mem (hV.mem_nhds hyV)).exists
    | coe z => exact ⟨z.re, by rwa [show ((z.re : ℂ)) = z from
        Complex.ext rfl (by simpa using (coe_mem_realCircle.1 hy).symm)]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hV.preimage OnePoint.continuous_coe) (x : ℂ) hx
  set B : Set ℍ := {z | dist (z : ℂ) x < ε}
  have hBO : ∀ z ∈ B, ∃ u ∈ O ∩ U, m u = (h z : OnePoint ℂ) := fun z hz => by
    obtain ⟨h1, -⟩ := (Set.ext_iff.1 hVF (z : ℂ)).2
      ⟨hball hz, coe_mem_closedUpper.2 z.im_pos.le⟩
    rw [mem_preimage, hFh _ z.im_pos] at h1
    obtain ⟨u, hu, hu'⟩ := h1
    obtain ⟨u', hu'U, hu''⟩ :=
      (himg ▸ mem_image_of_mem _ (mem_image_of_mem h z.im_pos) : (h z : OnePoint ℂ) ∈ m '' U)
    obtain rfl : u' = u := (moebiusHomeomorph A).injective (hu''.trans hu'.symm)
    exact ⟨u', ⟨hu, hu'U⟩, hu''⟩
  -- the real transformations
  set Γ := (G ⊓ setStabiliser U).comap moebius
  have hmapsTo : ∀ γ ∈ Γ, MapsTo (moebiusAtInfinity (A * γ * A⁻¹)) ((↑) '' (h '' H))
      ((↑) '' (h '' H)) := by
    rw [himg]
    rintro γ hγ _ ⟨u, hu, rfl⟩
    rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply,
      ← sphereMap_moebius γ]
    exact mem_image_of_mem m ((mem_setStabiliser.1 hγ.2).subset (mem_image_of_mem _ hu))
  have hg : ∀ γ : Γ, ∃ g : SL(2, ℝ), ∀ z : ℍ, (h ↑(g • z) : OnePoint ℂ) =
      moebiusAtInfinity (A * γ * A⁻¹) (h z : OnePoint ℂ) := fun γ =>
    exists_smul_eq_of_image_eq hd hi hd hi ((hmapsTo γ γ.2).image_subset.antisymm fun x hx =>
      ⟨_, hmapsTo _ (inv_mem γ.2) hx, by
        rw [← moebiusAtInfinity_mul, show A * γ * A⁻¹ * (A * (γ : SL(2, ℂ))⁻¹ * A⁻¹) = 1 by group,
          ← sphereMap_moebius, map_one, sphereMap_one]⟩)
  choose T hT using hg
  have : DiscreteTopology Γ := DiscreteTopology.of_subset hG (Subgroup.comap_mono inf_le_left)
  have : Countable Γ := (Kleinian.countable_of_discrete Γ).to_subtype
  set D' : Set ℍ := UpperHalfPlane.coe ⁻¹' D
  have hcover : B ⊆ ⋃ γ : Γ, (fun z => T γ • z) ⁻¹' D' := fun z hz => by
    obtain ⟨u, hu, hmu⟩ := hBO z hz
    obtain ⟨g, hgG, hgop, d, hdD, hd'⟩ := hcov u hu.2
    obtain ⟨γ, rfl⟩ := hgop
    refine mem_iUnion.2 ⟨⟨γ, hgG⟩, ?_⟩
    show ((T ⟨γ, hgG⟩ • z : ℍ) : ℂ) ∈ D
    convert hdD using 1
    refine hi (UpperHalfPlane.im_pos _) (hDsub hdD) (OnePoint.coe_injective ?_)
    rw [hT, ← hmu, moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply,
      ← sphereMap_moebius γ]
    exact hd'.symm
  have hBm : MeasurableSet B :=
    (isOpen_lt (continuous_dist.comp (UpperHalfPlane.continuous_coe.prodMk continuous_const))
      continuous_const).measurableSet
  have hD'm : MeasurableSet D' := UpperHalfPlane.measurable_coe hDm
  -- few of the translates contain one point
  set N := hfin.toFinset.card
  have hmult : ∀ d : ℍ, ∑' γ : Γ, ((T γ • ·) '' B).indicator (fun _ => (1 : ℝ≥0∞)) d ≤ N := by
    intro d
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    classical
    rw [Finset.sum_indicator_eq_sum_filter]
    simp only [Finset.sum_const, nsmul_one, Nat.cast_le]
    rcases (s.filter fun γ => d ∈ (T γ • ·) '' B).eq_empty_or_nonempty with h0 | ⟨γ₀, hγ₀⟩
    · rw [h0]
      simp
    refine Finset.card_le_card_of_injOn (fun γ => (γ₀ : SL(2, ℂ))⁻¹ * γ) (fun γ hγ => ?_)
      (fun γ _ δ _ he => Subtype.ext (mul_left_cancel he))
    obtain ⟨z₀, hz₀, hz₀'⟩ := (Finset.mem_filter.1 hγ₀).2
    obtain ⟨z, hz, hz'⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hγ)).2
    obtain ⟨u₀, hu₀, hmu₀⟩ := hBO z₀ hz₀
    obtain ⟨u, hu, hmu⟩ := hBO z hz
    refine hfin.mem_toFinset.2 ⟨mul_mem (inv_mem γ₀.2) γ.2, u₀, ⟨u, hu, ?_⟩, hu₀⟩
    have he : (h ↑(T γ • z) : OnePoint ℂ) = h ↑(T γ₀ • z₀) := by
      rw [show T γ • z = d from hz', show T γ₀ • z₀ = d from hz₀']
    rw [hT, hT, ← hmu, ← hmu₀] at he
    simp only [m, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply] at he
    rw [moebiusAtInfinity_mul, (moebiusHomeomorph A).injective he, moebiusAtInfinity_inv_apply]
  have hle : volume B ≤ N * volume D' := calc
    volume B ≤ ∑' γ : Γ, volume (B ∩ (T γ • ·) ⁻¹' D') := by
        refine le_trans ?_ (measure_iUnion_le _)
        exact measure_mono fun z hz => by
          obtain ⟨γ, hγ⟩ := mem_iUnion.1 (hcover hz)
          exact mem_iUnion.2 ⟨γ, hz, hγ⟩
    _ = ∑' γ : Γ, volume (((T γ • ·) '' B) ∩ D') := by
        refine tsum_congr fun γ => ?_
        rw [← image_inter_preimage, image_smul]
        exact (measure_smul volume (T γ : GL (Fin 2) ℝ) _).symm
    _ = ∫⁻ d in D', ∑' γ : Γ, ((T γ • ·) '' B).indicator (fun _ => (1 : ℝ≥0∞)) d := by
        have hmeas : ∀ γ : Γ, MeasurableSet ((T γ • ·) '' B) := fun γ => by
          rw [image_smul]
          exact hBm.const_smul (T γ : GL (Fin 2) ℝ)
        rw [lintegral_tsum fun γ => (measurable_const.indicator (hmeas γ)).aemeasurable]
        exact tsum_congr fun γ => by rw [lintegral_indicator_const (hmeas γ), one_mul,
          Measure.restrict_apply (hmeas γ)]
    _ ≤ ∫⁻ _ in D', N := lintegral_mono hmult
    _ = N * volume D' := setLIntegral_const _ _
  have hD' : volume D' < ∞ := by
    rw [UpperHalfPlane.volume_eq_lintegral,
      show UpperHalfPlane.coe '' D' = D from
        image_preimage_eq_of_subset fun z hz => ⟨⟨z, hDsub hz⟩, rfl⟩]
    refine lt_of_eq_of_lt (setLIntegral_congr_fun hDm fun z hz => ?_) hDfin
    have hz0 : 0 < z.im := hDsub hz
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    push_cast
    rw [Real.norm_eq_abs, abs_of_pos hz0, div_pow, one_pow]
  rw [volume_setOf_dist_lt_eq_top x hε] at hle
  exact (ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) hD').ne (top_le_iff.1 hle)

namespace GluingData

variable {I J : Type*} {𝒢 : GluingData I J}

/-- **Attracting points are dense on the boundary of each disc.** -/
theorem IsValid.frontier_subset_closure_attracting (hv : 𝒢.IsValid) (j : J) :
    frontier (𝒢.U j) ⊆ closure {a | ∃ r ∈ 𝒢.stab j, ∃ F : Set (OnePoint ℂ),
      F.Finite ∧ ∀ x ∉ F, Tendsto (fun n : ℕ => sphereMap (r ^ n) x) atTop (𝓝 a)} := by
  intro a ha
  refine mem_closure_iff.2 fun O hO haO => ?_
  set U := 𝒢.U j
  set Γ := (𝒢.stab j).comap moebius
  have : DiscreteTopology Γ :=
    DiscreteTopology.of_subset (hv.discrete (𝒢.piece j)) (Subgroup.comap_mono inf_le_left)
  have hS : (frontier U).Nontrivial := by
    obtain ⟨γ, hγ, hγU⟩ := (hv.isJordanDisc j).isSimpleClosedCurve_frontier
    exact ⟨_, hγU ▸ mem_range_self 1, _, hγU ▸ mem_range_self (Circle.exp Real.pi),
      fun h => Circle.exp_pi_ne_one (hγ.injective h).symm⟩
  have hcol : ∀ O', IsOpen O' → (O' ∩ frontier U).Nonempty →
      ∃ (g : ℕ → SL(2, ℂ)) (b c : OnePoint ℂ), (∀ n, g n ∈ Γ) ∧ CollapsesTo g b c ∧ b ∈ O' := by
    rintro O' hO' ⟨p, hpO, hp⟩
    obtain ⟨K, hKp, hKc, hKO⟩ := exists_mem_nhds_isClosed_subset (hO'.mem_nhds hpO)
    have hinf := (infinite_setOf_returns (hv.discrete _) (hv.isJordanDisc j) (hv.finiteArea j)
      isOpen_interior ⟨p, mem_interior_iff_mem_nhds.2 hKp, hp⟩).mono
      (t := {γ : SL(2, ℂ) | γ ∈ Γ ∧ (moebiusAtInfinity γ '' K ∩ K).Nonempty}) fun γ hγ =>
        ⟨hγ.1, hγ.2.mono (inter_subset_inter
          (image_mono (inter_subset_left.trans interior_subset))
          (inter_subset_left.trans interior_subset))⟩
    obtain ⟨g, b, c, hg, hbc, hb⟩ := exists_collapsesTo_mem_of_infinite hKc.isCompact hinf
    exact ⟨g, b, c, hg, hbc, hKO hb⟩
  obtain ⟨γ, hγ, a', ha', b, hb⟩ := exists_attracting_mem hS hcol hO ⟨a, haO, ha⟩
  refine ⟨a', ha', moebius γ, hγ, {b}, Set.finite_singleton b, fun x hx => ?_⟩
  simpa only [← map_pow, sphereMap_moebius] using hb x hx

end GluingData

end Kleinian.Gluing
