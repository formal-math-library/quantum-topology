/-
A criterion for a disc to have finite area modulo its stabiliser.
-/
import Canon.Lemmas.Hyperbolic.OrientationSign
import Canon.Lemmas.Kleinian.Gluing.DenseAttracting
import Canon.Lemmas.Kleinian.Univalent.HalfPlane
import Canon.Lemmas.Port.Topology.Plane.RiemannMap
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex

/-!
# Discs of finite area

By the lemma of Schwarz and Pick the hyperbolic area of a disc is at most that of a round disc
inside it.  So a Jordan disc has finite area modulo its stabiliser when every orbit meets a compact
subset of it or one of finitely many sets, each of finite area in a round disc inside it: a cusp
strip, say, or a polygon in a cap.

## Main results

* `Kleinian.Gluing.IsJordanDisc.exists_riemannMap`: a Riemann map of a Jordan disc.
* `Kleinian.Gluing.norm_deriv_mul_im_le`: the lemma of Schwarz and Pick.
* `Kleinian.Gluing.hasFiniteArea_of_cover`: the criterion.
-/

open Set Filter Topology Hyperbolic Complex MeasureTheory Kleinian.Uniformisation
open scoped MatrixGroups ENNReal UpperHalfPlane ComplexConjugate

noncomputable section

namespace Kleinian.Gluing

/-- A Jordan disc is, after a Möbius transformation, the image of the upper half-plane under an
injective holomorphic map. -/
theorem IsJordanDisc.exists_riemannMap {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U) :
    ∃ (A : SL(2, ℂ)) (h : ℂ → ℂ), DifferentiableOn ℂ h {z | 0 < z.im} ∧
      InjOn h {z | 0 < z.im} ∧ ((↑) ∘ h) '' {z | 0 < z.im} = moebiusAtInfinity A '' U := by
  set H : Set ℂ := {z | 0 < z.im}
  obtain ⟨-, -, e, -, heU⟩ := frontier_eq_of_frontier_subset hU.isSimpleClosedCurve_frontier
    hU.isOpen hU.isConnected (disjoint_frontier_iff_isOpen.2 hU.isOpen).symm subset_rfl
  let A : SL(2, ℂ) := ⟨!![0, I; I, -I * e], by simp [Matrix.det_fin_two]⟩
  set m := moebiusHomeomorph A
  have he : moebiusAtInfinity A e = OnePoint.infty :=
    moebiusAtInfinity_coe_pole (by simp [A])
  have hcl : OnePoint.infty ∉ closure (m '' U) := by
    rw [← m.image_closure, ← he]
    exact m.injective.mem_set_image.not.2 heU
  -- the image lies in a bounded part of the plane
  set W : Set ℂ := ((↑) : ℂ → OnePoint ℂ) ⁻¹' (m '' U)
  have hWU : ((↑) '' W : Set (OnePoint ℂ)) = m '' U := image_preimage_eq_of_subset fun x hx =>
    OnePoint.ne_infty_iff_exists.1 fun h => hcl (subset_closure (h ▸ hx))
  have hWo : IsOpen W := (m.isOpenMap _ hU.isOpen).preimage OnePoint.continuous_coe
  have hWb : Bornology.IsBounded W :=
    ((OnePoint.isOpen_iff_of_mem (s := (closure (m '' U))ᶜ) hcl).1
      isClosed_closure.isOpen_compl).2.isBounded.subset fun z hz => by
      simpa using subset_closure (s := m '' U) hz
  obtain ⟨ψ, hψ⟩ := hU
  set φ := ψ.trans m
  have hφ : φ '' ((↑) '' H) = m '' U := by rw [hψ, image_image m]; rfl
  set u : ℂ → ℂ := fun z => (φ z).getD 0
  set v : ℂ → ℂ := fun w => (φ.symm w).getD 0
  have hu : ∀ z ∈ H, (u z : OnePoint ℂ) = φ z ∧ u z ∈ W := fun z hz => by
    have hz' : φ z ∈ m '' U := hφ ▸ mem_image_of_mem φ (mem_image_of_mem _ hz)
    obtain ⟨w, hw, hwz⟩ := hWU.symm ▸ hz'
    rw [show u z = w by simp only [u, ← hwz]; rfl]
    exact ⟨hwz, hw⟩
  have hv : ∀ w ∈ W, (v w : OnePoint ℂ) = φ.symm w ∧ v w ∈ H := fun w hw => by
    obtain ⟨_, ⟨z, hz, rfl⟩, hzw⟩ := hφ.symm ▸ (show (w : OnePoint ℂ) ∈ m '' U from hw)
    rw [show v w = z by simp only [v, ← hzw, φ.symm_apply_apply]; rfl]
    exact ⟨by rw [← hzw, φ.symm_apply_apply], hz⟩
  have huc : ContinuousOn u H := by
    rw [continuousOn_iff_continuous_domRestrict,
      OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
    exact (φ.continuous.comp (OnePoint.continuous_coe.comp continuous_subtype_val)).congr
      fun z => (hu z z.2).1.symm
  have hvc : ContinuousOn v W := by
    rw [continuousOn_iff_continuous_domRestrict,
      OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
    exact (φ.symm.continuous.comp (OnePoint.continuous_coe.comp continuous_subtype_val)).congr
      fun w => (hv w w.2).1.symm
  have huv : ∀ w ∈ W, u (v w) = w := fun w hw => OnePoint.coe_injective (by
    rw [(hu _ (hv w hw).2).1, (hv w hw).1, φ.apply_symm_apply])
  have hWc : IsConnected W := by
    rw [show W = u '' H from Subset.antisymm
      (fun (w : ℂ) (hw : w ∈ W) => ⟨v w, (hv w hw).2, huv w hw⟩)
      (image_subset_iff.2 fun z hz => (hu z hz).2)]
    exact ((convex_halfSpace_im_gt 0).isConnected ⟨I, by simp⟩).image u huc
  obtain ⟨f, g, hf, hfW, -, hgW, hgf⟩ := Port.exists_invOn_ball_of_hasLogOn hWo hWc hWb
    fun q hq hq0 => ((Port.hasLogOn_of_convex (convex_halfSpace_im_gt 0)
      (hq.continuousOn.comp huc fun z hz => (hu z hz).2)
      fun z hz => hq0 _ (hu z hz).2).comp hvc fun w hw => (hv w hw).2).congr
        fun w hw => congrArg q (huv w hw)
  have hc : DifferentiableOn ℂ cayleyCoord H := fun z hz => by
    have := add_I_ne_zero_of_im_pos hz
    exact DifferentiableAt.differentiableWithinAt
      (by unfold cayleyCoord; fun_prop (disch := assumption))
  have hcH : MapsTo cayleyCoord H (Metric.ball 0 1) := fun z hz =>
    mem_ball_zero_iff.2 (norm_cayleyCoord_lt_one hz)
  refine ⟨A, f ∘ cayleyCoord, hf.comp hc hcH, hgf.1.injOn.comp (fun x hx y hy h => ?_) hcH, ?_⟩
  · rw [← cayleyPoint_cayleyCoord hx, h, cayleyPoint_cayleyCoord hy]
  · rw [show moebiusAtInfinity A '' U = m '' U from rfl, ← hWU]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact mem_image_of_mem _ (hfW (hcH hz))
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨cayleyPoint (g w), im_cayleyPoint_pos (mem_ball_zero_iff.1 (hgW hw)), ?_⟩
    simp only [Function.comp_apply]
    rw [cayleyCoord_cayleyPoint (mem_ball_zero_iff.1 (hgW hw)), hgf.2 hw]

/-- **The lemma of Schwarz and Pick** for the derivative of a map of the upper half-plane into
itself. -/
theorem norm_deriv_mul_im_le {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ {z | 0 < z.im})
    (hm : MapsTo φ {z | 0 < z.im} {z | 0 < z.im}) {z : ℂ} (hz : 0 < z.im) :
    ‖deriv φ z‖ * z.im ≤ (φ z).im := by
  set τ : ℍ := ⟨z, hz⟩
  set σ : ℍ := ⟨φ z, hm hz⟩
  set G : ℂ → ℂ := fun u =>
    (φ (Univalent.discChart τ u) - φ z) / (φ (Univalent.discChart τ u) - conj (φ z))
  have hne : ∀ w : ℂ, 0 < w.im → w - conj (φ z) ≠ 0 := fun w hw h => by
    have := congrArg Complex.im h
    simp at this
    have h2 : 0 < (φ z).im := hm hz
    linarith
  have hgd : DifferentiableOn ℂ G (Metric.ball 0 1) := by
    have h1 : DifferentiableOn ℂ (fun u => φ (Univalent.discChart τ u)) (Metric.ball 0 1) :=
      hd.comp (fun u hu => (Univalent.hasDerivAt_discChart τ
        (mem_ball_zero_iff.1 hu)).differentiableAt.differentiableWithinAt)
        (Univalent.mapsTo_discChart τ)
    exact (h1.sub_const _).div (h1.sub_const _) fun u hu =>
      hne _ (hm (Univalent.mapsTo_discChart τ hu))
  have hgm : MapsTo G (Metric.ball 0 1) (Metric.closedBall (G 0) 1) := fun u hu => by
    rw [show G 0 = 0 by simp [G, Univalent.discChart_zero, τ]]
    exact Metric.ball_subset_closedBall (Univalent.discCoord_mem_ball σ
      ⟨φ (Univalent.discChart τ u), hm (Univalent.mapsTo_discChart τ hu)⟩)
  have hbound := Complex.norm_deriv_le_one_of_mapsTo_ball hgd hgm one_pos
  have h1 : HasDerivAt (fun u => φ (Univalent.discChart τ u)) (deriv φ z * (2 * z.im * I)) 0 := by
    have ha : HasDerivAt (Univalent.discChart τ) (2 * z.im * I) 0 := by
      simpa [τ] using Univalent.hasDerivAt_discChart τ (u := 0) (by simp)
    refine HasDerivAt.comp 0 ?_ ha
    rw [Univalent.discChart_zero]
    exact (hd.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds hz)).hasDerivAt
  have h2 := (h1.sub_const (φ z)).div (h1.sub_const (conj (φ z)))
    (by simpa [Univalent.discChart_zero, τ] using hne _ (hm hz))
  have h2' : HasDerivAt G _ 0 := h2
  rw [h2'.deriv] at hbound
  have hσ : 0 < (φ z).im := hm hz
  simp only [Univalent.discChart_zero, τ, sub_self, zero_mul, sub_zero, Complex.sub_conj] at hbound
  simp [abs_of_pos hσ, abs_of_pos hz] at hbound
  rw [div_le_one (by positivity)] at hbound
  nlinarith [hbound, norm_nonneg (deriv φ z)]

/-- The image of a set under an injective holomorphic map of the half-plane into itself has at
most the area of the set. -/
theorem setLIntegral_image_le {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ {z | 0 < z.im})
    (hm : MapsTo φ {z | 0 < z.im} {z | 0 < z.im}) (hi : InjOn φ {z | 0 < z.im}) {S : Set ℂ}
    (hS : S ⊆ {z | 0 < z.im}) (hSm : MeasurableSet S) :
    ∫⁻ z in φ '' S, ENNReal.ofReal (1 / z.im ^ 2) ≤
      ∫⁻ z in S, ENNReal.ofReal (1 / z.im ^ 2) := by
  have hder : ∀ z ∈ S, HasFDerivWithinAt φ
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv φ z)).restrictScalars ℝ) S z :=
    fun z hz => ((hd.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds
      (hS hz))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSm hder (hi.mono hS)]
  refine setLIntegral_mono' hSm fun z hz => ?_
  have hdet : ((ContinuousLinearMap.toSpanSingleton ℂ (deriv φ z)).restrictScalars ℝ).det =
      ‖deriv φ z‖ ^ 2 := by
    simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_apply,
      normSq_eq_norm_sq, LinearMap.det_ring]
  rw [hdet, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 : 0 < z.im := hS hz
  have h1 : 0 < (φ z).im := hm (hS hz)
  have h := norm_deriv_mul_im_le hd hm h0
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h 2

/-- The criterion for orbits of orientation-preserving elements. -/
private theorem hasFiniteArea_of_orientationPreserving_cover {G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U) {C : Set (OnePoint ℂ)} (hC : IsCompact C)
    (hCU : C ⊆ U) {ι : Type*} [Finite ι] (B : ι → SL(2, ℂ)) (S : ι → Set ℂ)
    (hB : ∀ i (z : ℂ), 0 < z.im → moebiusAtInfinity (B i) z ∈ U)
    (hS : ∀ i, S i ⊆ {z | 0 < z.im}) (hSm : ∀ i, MeasurableSet (S i))
    (hSfin : ∀ i, ∫⁻ z in S i, ENNReal.ofReal (1 / z.im ^ 2) < ∞)
    (hcov : ∀ x ∈ U, ∃ g ∈ G ⊓ setStabiliser U, g ∈ orientationPreserving ∧
      (sphereMap g x ∈ C ∨ ∃ i, ∃ z ∈ S i, sphereMap g x = moebiusAtInfinity (B i) z)) :
    HasFiniteArea G U := by
  obtain ⟨A, h, hd, hi, him⟩ := hU.exists_riemannMap
  set H : Set ℂ := {z | 0 < z.im}
  set m := moebiusHomeomorph A
  have himg : ((↑) '' (h '' H) : Set (OnePoint ℂ)) = m '' U := by rw [← image_comp]; exact him
  -- the compact part
  set C' : Set ℂ := Function.invFunOn h H '' (((↑) : ℂ → OnePoint ℂ) ⁻¹' (m '' C))
  have hCsub : ((↑) : ℂ → OnePoint ℂ) ⁻¹' (m '' C) ⊆ h '' H := fun w hw =>
    OnePoint.coe_injective.mem_set_image.1 (himg ▸ image_mono hCU hw)
  have hC' : IsCompact C' := by
    refine IsCompact.image_of_continuousOn ?_ ((differentiableOn_invFunOn
      (isOpen_lt continuous_const continuous_im) hd hi).continuousOn.mono hCsub)
    refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' (hC.image m.continuous) ?_
    exact (image_mono hCU).trans (himg ▸ image_subset_range _ _)
  have hC'H : C' ⊆ H := image_subset_iff.2 fun w hw => Function.invFunOn_mem (hCsub hw)
  -- the other parts
  have hpull : ∀ i, ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ H ∧ MapsTo φ H H ∧
      ∀ z : ℂ, 0 < z.im →
        ((h (φ z) : ℂ) : OnePoint ℂ) = moebiusAtInfinity (A * B i) (id z : OnePoint ℂ) := fun i =>
    exists_pullback hd hi differentiableOn_id fun z hz => by
      rw [himg, moebiusAtInfinity_mul]
      exact mem_image_of_mem m (hB i z hz)
  choose φ hφd hφm hφ using hpull
  have hφi : ∀ i, InjOn (φ i) H := fun i x hx y hy he => OnePoint.coe_injective
    ((moebiusHomeomorph (A * B i)).injective ((hφ i x hx).symm.trans (he ▸ hφ i y hy)))
  refine ⟨A, h, C' ∪ ⋃ i, φ i '' S i, hd, hi, him, union_subset hC'H (iUnion_subset fun i =>
      image_subset_iff.2 fun z hz => hφm i (hS i hz)),
    hC'.measurableSet.union (MeasurableSet.iUnion fun i => (hSm i).image_of_continuousOn_injOn
      ((hφd i).continuousOn.mono (hS i)) ((hφi i).mono (hS i))), ?_, fun x hx => ?_⟩
  · refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
    · obtain ⟨M, hM⟩ := hC'.bddAbove_image (f := fun z : ℂ => 1 / z.im ^ 2)
        (continuousOn_const.div (continuous_im.pow 2).continuousOn fun z hz =>
          pow_ne_zero 2 (hC'H hz).ne')
      refine lt_of_le_of_lt (setLIntegral_mono' hC'.measurableSet fun z hz =>
        ENNReal.ofReal_le_ofReal (hM (mem_image_of_mem _ hz))) ?_
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC'.measure_lt_top
    · have := Fintype.ofFinite ι
      refine (lintegral_iUnion_le _ _).trans_lt ?_
      rw [tsum_fintype]
      exact ENNReal.sum_lt_top.2 fun i _ => (setLIntegral_image_le (hφd i) (hφm i) (hφi i) (hS i)
        (hSm i)).trans_lt (hSfin i)
  · obtain ⟨g, hg, hgop, hgx⟩ := hcov x hx
    refine ⟨g, hg, hgop, ?_⟩
    rcases hgx with hgx | ⟨i, z, hz, hgx⟩
    · obtain ⟨w, hw, hwx⟩ := himg.symm ▸ mem_image_of_mem m (hCU hgx)
      refine ⟨_, .inl (mem_image_of_mem _ (show (w : OnePoint ℂ) ∈ m '' C from
        hwx ▸ mem_image_of_mem m hgx)), ?_⟩
      simp only [Function.comp_apply]
      rw [Function.invFunOn_eq hw]
      exact hwx
    · refine ⟨_, .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hz⟩), ?_⟩
      simp only [Function.comp_apply]
      rw [hφ i z (hS i hz), hgx, moebiusAtInfinity_mul]
      rfl

/-- **The criterion**: a Jordan disc has finite area modulo its stabiliser when every orbit in it
meets a compact set of the disc or one of finitely many sets of finite area in half-planes which
Möbius transformations carry into the disc.  Elements that reverse the orientation are allowed,
one of them doubling the sets. -/
theorem hasFiniteArea_of_cover {G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U) {C : Set (OnePoint ℂ)} (hC : IsCompact C)
    (hCU : C ⊆ U) {ι : Type*} [Finite ι] (B : ι → SL(2, ℂ)) (S : ι → Set ℂ)
    (hB : ∀ i (z : ℂ), 0 < z.im → moebiusAtInfinity (B i) z ∈ U)
    (hS : ∀ i, S i ⊆ {z | 0 < z.im}) (hSm : ∀ i, MeasurableSet (S i))
    (hSfin : ∀ i, ∫⁻ z in S i, ENNReal.ofReal (1 / z.im ^ 2) < ∞)
    (hcov : ∀ x ∈ U, ∃ g ∈ G ⊓ setStabiliser U,
      sphereMap g x ∈ C ∨ ∃ i, ∃ z ∈ S i, sphereMap g x = moebiusAtInfinity (B i) z) :
    HasFiniteArea G U := by
  by_cases hr : ∃ r ∈ G ⊓ setStabiliser U, r ∉ orientationPreserving
  swap
  · refine hasFiniteArea_of_orientationPreserving_cover hU hC hCU B S hB hS hSm hSfin
      fun x hx => ?_
    obtain ⟨g, hg, hgx⟩ := hcov x hx
    exact ⟨g, hg, by_contra fun h => hr ⟨g, hg, h⟩, hgx⟩
  obtain ⟨r, hr, hrop⟩ := hr
  -- the sets moved by the reversing element, in mirrored half-planes
  let D : SL(2, ℂ) := ⟨!![I, 0; 0, -I], by simp [Matrix.det_fin_two]⟩
  set σ : ℂ ≃ₗᵢ[ℝ] ℂ := Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ)
  have hσ : ∀ z, σ z = -conj z := fun z => rfl
  have hB' : ∀ i, ∃ B' : SL(2, ℂ), moebius B' = r * moebius (B i) * (moebius D * reflection) := by
    intro i
    have h1 : moebius D * reflection ∉ orientationPreserving := fun h =>
      reflection_notMem_orientationPreserving
        ((orientationPreserving.mul_mem_cancel_left ⟨D, rfl⟩).1 h)
    have h2 : r * moebius (B i) ∉ orientationPreserving := fun h =>
      hrop ((orientationPreserving.mul_mem_cancel_right ⟨B i, rfl⟩).1 h)
    exact mul_mem_orientationPreserving_iff.2 (iff_of_false h2 h1)
  choose B' hB' using hB'
  have hmirror : ∀ i (z : ℂ),
      moebiusAtInfinity (B' i) (σ z) = sphereMap r (moebiusAtInfinity (B i) z) := by
    intro i z
    rw [← sphereMap_moebius, hB', sphereMap_mul, sphereMap_mul, sphereMap_mul,
      sphereMap_eq_of_tendsto (tendsto_reflection_idealNhds _), OnePoint.map_some,
      sphereMap_moebius, sphereMap_moebius, moebiusAtInfinity_coe_div (by simp [D]), hσ]
    congr 3
    simp [D]
  have hrU : ∀ x ∈ U, sphereMap r x ∈ U := fun x hx =>
    (mem_setStabiliser.1 hr.2).subset (mem_image_of_mem _ hx)
  have him : ∀ z : ℂ, (σ z).im = z.im := fun z => by simp [hσ]
  have hσσ : ∀ z, σ (σ z) = z := fun z => by simp [hσ]
  refine hasFiniteArea_of_orientationPreserving_cover hU
    (hC.union (hC.image (continuous_sphereMap r)))
    (union_subset hCU (image_subset_iff.2 fun x hx => hrU x (hCU hx))) (Sum.elim B B')
    (Sum.elim S fun i => σ ⁻¹' S i) ?_ ?_ ?_ ?_ fun x hx => ?_
  · rintro (i | i) z hz
    · exact hB i z hz
    · show moebiusAtInfinity (B' i) z ∈ U
      rw [← hσσ z, hmirror]
      exact hrU _ (hB i _ (by rwa [him]))
  · rintro (i | i) z hz
    · exact hS i hz
    · show 0 < z.im
      rw [← him]
      exact hS i hz
  · exact fun i => i.casesOn hSm fun i => σ.continuous.measurable (hSm i)
  · rintro (i | i)
    · exact hSfin i
    · refine lt_of_eq_of_lt ?_ (hSfin i)
      show ∫⁻ z in σ ⁻¹' S i, ENNReal.ofReal (1 / z.im ^ 2) = _
      refine Eq.trans ?_ (σ.measurePreserving.setLIntegral_comp_preimage_emb
        σ.toHomeomorph.measurableEmbedding (fun z => ENNReal.ofReal (1 / z.im ^ 2)) (S i))
      simp only [him]
  · obtain ⟨g, hg, hgx⟩ := hcov x hx
    by_cases hgop : g ∈ orientationPreserving
    · exact ⟨g, hg, hgop, hgx.imp .inl fun ⟨i, z, hz, h⟩ => ⟨.inl i, z, hz, h⟩⟩
    refine ⟨r * g, mul_mem hr hg, mul_mem_orientationPreserving_iff.2 (iff_of_false hrop hgop), ?_⟩
    rw [sphereMap_mul]
    rcases hgx with hgx | ⟨i, z, hz, hgx⟩
    · exact .inl (.inr (mem_image_of_mem _ hgx))
    · refine .inr ⟨.inr i, σ z, ?_, ?_⟩
      · show σ (σ z) ∈ S i
        rwa [hσσ]
      · rw [hgx]
        exact (hmirror i z).symm

end Kleinian.Gluing
