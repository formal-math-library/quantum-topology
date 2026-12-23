/-
Smooth maps between the closed cells of smooth Jordan curves.
-/
import Canon.Lemmas.FloerAnalysis.CPT.PlanarCurl
import Canon.Lemmas.Jordan.LineGerm
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedFamilyConj

/-!
# Maps of cells

A map of the cell of a Jordan curve onto that of another one is smooth near the closed cell,
injective on it and keeps the orientation.  Such maps can be composed and inverted.

## Main definitions

* `FurtherTheory.CurveFloer.IsCellMap`: maps of cells.

## Main results

* `FurtherTheory.CurveFloer.IsCellMap.exists_inverse`: the inverse.
-/

open Set Filter Function Jordan FloerAnalysis.CPT
open scoped Topology ContDiff

noncomputable section

namespace FurtherTheory.CurveFloer

/-- A linear map of the plane with nonzero determinant has no kernel. -/
theorem apply_ne_zero_of_planeDet_ne_zero {D : ℂ →L[ℝ] ℂ} (hD : planeDet D ≠ 0) {v : ℂ}
    (hv : v ≠ 0) : D v ≠ 0 := by
  intro h
  rw [apply_eq_re_im D v] at h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im, zero_mul, sub_zero,
    add_zero] at hr hi
  refine hv (Complex.ext ?_ ?_)
  · have : v.re * planeDet D = 0 := by
      unfold planeDet
      linear_combination (D Complex.I).im * hr - (D Complex.I).re * hi
    exact (mul_eq_zero.1 this).resolve_right hD
  · have : v.im * planeDet D = 0 := by
      unfold planeDet
      linear_combination (D 1).re * hi - (D 1).im * hr
    exact (mul_eq_zero.1 this).resolve_right hD

/-- A linear map of the plane with nonzero determinant is bijective. -/
theorem bijective_of_planeDet_ne_zero {D : ℂ →L[ℝ] ℂ} (hD : planeDet D ≠ 0) : Bijective D := by
  have hi : Injective D.toLinearMap := (injective_iff_map_eq_zero D).2 fun v hv => by
    by_contra h0
    exact apply_ne_zero_of_planeDet_ne_zero hD h0 hv
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

/-- The determinant of a bijective linear map of the plane is not zero. -/
theorem planeDet_ne_zero_of_injective {D : ℂ →L[ℝ] ℂ} (hD : Injective D) : planeDet D ≠ 0 := by
  intro h
  unfold planeDet at h
  have key : ∀ x y : ℝ, x * (D 1).re + y * (D Complex.I).re = 0 →
      x * (D 1).im + y * (D Complex.I).im = 0 → x = 0 ∧ y = 0 := fun x y h1 h2 => by
    have h0 : D ⟨x, y⟩ = 0 := by
      rw [apply_eq_re_im]
      apply Complex.ext <;> simpa
    have := hD (h0.trans (map_zero D).symm)
    exact ⟨congrArg Complex.re this, congrArg Complex.im this⟩
  obtain ⟨h1, h2⟩ := key (D Complex.I).im (-(D 1).im) (by linear_combination h) (by ring)
  obtain ⟨h3, h4⟩ := key (D Complex.I).re (-(D 1).re) (by ring) (by linear_combination -h)
  exact one_ne_zero (key 1 0 (by linear_combination -h4) (by linear_combination -h2)).1

/-- The determinant of a composite of differentiable maps. -/
theorem planeDet_fderiv_comp {F G : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F (G z))
    (hG : DifferentiableAt ℝ G z) :
    planeDet (fderiv ℝ (F ∘ G) z) = planeDet (fderiv ℝ F (G z)) * planeDet (fderiv ℝ G z) := by
  rw [fderiv_comp z hF hG, planeDet_comp]

/-- The determinant of a real linear map of the plane. -/
theorem det_eq_planeDet (L : ℂ →L[ℝ] ℂ) : L.det = planeDet L := by
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, planeDet]
  ring

/-- The determinant depends continuously on the map. -/
theorem continuous_planeDet : Continuous planeDet := by
  unfold planeDet
  fun_prop

/-- A homeomorphism that is smooth both ways has nonzero determinants. -/
theorem planeDet_ne_zero_of_smooth (K : ℂ ≃ₜ ℂ) {z : ℂ}
    (h : ContDiffAt ℝ ∞ K z ∧ ContDiffAt ℝ ∞ K.symm (K z)) :
    planeDet (fderiv ℝ K z) ≠ 0 ∧ planeDet (fderiv ℝ K.symm (K z)) ≠ 0 := by
  have h1 := planeDet_fderiv_comp (h.2.differentiableAt (by simp)) (h.1.differentiableAt (by simp))
  rw [show ⇑K.symm ∘ ⇑K = id from funext K.symm_apply_apply, fderiv_id, planeDet_id] at h1
  have h2 := h1 ▸ one_ne_zero (α := ℝ)
  exact (mul_ne_zero_iff.1 h2).symm

/-- A smooth map of the plane is injective near a point where its determinant is not zero. -/
theorem exists_injOn_nhds {F : ℂ → ℂ} {z : ℂ} (hF : ContDiffAt ℝ ∞ F z)
    (hd : planeDet (fderiv ℝ F z) ≠ 0) : ∃ B ∈ 𝓝 z, InjOn F B := by
  let e : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ F z : ℂ →ₗ[ℝ] ℂ)
    (bijective_of_planeDet_ne_zero hd)).toContinuousLinearEquiv
  have he : HasFDerivAt F (e : ℂ →L[ℝ] ℂ) z := (hF.differentiableAt (by simp)).hasFDerivAt
  let ψ := hF.toOpenPartialHomeomorph F he (by simp)
  exact ⟨ψ.source, ψ.open_source.mem_nhds (hF.mem_toOpenPartialHomeomorph_source he (by simp)),
    ψ.injOn⟩

/-- A function that is smooth near a compact set agrees near it with one that is smooth on the
plane. -/
theorem exists_contDiff_eq_near {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    {φ : ℂ → ℂ} (hφ : ∀ z ∈ O, ContDiffAt ℝ ∞ φ z) :
    ∃ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ ∧ ∀ z ∈ K, ψ =ᶠ[𝓝 z] φ := by
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCO, hχ0⟩ := Manifold.exists_contDiff_eq_one_near hK hO hKO
  refine ⟨fun z => χ z • φ z, contDiff_iff_contDiffAt.2 fun z => ?_, fun z hz => ?_⟩
  · by_cases hz : z ∈ C
    · exact hχ.contDiffAt.smul (hφ z (hCO hz))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hz] with w hw
      simp [hχ0 w hw]
  · filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hz)] with w hw
    simp [hw]

/-- A map of the closed cell of the Jordan curve `J` onto that of `J'`: it is smooth near the cell,
injective on it, keeps the orientation and takes `J` to `J'`. -/
structure IsCellMap (J J' : Set ℂ) (Φ : ℂ → ℂ) : Prop where
  exists_contDiffOn : ∃ O, IsOpen O ∧ cell J ⊆ O ∧ ContDiffOn ℝ ∞ Φ O
  injOn : InjOn Φ (cell J)
  planeDet_pos : ∀ z ∈ cell J, 0 < planeDet (fderiv ℝ Φ z)
  image_eq : Φ '' J = J'

namespace IsCellMap

variable {J J' J'' : Set ℂ} {Φ Ψ : ℂ → ℂ}

/-- A map of cells is smooth at the points of the cell. -/
theorem contDiffAt (h : IsCellMap J J' Φ) {z : ℂ} (hz : z ∈ cell J) : ContDiffAt ℝ ∞ Φ z := by
  obtain ⟨O, hO, hJO, hs⟩ := h.exists_contDiffOn
  exact hs.contDiffAt (hO.mem_nhds (hJO hz))

/-- The image of a Jordan curve is one. -/
theorem isJordanCurve (h : IsCellMap J J' Φ) (hJ : IsJordanCurve J) : IsJordanCurve J' :=
  h.image_eq ▸ (image_cell_eq hJ (fun _ hz => (h.contDiffAt hz).continuousAt.continuousWithinAt)
    h.injOn).1

/-- A map of cells is onto. -/
theorem image_cell (h : IsCellMap J J' Φ) (hJ : IsJordanCurve J) : Φ '' cell J = cell J' :=
  h.image_eq ▸ (image_cell_eq hJ (fun _ hz => (h.contDiffAt hz).continuousAt.continuousWithinAt)
    h.injOn).2

/-- A map of cells takes the inside onto the inside. -/
theorem image_inside (h : IsCellMap J J' Φ) (hJ : IsJordanCurve J) :
    Φ '' inside J = inside J' := by
  have hc : ∀ K : Set ℂ, cell K \ K = inside K := fun K => by
    rw [cell, union_sdiff_right, sdiff_eq_left.2 (disjoint_inside K)]
  rw [← hc J, ← hc J', h.injOn.image_sdiff, h.image_cell hJ, inter_eq_right.2 (subset_cell J),
    h.image_eq]

/-- A map of cells embeds a neighbourhood of the cell. -/
theorem exists_isOpen (h : IsCellMap J J' Φ) (hJ : IsJordanCurve J) :
    ∃ O, IsOpen O ∧ cell J ⊆ O ∧ ContDiffOn ℝ ∞ Φ O ∧ InjOn Φ O ∧
      ∀ z ∈ O, 0 < planeDet (fderiv ℝ Φ z) := by
  obtain ⟨O, hO, hJO, hs⟩ := h.exists_contDiffOn
  obtain ⟨T, hT, hTi⟩ := h.injOn.exists_mem_nhdsSet hJ.isCompact_cell
    (fun z hz => (h.contDiffAt hz).continuousAt)
    fun z hz => exists_injOn_nhds (h.contDiffAt hz) (h.planeDet_pos z hz).ne'
  obtain ⟨T', hT'o, hJT', hT'⟩ := mem_nhdsSet_iff_exists.1 hT
  have hdo : IsOpen (O ∩ fderiv ℝ Φ ⁻¹' (planeDet ⁻¹' Ioi 0)) :=
    (hs.continuousOn_fderiv_of_isOpen hO (by simp)).isOpen_inter_preimage hO
      (isOpen_Ioi.preimage continuous_planeDet)
  exact ⟨T' ∩ (O ∩ fderiv ℝ Φ ⁻¹' (planeDet ⁻¹' Ioi 0)), hT'o.inter hdo,
    fun z hz => ⟨hJT' hz, hJO hz, h.planeDet_pos z hz⟩, hs.mono fun z hz => hz.2.1,
    hTi.mono fun z hz => hT' hz.1, fun z hz => hz.2.2⟩

/-- Maps of cells can be composed. -/
theorem comp (h' : IsCellMap J' J'' Ψ) (h : IsCellMap J J' Φ) (hJ : IsJordanCurve J) :
    IsCellMap J J'' (Ψ ∘ Φ) := by
  obtain ⟨O, hO, hJO, hs⟩ := h.exists_contDiffOn
  obtain ⟨O', hO', hJO', hs'⟩ := h'.exists_contDiffOn
  have hmem : ∀ z ∈ cell J, Φ z ∈ cell J' := fun z hz =>
    h.image_cell hJ ▸ mem_image_of_mem Φ hz
  refine ⟨⟨O ∩ Φ ⁻¹' O', hs.continuousOn.isOpen_inter_preimage hO hO',
    fun z hz => ⟨hJO hz, hJO' (hmem z hz)⟩, hs'.comp (hs.mono inter_subset_left) fun z hz => hz.2⟩,
    h'.injOn.comp h.injOn hmem, fun z hz => ?_, by rw [image_comp, h.image_eq, h'.image_eq]⟩
  rw [planeDet_fderiv_comp ((h'.contDiffAt (hmem z hz)).differentiableAt (by simp))
    ((h.contDiffAt hz).differentiableAt (by simp))]
  exact mul_pos (h'.planeDet_pos _ (hmem z hz)) (h.planeDet_pos z hz)

/-- A map of cells has an inverse, which inverts it near the cell. -/
theorem exists_inverse (h : IsCellMap J J' Φ) (hJ : IsJordanCurve J) :
    ∃ Ψ, IsCellMap J' J Ψ ∧ (∀ᶠ z in 𝓝ˢ (cell J), Ψ (Φ z) = z) ∧
      ∀ᶠ z in 𝓝ˢ (cell J'), Φ (Ψ z) = z := by
  obtain ⟨O, hO, hJO, hs, hi, hp⟩ := h.exists_isOpen hJ
  obtain ⟨hV, hVs⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hO hs hi
    fun z hz => bijective_of_planeDet_ne_zero (hp z hz).ne'
  set Ψ := invFunOn Φ O
  have hleft : ∀ z ∈ O, Ψ (Φ z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  have hright : ∀ z ∈ Φ '' O, Φ (Ψ z) = z := fun z hz => invFunOn_eq hz
  have hsub : cell J' ⊆ Φ '' O := h.image_cell hJ ▸ image_mono hJO
  refine ⟨Ψ, ⟨⟨Φ '' O, hV, hsub, hVs⟩, fun z hz w hw e => ?_, fun z hz => ?_, ?_⟩,
    eventually_of_mem (hO.mem_nhdsSet.2 hJO) hleft,
    eventually_of_mem (hV.mem_nhdsSet.2 hsub) hright⟩
  · rw [← hright z (hsub hz), e, hright w (hsub hw)]
  · obtain ⟨w, hw, rfl⟩ := hsub hz
    have hd := planeDet_fderiv_comp (F := Ψ) (G := Φ) (z := w)
      ((hVs.contDiffAt (hV.mem_nhds (hsub hz))).differentiableAt (by simp))
      ((hs.contDiffAt (hO.mem_nhds hw)).differentiableAt (by simp))
    have he : Ψ ∘ Φ =ᶠ[𝓝 w] id := eventually_of_mem (hO.mem_nhds hw) hleft
    rw [he.fderiv_eq, fderiv_id, planeDet_id] at hd
    exact pos_of_mul_pos_left (hd ▸ one_pos) (hp w hw).le
  · rw [← h.image_eq, ← image_comp]
    exact (image_congr fun z hz => hleft z (hJO (subset_cell J hz))).trans (image_id' J)

end IsCellMap

end FurtherTheory.CurveFloer
