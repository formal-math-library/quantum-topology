/-
Local arcs of a set are points with a slice chart of dimension one.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Skein.StripGraph.SmoothLoops
import Canon.Lemmas.MixedLemmas.Skein.StraightCurves
import Canon.Published2.Submanifold.SliceChart

/-!
# Local arcs and slice charts

A subset `C` of a manifold is near one of its points a regular embedded arc, in the sense of
`Skein.IsLocalArc`, exactly when it has an official slice chart of dimension one around this point.

## Main result

* `Published2.Links.Submanifold.isLocalArc_iff_exists_isSliceChart`
-/

open Set Metric
open scoped Manifold ContDiff Topology

namespace Published2.Links.Submanifold

open Published2.Submanifold (IsSliceChart)

variable {n : ℕ} [NeZero n]

/-- A vector all of whose coordinates but the first one vanish is a multiple of the first basis
vector. -/
theorem eq_smul_single {w : EuclideanSpace ℝ (Fin n)} (hw : ∀ i ∈ ({0}ᶜ : Set (Fin n)), w i = 0) :
    w = w 0 • EuclideanSpace.single 0 (1 : ℝ) := by
  ext i
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · simp [hi, hw i hi]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {C : Set M} {y : M}

/-- Around a point of a slice chart of dimension one the set is a local arc. -/
theorem isLocalArc_of_isSliceChart {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : IsSliceChart e C {0}ᶜ) (hy : y ∈ C) (hye : y ∈ e.source) : Skein.IsLocalArc (𝓡 n) C y := by
  obtain ⟨δ, hδ, hball⟩ := isOpen_iff.1 e.open_target _ (e.map_source hye)
  set r := δ / 2
  have hr : 0 < r := half_pos hδ
  -- the first axis through the image of the point, with the parameter squeezed into an interval
  let v : ℝ → EuclideanSpace ℝ (Fin n) := fun u =>
    e y + (r * Real.sin u) • EuclideanSpace.single 0 1
  have hv : ContDiff ℝ ∞ v :=
    contDiff_const.add ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const)
  have hdist : ∀ u, dist (v u) (e y) = r * |Real.sin u| := fun u => by
    simp [v, dist_eq_norm, norm_smul, abs_of_pos hr]
  have hmem : ∀ u, v u ∈ e.target := fun u => hball <| by
    rw [mem_ball, hdist]
    exact (mul_le_of_le_one_right hr.le (Real.abs_sin_le_one u)).trans_lt (half_lt_self hδ)
  have hv0 : ∀ u, v u 0 = e y 0 + r * Real.sin u := fun u => by simp [v]
  have hsin : ∀ u ∈ Icc (-1 : ℝ) 1, ∀ w ∈ Icc (-1 : ℝ) 1, u < w → Real.sin u < Real.sin w :=
    fun u hu w hw huw => Real.strictMonoOn_sin
      ⟨by linarith [hu.1, Real.pi_gt_three], by linarith [hu.2, Real.pi_gt_three]⟩
      ⟨by linarith [hw.1, Real.pi_gt_three], by linarith [hw.2, Real.pi_gt_three]⟩ huw
  obtain ⟨he1, he2⟩ := (IsManifold.mem_maximalAtlas_iff_contMDiffOn e).1 he.mem_maximalAtlas
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ (e.symm ∘ v) := he2.comp_contMDiff hv.contMDiff hmem
  have hπ := Real.pi_gt_three
  have h1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith)
  refine ⟨e.source ∩ e ⁻¹' ball (e y) (r * Real.sin 1), e.symm ∘ v,
    e.isOpen_inter_preimage isOpen_ball, ⟨hye, mem_ball_self (mul_pos hr h1)⟩, hγ,
    fun u hu => ?_, fun u hu w hw h => ?_, ?_⟩
  · -- the first coordinate along the curve has a derivative that is not zero
    have hpr := (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contMDiff (n := ∞)
    have hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun z => e z 0) ((e.symm ∘ v) u) :=
      hpr.contMDiffAt.comp _ (he1.contMDiffAt (e.open_source.mem_nhds (e.map_target (hmem u))))
    refine MixedLemmas.Skein.mfderiv_ne_zero_of_hasDerivAt_comp (hf.mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp)) (d := r * Real.cos u) ?_ ?_
    · refine (((Real.hasDerivAt_sin u).const_mul r).const_add (e y 0)).congr_of_eventuallyEq ?_
      exact .of_forall fun u => by simp [e.right_inv (hmem u), hv0]
    · exact (mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩)).ne'
  · have h2 := congrArg (· 0) (e.symm.injOn (hmem u) (hmem w) h)
    simp only [hv0, add_right_inj, mul_eq_mul_left_iff, hr.ne', or_false] at h2
    rcases lt_trichotomy u w with huw | huw | huw
    · exact absurd h2 (hsin u hu w hw huw).ne
    · exact huw
    · exact absurd h2 (hsin w hw u hu huw).ne'
  · have hy0 := eq_smul_single ((he.mem_iff y hye).1 hy)
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      have hex : e (e.symm (v u)) = v u := e.right_inv (hmem u)
      refine ⟨(he.mem_iff _ (e.map_target (hmem u))).2 fun i hi => ?_, e.map_target (hmem u), ?_⟩
      · have hi0 : i ≠ 0 := fun h => by simp [h] at hi
        rw [hex]
        simp [v, (he.mem_iff y hye).1 hy i hi, hi0]
      · rw [mem_preimage, Function.comp_apply, hex, mem_ball, hdist]
        have h2 := hsin u (Ioo_subset_Icc_self hu) 1 (right_mem_Icc.2 (by norm_num)) hu.2
        have h3 := hsin (-1) (left_mem_Icc.2 (by norm_num)) u (Ioo_subset_Icc_self hu) hu.1
        rw [Real.sin_neg] at h3
        exact mul_lt_mul_of_pos_left (abs_lt.2 ⟨h3, h2⟩) hr
    · rintro x ⟨hxC, hxe, hx⟩
      have hx0 := eq_smul_single ((he.mem_iff x hxe).1 hxC)
      have hd : |e x 0 - e y 0| < r * Real.sin 1 := by
        rw [mem_preimage, mem_ball, hx0, hy0, dist_eq_norm, ← sub_smul, norm_smul] at hx
        simpa using hx
      obtain ⟨u, hu, hsu⟩ : (e x 0 - e y 0) / r ∈ Real.sin '' Ioo (-1) 1 := by
        refine intermediate_value_Ioo (by norm_num) Real.continuous_sin.continuousOn ?_
        rw [Real.sin_neg, mem_Ioo, ← abs_lt, abs_div, abs_of_pos hr, div_lt_iff₀ hr, mul_comm]
        exact hd
      refine ⟨u, hu, ?_⟩
      have hvx : v u = e x := by
        simp only [v, hsu, mul_div_cancel₀ _ hr.ne', sub_smul]
        rw [← hx0, ← hy0, add_sub_cancel]
      rw [Function.comp_apply, hvx, e.left_inv hxe]

/-- Around a local arc in a Hausdorff manifold there is a slice chart of dimension one. -/
theorem exists_isSliceChart [T2Space M] (h : Skein.IsLocalArc (𝓡 n) C y) (hy : y ∈ C) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), IsSliceChart e C {0}ᶜ ∧
      y ∈ e.source := by
  obtain ⟨U, γ, hU, hyU, hγ, himm, hinj, himg⟩ := h
  obtain ⟨t, ht, rfl⟩ : y ∈ γ '' Ioo (-1) 1 := himg ▸ ⟨hy, hyU⟩
  -- charts in which the arc is linear near the point
  have hI : Manifold.IsImmersionAtOfComplement (EuclideanSpace ℝ (Fin (n - 1))) 𝓘(ℝ, ℝ) (𝓡 n) ∞
      γ t :=
    Manifold.isImmersionAtOfComplement_of_injective_mfderiv (by simp) _
      (by simpa using Nat.add_sub_cancel' (NeZero.one_le (n := n))) Filter.univ_mem
      hγ.contMDiffOn <| by
      refine (injective_iff_map_eq_zero _).2 fun (a : ℝ) ha => not_not.1 fun h0 => himm t ht ?_
      let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) := mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t
      have h1 : a • D 1 = 0 := by
        rw [← map_smul, smul_eq_mul, mul_one]
        exact ha
      exact ContinuousLinearMap.ext_ring ((smul_eq_zero.1 h1).resolve_left h0)
  set φ := hI.domChart
  set ψ := hI.codChart
  obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
    (x := hI.equiv (1, 0)) (y := (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n)))
    (by simp) (by simp)
  have hA' : ∀ s : ℝ, A (hI.equiv (s, 0)) = s • EuclideanSpace.single 0 1 := fun s => by
    rw [← hA, ← map_smul, ← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  have hψ : ∀ s ∈ φ.source, γ s ∈ ψ.source ∧ ψ (γ s) = hI.equiv (φ s, 0) := fun s hs => by
    refine ⟨hI.source_subset_preimage_source hs, ?_⟩
    have h := hI.writtenInCharts
      (show φ s ∈ (hI.domChart.extend 𝓘(ℝ, ℝ)).target by simpa using φ.map_source hs)
    have h' : ψ (γ (φ.symm (φ s))) = hI.equiv (φ s, 0) := by simpa using h
    rwa [φ.left_inv hs] at h'
  -- the chart is restricted to a neighbourhood that contains no further part of the arc
  set T := φ.target ∩ φ.symm ⁻¹' Ioo (-1) 1
  have hT : IsOpen T := φ.isOpen_inter_preimage_symm isOpen_Ioo
  have hK : IsCompact (γ '' (Icc (-1) 1 \ φ.source)) :=
    (isCompact_Icc.diff φ.open_source).image hγ.continuous
  set ψ' := ψ.transHomeomorph A.toHomeomorph
  have hψ'a : ψ' ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M := by
    obtain ⟨h1, h2⟩ := (IsManifold.mem_maximalAtlas_iff_contMDiffOn ψ).1
      hI.codChart_mem_maximalAtlas
    exact (IsManifold.mem_maximalAtlas_iff_contMDiffOn ψ').2
      ⟨A.contDiff.contMDiff.comp_contMDiffOn h1,
        h2.comp A.symm.contDiff.contMDiff.contMDiffOn fun x hx => hx⟩
  have hψ' : ∀ s ∈ φ.source, ψ' (γ s) = φ s • EuclideanSpace.single 0 1 := fun s hs =>
    (congrArg A (hψ s hs).2).trans (hA' _)
  set O := ψ'.source ∩ ψ' ⁻¹' {w | w 0 ∈ T}
  have hO : IsOpen O := ψ'.isOpen_inter_preimage (hT.preimage (by fun_prop))
  have hW : IsOpen (O ∩ (U ∩ (γ '' (Icc (-1) 1 \ φ.source))ᶜ)) :=
    hO.inter (hU.inter hK.isClosed.isOpen_compl)
  refine ⟨ψ'.restr (O ∩ (U ∩ (γ '' (Icc (-1) 1 \ φ.source))ᶜ)),
    ⟨restr_mem_maximalAtlas _ hψ'a hW, fun x hx => ?_⟩, ?_⟩
  · rw [OpenPartialHomeomorph.restr_source, hW.interior_eq] at hx
    obtain ⟨hxψ, ⟨-, hxT⟩, hxU, hxK⟩ := hx
    constructor
    · intro hxC i hi
      obtain ⟨s, hs, rfl⟩ : x ∈ γ '' Ioo (-1) 1 := himg ▸ ⟨hxC, hxU⟩
      have hsφ : s ∈ φ.source := not_not.1 fun h =>
        hxK (mem_image_of_mem γ ⟨Ioo_subset_Icc_self hs, h⟩)
      have hi0 : i ≠ 0 := fun h => by simp [h] at hi
      show ψ' (γ s) i = 0
      simp [hψ' s hsφ, hi0]
    · intro h
      have hx0 : ψ' x = ψ' x 0 • EuclideanSpace.single 0 1 := eq_smul_single h
      have hs : φ.symm (ψ' x 0) ∈ φ.source := φ.map_target hxT.1
      have hxγ : x = γ (φ.symm (ψ' x 0)) := ψ'.injOn hxψ (hψ _ hs).1 <| by
        rw [hψ' _ hs, φ.right_inv hxT.1, ← hx0]
      rw [hxγ]
      exact (himg.subset (mem_image_of_mem γ hxT.2)).1
  · rw [OpenPartialHomeomorph.restr_source, hW.interior_eq]
    have htφ : t ∈ φ.source := hI.mem_domChart_source
    have ht0 : ψ' (γ t) 0 = φ t := by simp [hψ' t htφ]
    refine ⟨(hψ t htφ).1, ⟨(hψ t htφ).1, ?_⟩, hyU, ?_⟩
    · show ψ' (γ t) 0 ∈ T
      rw [ht0]
      exact ⟨φ.map_source htφ, by rwa [mem_preimage, φ.left_inv htφ]⟩
    · rintro ⟨s, hs, hst⟩
      exact hs.2 (hinj hs.1 (Ioo_subset_Icc_self ht) hst ▸ htφ)

/-- **Local arcs.** A subset `C` of a Hausdorff manifold is near its point `y` a regular embedded
arc exactly when it has an official slice chart of dimension one around `y`. -/
theorem isLocalArc_iff_exists_isSliceChart [T2Space M] (hy : y ∈ C) :
    Skein.IsLocalArc (𝓡 n) C y ↔
      ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), IsSliceChart e C {0}ᶜ ∧
        y ∈ e.source :=
  ⟨fun h => exists_isSliceChart h hy, fun ⟨_, he, hye⟩ => isLocalArc_of_isSliceChart he hy hye⟩

end Published2.Links.Submanifold
