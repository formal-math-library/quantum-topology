/-
A diffeomorphism of the plane that carries a round circle to a smooth Jordan curve of the disc.
-/
import Canon.Lemmas.FurtherTheory.CurveFloer.MarkedDisc
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.Manifold.BallNormalise

/-!
# Motions of the disc

A smooth Jordan curve in the open unit disc bounds a disc.  Read in the coordinates of the plane
that shrink it to the open unit disc, this disc is the image of the closed unit disc under a
diffeomorphism with compact support.  So the curve is the image of a round circle under a
diffeomorphism that does not move the points outside the unit disc, and a point inside the curve
may be taken to be the image of the centre.

## Main results

* `FurtherTheory.CurveFloer.exists_discMotion`: the diffeomorphism.
-/

open Set Metric Function Jordan FloerAnalysis.CPT
open scoped ContDiff

noncomputable section

namespace FurtherTheory.CurveFloer

/-- The contraction of the plane to the open unit disc keeps the orientation. -/
theorem planeDet_fderiv_univUnitBall_pos (u : ℂ) :
    0 < planeDet (fderiv ℝ (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℂ ℂ) u) := by
  set φ : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univUnitBall
  have hφ : ContDiff ℝ ∞ φ := OpenPartialHomeomorph.contDiff_univUnitBall
  have hs : ∀ v, ContDiffAt ℝ ∞ φ.symm (φ v) := fun v =>
    OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
      (isOpen_ball.mem_nhds (φ.map_source (mem_univ v)))
  have hne : ∀ v, planeDet (fderiv ℝ φ v) ≠ 0 := fun v h => by
    have h1 := planeDet_fderiv_comp (F := φ.symm) (G := φ) (z := v)
      ((hs v).differentiableAt (by simp)) (hφ.differentiable (by simp) v)
    rw [h, mul_zero, show ⇑φ.symm ∘ ⇑φ = id from funext fun w => φ.left_inv (mem_univ w),
      fderiv_id, planeDet_id] at h1
    exact one_ne_zero h1
  have h0 : fderiv ℝ φ 0 = ContinuousLinearMap.id ℝ ℂ := by
    have h1 : HasFDerivAt (fun x : ℂ => (√(1 + ‖x‖ ^ 2))⁻¹)
        (fderiv ℝ (fun x : ℂ => (√(1 + ‖x‖ ^ 2))⁻¹) 0) 0 := by
      refine DifferentiableAt.hasFDerivAt ?_
      have h2 : ContDiff ℝ ∞ fun x : ℂ => 1 + ‖x‖ ^ 2 := contDiff_const.add (contDiff_norm_sq ℝ)
      refine ((h2.sqrt fun x => by positivity).inv fun x => ?_).differentiable (by simp) 0
      exact (Real.sqrt_pos.2 (by positivity)).ne'
    have h2 := h1.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ))
    refine (HasFDerivAt.congr_fderiv h2 ?_).fderiv
    ext v
    simp
  by_contra hle
  obtain ⟨w, hw⟩ := intermediate_value_univ u 0
    (continuous_planeDet.comp (hφ.continuous_fderiv (by simp)))
    ⟨not_lt.1 hle, by
      simp only [comp_apply, h0]
      exact planeDet_id ▸ zero_le_one⟩
  exact hne w hw

/-- **A smooth Jordan curve in the unit disc is carried to a round circle** by a diffeomorphism
that does not move the points outside the disc and takes the centre to a given point inside the
curve. -/
theorem exists_discMotion {γ : Circle → ℂ} (hγ : Continuous γ) (hinj : Injective γ)
    (hsm : ∀ p ∈ range γ, PlaneCurve.IsCurveAt (range γ) p) (hb : range γ ⊆ ball 0 1) {p : ℂ}
    (hp : p ∈ inside (range γ)) :
    ∃ (r : ℝ) (D D' : ℂ → ℂ), r ∈ Ioo (0 : ℝ) 1 ∧ ContDiff ℝ ∞ D ∧ ContDiff ℝ ∞ D' ∧
      (∀ z, D' (D z) = z) ∧ (∀ z, D (D' z) = z) ∧ D 0 = p ∧ (∀ z, 1 ≤ ‖z‖ → D z = z) ∧
      D '' sphere 0 r = range γ := by
  have hJ : IsJordanCurve (range γ) := ⟨γ, hγ, hinj, rfl⟩
  obtain ⟨β, hβ⟩ := exists_cellMap_sphere hγ hinj hsm
  have hS : IsJordanCurve (sphere (0 : ℂ) 1) := isJordanCurve_sphere one_pos
  obtain ⟨O, hO, hcO, hs, hi, hd⟩ := hβ.exists_isOpen hS
  have hcell : cell (range γ) ⊆ ball 0 1 := by
    obtain ⟨z, hz, hmax⟩ := (isCompact_range hγ).exists_isMaxOn (range_nonempty γ)
      continuous_norm.continuousOn
    have h1 : range γ ⊆ closedBall 0 ‖z‖ := fun w hw => mem_closedBall_zero_iff.2 (hmax hw)
    exact (union_subset (inside_subset_closedBall h1) h1).trans
      (closedBall_subset_ball (mem_ball_zero_iff.1 (hb hz)))
  -- the disc in the coordinates of the plane
  set φ : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univUnitBall with hφdef
  have hφ : ContDiff ℝ ∞ φ := OpenPartialHomeomorph.contDiff_univUnitBall
  have hφs : ContDiffOn ℝ ∞ φ.symm (ball 0 1) :=
    OpenPartialHomeomorph.contDiffOn_univUnitBall_symm
  have hl : ∀ u, φ.symm (φ u) = u := fun u => φ.left_inv (mem_univ u)
  have hr : ∀ w ∈ ball (0 : ℂ) 1, φ (φ.symm w) = w := fun w hw => φ.right_inv hw
  have hφinj : Injective φ := fun u v h => by rw [← hl u, h, hl v]
  have hφpos := planeDet_fderiv_univUnitBall_pos
  have hspos : ∀ w ∈ ball (0 : ℂ) 1, 0 < planeDet (fderiv ℝ φ.symm w) := fun w hw => by
    have h1 := planeDet_fderiv_comp (F := φ.symm) (G := φ) (z := φ.symm w)
      (by
        rw [hr w hw]
        exact (hφs.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp))
      (hφ.differentiable (by simp) _)
    rw [show ⇑φ.symm ∘ ⇑φ = id from funext hl, fderiv_id, planeDet_id, hr w hw] at h1
    exact (mul_pos_iff_of_pos_right (hφpos _)).1 (h1 ▸ one_pos)
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, β z ∈ ball (0 : ℂ) 1 := fun z hz =>
    hcell (hβ.image_cell hS ▸ mem_image_of_mem β (cell_sphere one_pos ▸ hz))
  set W := O ∩ β ⁻¹' ball 0 1
  have hW : IsOpen W := hs.continuousOn.isOpen_inter_preimage hO isOpen_ball
  have hβat : ∀ z ∈ W, ContDiffAt ℝ ∞ β z := fun z hz => hs.contDiffAt (hO.mem_nhds hz.1)
  have hψd : ∀ z ∈ W, 0 < planeDet (fderiv ℝ (φ.symm ∘ β) z) := fun z hz => by
    rw [planeDet_fderiv_comp
      ((hφs.contDiffAt (isOpen_ball.mem_nhds hz.2)).differentiableAt (by simp))
      ((hβat z hz).differentiableAt (by simp))]
    exact mul_pos (hspos _ hz.2) (hd z hz.1)
  have hDW : closedBall (0 : ℂ) 1 ⊆ W := fun z hz =>
    ⟨hcO (cell_sphere one_pos ▸ hz), hmem z hz⟩
  obtain ⟨Θ, hΘ, hΘe⟩ := Manifold.exists_supportedFamily_eqOn_ball hW hDW
    (hφs.comp (hs.mono inter_subset_left) fun z hz => hz.2)
    (fun z hz w hw e => hi hz.1 hw.1 (φ.symm.injOn hz.2 hw.2 e))
    (fun z hz => bijective_of_planeDet_ne_zero (hψd z hz).ne')
    (det_eq_planeDet _ ▸ hψd 0 (hDW (mem_closedBall_self zero_le_one)))
  obtain ⟨R, hR, hRe⟩ := hΘ.exists_conj isOpen_univ hφ.contDiffOn hφinj.injOn
    fun u _ => bijective_of_planeDet_ne_zero (hφpos u).ne'
  obtain ⟨R', hR', hinv⟩ := hR.exists_inverse
  have hRφ : ∀ u ∈ closedBall (0 : ℂ) 1, R 1 (φ u) = β u := fun u hu => by
    rw [hRe 1 u (mem_univ u), hΘe.self_of_nhdsSet u hu]
    exact hr _ (hmem u hu)
  have hφ0 : φ 0 = 0 := OpenPartialHomeomorph.univUnitBall_apply_zero
  -- push the image of the centre to the given point
  have hR0 : R 1 0 ∈ inside (range γ) := by
    have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
    rw [← hφ0, hRφ 0 h0, ← hβ.image_inside hS, inside_sphere one_pos]
    exact mem_image_of_mem β (mem_ball_self one_pos)
  obtain ⟨e, -, he, hep⟩ := FloerAnalysis.BP.exists_diffeomorph_push (S := ℂ)
    (isOpen_inside hJ.isCompact.isClosed) hJ.isConnected_inside.isPreconnected hR0 hp
  have hout : ∀ z, 1 ≤ ‖z‖ → R 1 z = z := fun z hz => by
    obtain ⟨C, -, hC, hid⟩ := hR.2.2.2
    refine hid 1 z fun h => ?_
    obtain ⟨u, -, rfl⟩ := hC h
    exact hz.not_gt (mem_ball_zero_iff.1 (φ.map_source (mem_univ u)))
  have h2 : (0 : ℝ) < √2 := by positivity
  have hφS : φ '' sphere 0 1 = sphere 0 (√2)⁻¹ := by
    have hφu : ∀ u : ℂ, ‖u‖ = 1 → φ u = (√2)⁻¹ • u := fun u hu => by
      rw [hφdef, OpenPartialHomeomorph.univUnitBall_apply, hu, one_pow, one_add_one_eq_two]
    refine Subset.antisymm ?_ fun w hw => ⟨√2 • w, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hu ⊢
      rw [hφu u hu, norm_smul, hu, mul_one, norm_inv, Real.norm_of_nonneg h2.le]
    all_goals
      have hw1 : ‖√2 • w‖ = 1 := by
        rw [norm_smul, mem_sphere_zero_iff_norm.1 hw, Real.norm_of_nonneg h2.le,
          mul_inv_cancel₀ h2.ne']
    · exact mem_sphere_zero_iff_norm.2 hw1
    · rw [hφu _ hw1, inv_smul_smul₀ h2.ne']
  refine ⟨(√2)⁻¹, fun z => e (R 1 z), fun z => R' 1 (e.symm z),
    ⟨inv_pos.2 h2, inv_lt_one_of_one_lt₀ (Real.lt_sqrt_of_sq_lt (by norm_num))⟩,
    (contMDiff_iff_contDiff.1 e.contMDiff).comp (hR.contDiff 1),
    (hR'.contDiff 1).comp (contMDiff_iff_contDiff.1 e.symm.contMDiff), fun z => ?_, fun z => ?_,
    hep, fun z hz => ?_, ?_⟩
  · simp [(hinv 1 z).1]
  · simp [(hinv 1 (e.symm z)).2]
  · show e (R 1 z) = z
    rw [hout z hz]
    exact he z fun h => hz.not_gt (mem_ball_zero_iff.1 (hcell (inside_subset_cell _ h)))
  · rw [← hφS, image_image]
    refine (image_congr fun u hu => ?_).trans hβ.image_eq
    rw [hRφ u (sphere_subset_closedBall hu)]
    exact he _ fun h => h.1 (hβ.image_eq ▸ mem_image_of_mem β hu)

end FurtherTheory.CurveFloer
