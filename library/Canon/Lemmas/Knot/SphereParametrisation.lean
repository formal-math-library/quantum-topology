/-
A sphere of Euclidean three-space which is a disc away from a chart disc is the image of the
round sphere under a diffeomorphism of a neighbourhood.
-/
import Canon.Lemmas.Knot.SpherePlane
import Canon.Lemmas.Knot.SpherePuncture
import Canon.Lemmas.Knot.PlaneStereographic
import Canon.Lemmas.Schoenflies.SmoothShell
import Canon.Lemmas.Schoenflies.Smooth.Presented

/-!
# From a punctured sphere to a diffeomorphism near the round sphere

Let `S` be a subset of `ℝ³` and `φ` a chart of `ℝ³`, with target containing the closed ball of
radius two, that carries `S` to the plane `y₀ = 0`, and suppose that the complement in `S` of the
open unit disc of the chart is a two-sided spanning surface of genus zero of the unit circle of
the chart.  Then `S` is the image of the unit sphere under a smooth injective map, with positive
Jacobian determinant, of a neighbourhood of the unit sphere
(`Knot.exists_contDiffOn_near_sphere_of_puncture`).

By `Knot.exists_plane_parametrisation` the set `S` minus the centre of the chart is the image of
the plane under an injective immersion `d` which near infinity is the chart composed with the
inversion in the unit circle.  The map `g` of `ℝ³` minus the origin which is `d` composed with
the stereographic projection from the pole `(1, 0, 0)` (`Knot.planeStereo`), and the centre of
the chart on the ray through that pole, is smooth: near the ray it is the inverse of the chart
composed with the stereographic projection from the opposite pole
(`Knot.inversion_planeStereo`).  It is constant along the rays, injective on the unit sphere
with image `S`, and its derivative is injective on the tangent planes of the sphere
(`Knot.eq_zero_of_fderiv_planeStereo_eq_zero`), so
`Schoenflies.exists_det_pos_nhds_sphere` applies.

A smooth sphere (`Knot.IsSmoothSphere`) has such a chart (`Knot.IsSmoothSphere.exists_puncture`),
so it is the image of the round sphere under a diffeomorphism of a neighbourhood
(`Knot.IsSmoothSphere.exists_contDiffOn_near_sphere`), and hence, by the smooth Schoenflies
theorem (`Knot.isPresentedSphere_image_sphere`), the image of the round sphere under a
homeomorphism of `ℝ³` which is smooth off one point (`Knot.IsSmoothSphere.isPresentedSphere`).
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

variable {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}

/-- The inverse of a chart of `ℝ³`, restricted to the plane `y₀ = 0`, is smooth at the points
`u` with `|u| ≤ 2` when the target of the chart contains the closed ball of radius two. -/
theorem contDiffAt_symm_levelPoint
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆ φ.target) {u : ℂ}
    (hu : ‖u‖ ≤ 2) : ContDiffAt ℝ ∞ (fun u : ℂ => φ.symm (levelPoint 0 u)) u := by
  have hφs : ContDiffOn ℝ ∞ φ.symm φ.target :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hφ)
  have ht : levelPoint 0 u ∈ φ.target := by
    apply hball
    rwa [mem_closedBall_zero_iff, norm_levelPoint_zero]
  exact (hφs.contDiffAt (φ.open_target.mem_nhds ht)).comp u (contDiff_levelPoint 0).contDiffAt

/-- The inverse of a chart of `ℝ³`, restricted to the plane `y₀ = 0`, has injective differential
at the points `u` with `|u| < 2` when the target of the chart contains the closed ball of radius
two. -/
theorem injective_fderiv_symm_levelPoint
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆ φ.target) {u : ℂ}
    (hu : ‖u‖ < 2) :
    Function.Injective (fderiv ℝ (fun u : ℂ => φ.symm (levelPoint 0 u)) u) := by
  have hφc : ContDiffOn ℝ ∞ φ φ.source :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas hφ)
  have htar : ∀ v : ℂ, ‖v‖ < 2 → levelPoint 0 v ∈ φ.target := by
    intro v hv
    apply hball
    rw [mem_closedBall_zero_iff, norm_levelPoint_zero]
    exact hv.le
  refine injective_fderiv_of_eventually_leftInverse (g := fun x => planeCoord (φ x))
    ((contDiffAt_symm_levelPoint hφ hball hu.le).differentiableAt (by simp)) ?_ ?_
  · exact (contDiff_planeCoord.contDiffAt.comp _ (hφc.contDiffAt
      (φ.open_source.mem_nhds (φ.map_target (htar u hu))))).differentiableAt (by simp)
  · have hopen : IsOpen {v : ℂ | ‖v‖ < 2} := isOpen_lt continuous_norm continuous_const
    filter_upwards [hopen.mem_nhds hu] with v hv
    rw [φ.right_inv (htar v hv), planeCoord_levelPoint]

/-- **A sphere which is a disc away from a chart disc is the image of the round sphere.**  Let
`φ` be a chart of `ℝ³`, with target containing the closed ball of radius two, that carries the
set `S` to the plane `y₀ = 0`, and suppose that `S` minus the open unit disc of the chart is a
two-sided spanning surface of genus zero of the unit circle of the chart.  Then there are an open
neighbourhood `U` of the unit sphere and a map `Φ`, smooth and injective on `U` with positive
Jacobian determinant there, which carries the unit sphere onto `S`. -/
theorem exists_contDiffOn_near_sphere_of_puncture {S : Set (EuclideanSpace ℝ (Fin 3))}
    {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆ φ.target)
    (hS : φ '' (φ.source ∩ S) = φ.target ∩ {y | y 0 = 0})
    (hK : ∀ t : ℝ, K₀ 0 t = φ.symm !₂[0, Real.cos t, Real.sin t])
    (hF : IsOrientedSpan K₀ (S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1}) ν)
    (h0 : Surface.IsOfType ↥(S \ φ.symm '' {y | y 0 = 0 ∧ ‖y‖ < 1}) 0 1 0) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 3)))
      (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsOpen U ∧ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ U ∧ ContDiffOn ℝ ∞ Φ U ∧
      Set.InjOn Φ U ∧ (∀ x ∈ U, 0 < (fderiv ℝ Φ x).det) ∧
      Φ '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 = S := by
  classical
  obtain ⟨d, hd, hdinj, hdimm, hdrange, ρ₀, -, hρ₀1, hdout⟩ :=
    exists_plane_parametrisation hφ hball hS hK hF h0
  have hone : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have hmone : (-1 : ℝ) ^ 2 = 1 := by norm_num
  -- the centre of the chart is a point of the set
  have hcS : φ.symm 0 ∈ S := by
    have h1 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ φ.target ∩ {y | y 0 = 0} :=
      ⟨hball (Metric.mem_closedBall_self (by norm_num)), by simp⟩
    rw [← hS] at h1
    obtain ⟨x, ⟨hx, hxS⟩, hx0⟩ := h1
    rwa [← hx0, φ.left_inv hx]
  -- the ray through the pole
  obtain ⟨R, hR⟩ : ∃ R : Set (EuclideanSpace ℝ (Fin 3)),
      R = {y | planeCoord y = 0 ∧ 0 ≤ y 0} := ⟨_, rfl⟩
  have hRmem : ∀ y, y ∈ R ↔ planeCoord y = 0 ∧ 0 ≤ y 0 := fun y => by rw [hR]; rfl
  have hRcl : IsClosed R := by
    rw [hR]
    exact (isClosed_eq contDiff_planeCoord.continuous continuous_const).inter
      (isClosed_le continuous_const
        (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin 3) => y 0))
  have hRsmul : ∀ (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)), 0 < t → (t • y ∈ R ↔ y ∈ R) := by
    intro t y ht
    rw [hRmem, hRmem, planeCoord_smul, smul_eq_zero]
    have h1 : (t • y) 0 = t * y 0 := by simp
    rw [h1]
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨h2.resolve_left ht.ne', nonneg_of_mul_nonneg_right h3 ht⟩
    · rintro ⟨h2, h3⟩
      exact ⟨Or.inr h2, mul_nonneg ht.le h3⟩
  have hden : ∀ y, y ∉ R → 0 < ‖y‖ - 1 * y 0 := fun y hy =>
    planeStereo_denom_pos hone (by rw [one_mul]; exact fun h => hy ((hRmem y).2 h))
  have hne0 : ∀ y, y ∉ R → y ≠ 0 := by
    rintro y hy rfl
    exact hy ((hRmem 0).2 ⟨by simp [planeCoord]; rfl, by simp⟩)
  -- the map
  obtain ⟨g, hg⟩ : ∃ g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      g = fun y => if y ∈ R then φ.symm 0 else d (planeStereo 1 y) := ⟨_, rfl⟩
  have hg_on : ∀ y, y ∈ R → g y = φ.symm 0 := fun y hy => by
    rw [hg]
    exact if_pos hy
  have hg_off : ∀ y, y ∉ R → g y = d (planeStereo 1 y) := fun y hy => by
    rw [hg]
    exact if_neg hy
  have hg_smul : ∀ (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)), 0 < t → g (t • y) = g y := by
    intro t y ht
    by_cases hy : y ∈ R
    · rw [hg_on y hy, hg_on _ ((hRsmul t y ht).2 hy)]
    · rw [hg_off y hy, hg_off _ fun h => hy ((hRsmul t y ht).1 h), planeStereo_smul ht]
  -- the map near the ray
  obtain ⟨V, hV⟩ : ∃ V : Set (EuclideanSpace ℝ (Fin 3)),
      V = {y | 0 < ‖y‖ + y 0} ∩ planeStereo (-1) ⁻¹' Metric.ball 0 1 := ⟨_, rfl⟩
  have hVmem : ∀ y, y ∈ V ↔ 0 < ‖y‖ + y 0 ∧ ‖planeStereo (-1) y‖ < 1 := fun y => by
    rw [hV]
    simp
  have hVne : ∀ y : EuclideanSpace ℝ (Fin 3), 0 < ‖y‖ + y 0 →
      y ≠ 0 ∧ ‖y‖ - -1 * y 0 ≠ 0 := by
    intro y hy
    refine ⟨?_, by linarith⟩
    rintro rfl
    simp at hy
  have hVo : IsOpen V := by
    rw [hV]
    have hB : IsOpen {y : EuclideanSpace ℝ (Fin 3) | 0 < ‖y‖ + y 0} :=
      isOpen_lt continuous_const (continuous_norm.add (by fun_prop))
    refine ContinuousOn.isOpen_inter_preimage (fun y hy => ?_) hB Metric.isOpen_ball
    exact (contDiffAt_planeStereo (hVne y hy).1 (hVne y hy).2).continuousAt.continuousWithinAt
  have hRV : ∀ y, y ∈ R → y ≠ 0 → y ∈ V := by
    intro y hy hy0
    obtain ⟨h1, h2⟩ := (hRmem y).1 hy
    refine (hVmem y).2 ⟨by linarith [norm_pos_iff.2 hy0], ?_⟩
    rw [planeStereo, h1, smul_zero, norm_zero]
    exact one_pos
  have hg_V : ∀ y, y ∈ V → g y = φ.symm (levelPoint 0 (planeStereo (-1) y)) := by
    intro y hy
    obtain ⟨h1, h2⟩ := (hVmem y).1 hy
    by_cases hyR : y ∈ R
    · rw [hg_on y hyR, planeStereo, ((hRmem y).1 hyR).1, smul_zero, levelPoint_zero_zero]
    · have ha := hden y hyR
      have h3 : ‖planeStereo (-1) y‖ = ‖planeStereo 1 y‖⁻¹ :=
        norm_planeStereo_neg hone ha.ne' (by rw [one_mul]; exact h1.ne')
      have h4 : 1 < ‖planeStereo 1 y‖ := by
        rw [h3] at h2
        rcases (inv_lt_one_iff₀.1 h2) with h5 | h5
        · exfalso
          have h6 : planeStereo 1 y = 0 := norm_le_zero_iff.1 h5
          rw [planeStereo, smul_eq_zero] at h6
          have h7 : planeCoord y = 0 := h6.resolve_left (inv_ne_zero ha.ne')
          have h8 := norm_sq_eq_add_norm_planeCoord_sq y
          rw [h7, norm_zero] at h8
          have h9 : 0 ≤ y 0 := by
            by_contra hneg
            rw [not_le] at hneg
            nlinarith [norm_nonneg y]
          exact hyR ((hRmem y).2 ⟨h7, h9⟩)
        · exact h5
      rw [hg_off y hyR, hdout _ (by linarith),
        inversion_planeStereo hone ha.ne' (by rw [one_mul]; exact h1.ne')]
  -- smoothness
  have hev_off : ∀ y, y ∉ R → g =ᶠ[𝓝 y] d ∘ planeStereo 1 := by
    intro y hy
    filter_upwards [hRcl.isOpen_compl.mem_nhds hy] with z hz
    exact hg_off z hz
  have hev_V : ∀ y, y ∈ V →
      g =ᶠ[𝓝 y] (fun u : ℂ => φ.symm (levelPoint 0 u)) ∘ planeStereo (-1) := by
    intro y hy
    filter_upwards [hVo.mem_nhds hy] with z hz
    exact hg_V z hz
  have hst_off : ∀ y, y ∉ R → ContDiffAt ℝ ∞ (planeStereo 1) y := fun y hy =>
    contDiffAt_planeStereo (hne0 y hy) (hden y hy).ne'
  have hst_V : ∀ y, y ∈ V → ContDiffAt ℝ ∞ (planeStereo (-1)) y := fun y hy =>
    contDiffAt_planeStereo (hVne y ((hVmem y).1 hy).1).1 (hVne y ((hVmem y).1 hy).1).2
  have hgs : ContDiffOn ℝ ∞ g {0}ᶜ := by
    intro y hy
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hyR : y ∈ R
    · have hyV := hRV y hyR hy
      exact ((contDiffAt_symm_levelPoint hφ hball (by linarith [((hVmem y).1 hyV).2])).comp y
        (hst_V y hyV)).congr_of_eventuallyEq (hev_V y hyV)
    · exact (hd.contDiffAt.comp y (hst_off y hyR)).congr_of_eventuallyEq (hev_off y hyR)
  -- the unit sphere
  have hsph : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 → x ∈ R → x = levelPoint 1 0 := by
    intro x hx hxR
    obtain ⟨h1, h2⟩ := (hRmem x).1 hxR
    have h3 := norm_sq_eq_add_norm_planeCoord_sq x
    rw [h1, norm_zero, hx] at h3
    have h4 : x 0 = 1 := by nlinarith
    rw [← levelPoint_planeCoord x, h1, h4]
  have hpole : levelPoint 1 0 ∈ R := (hRmem _).2 ⟨by simp, by simp⟩
  have hpole1 : ‖levelPoint 1 (0 : ℂ)‖ = 1 := by
    have h1 := norm_levelPoint_sq 1 0
    rw [norm_zero] at h1
    have h2 : ‖levelPoint 1 (0 : ℂ)‖ ^ 2 = 1 ^ 2 := by rw [h1]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h2
  have hoff_range : ∀ y, y ∉ R → g y ∈ S \ {φ.symm 0} := fun y hy => by
    rw [hg_off y hy, ← hdrange]
    exact mem_range_self _
  have hinj : InjOn g (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    intro x hx x' hx' h
    rw [mem_sphere_zero_iff_norm] at hx hx'
    by_cases hxR : x ∈ R <;> by_cases hxR' : x' ∈ R
    · rw [hsph x hx hxR, hsph x' hx' hxR']
    · exact absurd (by rw [← h, hg_on x hxR]; rfl) (hoff_range x' hxR').2
    · exact absurd (by rw [h, hg_on x' hxR']; rfl) (hoff_range x hxR).2
    · rw [hg_off x hxR, hg_off x' hxR'] at h
      have h1 := hdinj h
      have hdx : 1 - 1 * x 0 ≠ 0 := by
        have := hden x hxR
        rw [hx] at this
        exact this.ne'
      have hdx' : 1 - 1 * x' 0 ≠ 0 := by
        have := hden x' hxR'
        rw [hx'] at this
        exact this.ne'
      rw [← planeStereoInv_planeStereo hone hx hdx, h1, planeStereoInv_planeStereo hone hx' hdx']
  have himg : g '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 = S := by
    apply Subset.antisymm
    · rintro _ ⟨x, -, rfl⟩
      by_cases hxR : x ∈ R
      · rw [hg_on x hxR]
        exact hcS
      · exact (hoff_range x hxR).1
    · intro y hy
      by_cases hy0 : y = φ.symm 0
      · exact ⟨levelPoint 1 0, mem_sphere_zero_iff_norm.2 hpole1, by rw [hg_on _ hpole, hy0]⟩
      · have h1 : y ∈ range d := by
          rw [hdrange]
          exact ⟨hy, hy0⟩
        obtain ⟨u, rfl⟩ := h1
        have hn := norm_planeStereoInv hone u
        refine ⟨planeStereoInv 1 u, mem_sphere_zero_iff_norm.2 hn, ?_⟩
        have hnR : planeStereoInv 1 u ∉ R := by
          intro hR'
          have h2 := hsph _ hn hR'
          have h3 := planeStereoInv_denom hone u
          rw [hn, h2] at h3
          have h4 : (0 : ℝ) < ‖u‖ ^ 2 + 1 := by positivity
          simp at h3
          linarith
        rw [hg_off _ hnR, planeStereo_planeStereoInv hone]
  have hdiff : ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → DifferentiableAt ℝ g x := fun x hx =>
    ((hgs x hx).contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
  have hx0 : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, x ≠ 0 := by
    rintro x hx rfl
    simp at hx
  obtain ⟨U, Φ, hU, hSU, hΦ, hΦinj, hdet, hΦS⟩ := Schoenflies.exists_det_pos_nhds_sphere
    (g := g) isOpen_compl_singleton (fun x hx => hx0 x hx) hgs hinj
    (fun x hx => fderiv_apply_self_eq_zero_of_forall_smul (hdiff x (hx0 x hx))
      fun t ht => hg_smul t x ht)
    (by
      intro x hx w hw hxw
      have hxn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
      by_cases hxR : x ∈ R
      · have hxV := hRV x hxR (hx0 x hx)
        obtain ⟨h1, h2⟩ := (hVmem x).1 hxV
        have hD := contDiffAt_symm_levelPoint hφ hball (u := planeStereo (-1) x) (by linarith)
        rw [(hev_V x hxV).fderiv_eq, fderiv_comp x (hD.differentiableAt (by simp))
          ((hst_V x hxV).differentiableAt (by simp))] at hw
        have h3 : fderiv ℝ (planeStereo (-1)) x w = 0 :=
          injective_fderiv_symm_levelPoint hφ hball (by linarith) (by simpa using hw)
        exact eq_zero_of_fderiv_planeStereo_eq_zero hmone hxn
          (by rw [hxn] at h1; linarith) h3 hxw
      · rw [(hev_off x hxR).fderiv_eq, fderiv_comp x (hd.differentiable (by simp) _)
          ((hst_off x hxR).differentiableAt (by simp))] at hw
        have h3 : fderiv ℝ (planeStereo 1) x w = 0 := hdimm _ (by simpa using hw)
        have hdx : 1 - 1 * x 0 ≠ 0 := by
          have := hden x hxR
          rw [hxn] at this
          exact this.ne'
        exact eq_zero_of_fderiv_planeStereo_eq_zero hone hxn hdx h3 hxw)
  exact ⟨U, Φ, hU, hSU, hΦ, hΦinj, hdet, hΦS.trans himg⟩

/-- **A smooth sphere is the image of the round sphere under a diffeomorphism of a
neighbourhood.**  For every smooth sphere `S` of `ℝ³` there are an open neighbourhood `U` of the
unit sphere and a map `Φ`, smooth and injective on `U` with positive Jacobian determinant there,
which carries the unit sphere onto `S`. -/
theorem IsSmoothSphere.exists_contDiffOn_near_sphere {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsSmoothSphere S) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 3)))
      (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsOpen U ∧ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ U ∧ ContDiffOn ℝ ∞ Φ U ∧
      Set.InjOn Φ U ∧ (∀ x ∈ U, 0 < (fderiv ℝ Φ x).det) ∧
      Φ '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 = S := by
  obtain ⟨φ, K₀, ν, hφ, hball, hφS, hK, hF, h0⟩ := hS.exists_puncture
  exact exists_contDiffOn_near_sphere_of_puncture hφ hball hφS hK hF h0

/-- **Smooth Schoenflies theorem for smooth spheres of `ℝ³`.**  Every smooth sphere of `ℝ³` is
a presented sphere: the image of the unit sphere under a homeomorphism of `ℝ³` which is smooth,
with positive Jacobian determinant, off the origin, and the image of the origin can be any point
of a non-empty open set. -/
theorem IsSmoothSphere.isPresentedSphere {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsSmoothSphere S) : IsPresentedSphere S := by
  obtain ⟨U, Φ, hU, hSU, hΦ, hinj, hdet, rfl⟩ := hS.exists_contDiffOn_near_sphere
  exact isPresentedSphere_image_sphere hU hSU hΦ hinj hdet

end Knot
