/-
A box at a point of the edge of a spanning surface in which it is a half-plane.
-/
import Canon.Knot.SpanningSurface
import Canon.Lemmas.GordonLitherland.CrosscapSurface
import Canon.Lemmas.Knot.SeifertCap
import Canon.Lemmas.Knot.SeifertNormal
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Skein.Fibred.CompactLinearise

/-!
# A box at the edge of a spanning surface

At a point of a component of the link some smooth chart of a ball turns the spanning surface into
the half-plane of the model and the component into the edge line, with the parameter of the
component proportional to the position on the line, and with either orientation.

## Main definitions

* `Knot.GordonLitherland.EdgeBox`: such a chart, with a smooth map of space that extends it.

## Main results

* `Knot.GordonLitherland.exists_edgeBox`.
-/

open Set Metric Filter Knot.GordonLitherland.Crosscap
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.GordonLitherland

variable {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3} {j : Fin n}

/-- A chart of the ball of radius twenty in which the surface is the half-plane of the model and
the component is the edge line, parametrised in proportion. -/
structure EdgeBox (L : Link (𝓡 3) E3 n) (F : Set E3) (j : Fin n) where
  /-- The chart, from the model to space. -/
  chart : OpenPartialHomeomorph E3 E3
  /-- A smooth map of space that extends the chart. -/
  map : E3 → E3
  /-- The parameter of the component that belongs to one unit of the line. -/
  scale : ℝ
  /-- The chart is defined on the ball. -/
  source_eq : chart.source = ball 0 20
  /-- The map extends the chart. -/
  eqOn : ∀ p ∈ ball (0 : E3) 20, chart p = map p
  /-- The chart and its inverse are smooth. -/
  mem_groupoid : chart ∈ contDiffGroupoid ∞ (𝓡 3)
  /-- The map is smooth. -/
  contDiff_map : ContDiff ℝ ∞ map
  /-- The parameter grows along the line. -/
  scale_pos : 0 < scale
  /-- The line in the ball is a short arc of the component. -/
  scale_lt : 32 * scale < Real.pi
  /-- The surface is the half-plane. -/
  mem_iff : ∀ p ∈ ball (0 : E3) 20, map p ∈ F ↔ p ∈ halfPlane
  /-- The link is the edge line. -/
  mem_carrier_iff : ∀ p ∈ ball (0 : E3) 20, map p ∈ L.carrier ↔ p ∈ edgeLine
  /-- The component runs along the line in proportion. -/
  apply_line : ∀ s : ℝ, vec 0 (-2) s ∈ ball (0 : E3) 20 →
    L j (scale * s) = map (vec 0 (-2) s)
  /-- The map is regular at the centre. -/
  det_ne_zero : (fderiv ℝ map 0).det ≠ 0

/-- The reflection of the height of the model. -/
def heightFlip : E3 ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => vec (-x 0) (x 1) (x 2)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [vec]; ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [vec]
      invFun := fun x => vec (-x 0) (x 1) (x 2)
      left_inv := fun x => by ext i; fin_cases i <;> simp [vec]
      right_inv := fun x => by ext i; fin_cases i <;> simp [vec] }

/-- The reflection of the height in coordinates. -/
theorem heightFlip_apply (x : E3) : heightFlip x = vec (-x 0) (x 1) (x 2) := rfl

/-- The reflection of the height preserves lengths. -/
theorem norm_heightFlip (x : E3) : ‖heightFlip x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [heightFlip_apply]

/-- The reflection of the height reverses orientation. -/
theorem det_heightFlip : (heightFlip : E3 →L[ℝ] E3).det = -1 := by
  show LinearMap.det ((heightFlip : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) = -1
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, heightFlip_apply]

/-- **The box turned over.**  It has the opposite orientation. -/
def EdgeBox.flip (B : EdgeBox L F j) : EdgeBox L F j where
  chart := heightFlip.toHomeomorph.toOpenPartialHomeomorph.trans B.chart
  map := fun p => B.map (heightFlip p)
  scale := B.scale
  source_eq := by
    ext x
    simp [B.source_eq, norm_heightFlip]
  eqOn p hp := B.eqOn _ (by simpa [norm_heightFlip] using hp)
  mem_groupoid := (contDiffGroupoid ∞ (𝓡 3)).trans
    (toOpenPartialHomeomorph_mem_contDiffGroupoid _ heightFlip.contDiff heightFlip.symm.contDiff)
    B.mem_groupoid
  contDiff_map := B.contDiff_map.comp heightFlip.contDiff
  scale_pos := B.scale_pos
  scale_lt := B.scale_lt
  mem_iff p hp := by
    rw [B.mem_iff _ (by simpa [norm_heightFlip] using hp)]
    simp [halfPlane, heightFlip_apply]
  mem_carrier_iff p hp := by
    rw [B.mem_carrier_iff _ (by simpa [norm_heightFlip] using hp)]
    simp [edgeLine, heightFlip_apply]
  apply_line s hs := by
    rw [B.apply_line s hs]
    congr 1
    simp [heightFlip_apply]
  det_ne_zero := by
    have h : HasFDerivAt (fun p => B.map (heightFlip p))
        ((fderiv ℝ B.map 0).comp (heightFlip : E3 →L[ℝ] E3)) 0 := by
      have h0 := (B.contDiff_map.differentiable (by simp) (heightFlip 0)).hasFDerivAt.comp
        (0 : E3) heightFlip.hasFDerivAt
      rw [map_zero] at h0
      exact h0
    rw [h.fderiv]
    show LinearMap.det ((fderiv ℝ B.map 0 : E3 →ₗ[ℝ] E3) ∘ₗ
      ((heightFlip : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3)) ≠ 0
    rw [LinearMap.det_comp]
    refine mul_ne_zero B.det_ne_zero ?_
    exact det_heightFlip.trans_ne (by norm_num)

/-- The box turned over has the opposite sign. -/
theorem EdgeBox.det_flip (B : EdgeBox L F j) :
    (fderiv ℝ B.flip.map 0).det = -(fderiv ℝ B.map 0).det := by
  have h : HasFDerivAt B.flip.map
      ((fderiv ℝ B.map 0).comp (heightFlip : E3 →L[ℝ] E3)) 0 := by
    have h0 := (B.contDiff_map.differentiable (by simp) (heightFlip 0)).hasFDerivAt.comp
      (0 : E3) heightFlip.hasFDerivAt
    rw [map_zero] at h0
    exact h0
  rw [h.fderiv]
  show LinearMap.det ((fderiv ℝ B.map 0 : E3 →ₗ[ℝ] E3) ∘ₗ
    ((heightFlip : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3)) = -(fderiv ℝ B.map 0).det
  rw [LinearMap.det_comp]
  show (fderiv ℝ B.map 0).det * (heightFlip : E3 →L[ℝ] E3).det = _
  rw [det_heightFlip, mul_neg_one]

/-- The parametrisation of the edge chart of `L j`. -/
private theorem exists_edgeParametrisation (hF : L.IsSpanningSurface F) (j : Fin n) :
    ∃ (Φ : E3 → E3) (V : Set E3) (A : E3 ≃L[ℝ] E3), IsOpen V ∧ (0 : E3) ∈ V ∧
      ContDiffOn ℝ ∞ Φ V ∧ HasFDerivAt Φ (A : E3 →L[ℝ] E3) 0 ∧
      (∀ y ∈ V, (Φ y ∈ F ↔ y 0 = 0 ∧ 0 ≤ y 1) ∧ (Φ y ∈ L.carrier ↔ y 0 = 0 ∧ y 1 = 0)) ∧
      ∀ t : ℝ, vec 0 0 t ∈ V → Φ (vec 0 0 t) = L j t := by
  obtain ⟨φ, hφ, hpφ, hφF, hφC⟩ := hF.2.2.2 (L j 0) (mem_iUnion.2 ⟨j, 0, rfl⟩)
  have hmemF : ∀ v ∈ φ.source, v ∈ F ↔ φ v 0 = 0 ∧ 0 ≤ φ v 1 := fun v hv => by
    refine ⟨fun h => (hφF.subset (mem_image_of_mem φ ⟨hv, h⟩)).2, fun h => ?_⟩
    obtain ⟨v', ⟨hv', hv'F⟩, e⟩ := hφF.superset ⟨φ.map_source hv, h⟩
    rwa [← φ.injOn hv' hv e]
  have hmemC : ∀ v ∈ φ.source, v ∈ L.carrier ↔ φ v 0 = 0 ∧ φ v 1 = 0 := fun v hv => by
    refine ⟨fun h => (hφC.subset (mem_image_of_mem φ ⟨hv, h⟩)).2, fun h => ?_⟩
    obtain ⟨v', ⟨hv', hv'F⟩, e⟩ := hφC.superset ⟨φ.map_source hv, h⟩
    rwa [← φ.injOn hv' hv e]
  have hφs : ContDiffOn ℝ ∞ φ φ.source :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas hφ)
  have hψs : ContDiffOn ℝ ∞ φ.symm φ.target :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hφ)
  set T : Set ℝ := L j ⁻¹' φ.source with hT
  have hTo : IsOpen T := φ.open_source.preimage (L.contDiff j).continuous
  set f : ℝ → ℝ := fun t => φ (L j t) 2 with hf
  have hfs : ContDiffOn ℝ ∞ f T :=
    (contDiff_euclidean.1 contDiff_id 2).comp_contDiffOn
      (hφs.comp (L.contDiff j).contDiffOn fun t ht => ht)
  have hline : ∀ t ∈ T, φ (L j t) = vec 0 0 (f t) := fun t ht => by
    obtain ⟨h0, h1⟩ := (hmemC _ ht).1 (mem_iUnion.2 ⟨j, t, rfl⟩)
    exact eq_vec_iff.2 ⟨h0, h1, rfl⟩
  have h0T : (0 : ℝ) ∈ T := hpφ
  have hf' : deriv f 0 ≠ 0 := by
    intro hzero
    have hd : HasDerivAt (fun t => φ (L j t)) (fderiv ℝ φ (L j 0) (deriv (L j) 0)) 0 :=
      (differentiableAt_chart hφ hpφ).hasFDerivAt.comp_hasDerivAt 0
        ((L.contDiff j).differentiable (by simp) 0).hasDerivAt
    have hz : fderiv ℝ φ (L j 0) (deriv (L j) 0) = 0 := by
      ext i
      have h1 : HasDerivAt (fun t => φ (L j t) i) (fderiv ℝ φ (L j 0) (deriv (L j) 0) i) 0 :=
        (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ T := hTo.mem_nhds h0T
      have key : ∀ k : Fin 3, k ≠ 2 → HasDerivAt (fun t => φ (L j t) k) 0 0 := fun k hk =>
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hev.mono fun t ht => by
          show φ (L j t) k = 0
          rw [hline t ht]
          fin_cases k <;> simp at hk ⊢)
      fin_cases i
      · exact h1.unique (key 0 (by decide))
      · exact h1.unique (key 1 (by decide))
      · exact h1.deriv.symm.trans hzero
    have := fderiv_chart_symm_comp hφ hpφ (deriv (L j) 0)
    rw [hz, map_zero] at this
    exact L.deriv_ne_zero j 0 this.symm
  set G : E3 → E3 := fun y => vec (y 0) (y 1) (f (y 2)) with hG
  set W : Set E3 := {y | y 2 ∈ T} with hW
  have hWo : IsOpen W := hTo.preimage (PiLp.continuous_apply 2 _ 2)
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : E3 => q i := contDiff_euclidean.1 contDiff_id
  have hGs : ContDiffOn ℝ ∞ G W := contDiffOn_euclidean.2 fun i => by
    fin_cases i
    · exact (hc 0).contDiffOn
    · exact (hc 1).contDiffOn
    · exact hfs.comp (hc 2).contDiffOn fun y hy => hy
  set V : Set E3 := W ∩ G ⁻¹' φ.target with hV
  have hVo : IsOpen V := hGs.continuousOn.isOpen_inter_preimage hWo φ.open_target
  have h0G : G 0 = φ (L j 0) := by
    rw [hline 0 h0T, hG]
    rfl
  have h0V : (0 : E3) ∈ V := by
    refine ⟨by simpa [hW] using h0T, ?_⟩
    rw [mem_preimage, h0G]
    exact φ.map_source hpφ
  set Φ : E3 → E3 := fun y => φ.symm (G y) with hΦ
  have hΦs : ContDiffOn ℝ ∞ Φ V := hψs.comp (hGs.mono inter_subset_left) fun y hy => hy.2
  have hd0 : HasFDerivAt Φ ((fderiv ℝ φ.symm (φ (L j 0))).comp (fderiv ℝ G 0)) 0 := by
    have h1 : DifferentiableAt ℝ φ.symm (G 0) :=
      ((hψs.differentiableOn (by simp)).differentiableAt (φ.open_target.mem_nhds h0V.2))
    have h2 : DifferentiableAt ℝ G 0 :=
      (hGs.differentiableOn (by simp)).differentiableAt (hWo.mem_nhds h0V.1)
    have := h1.hasFDerivAt.comp (0 : E3) h2.hasFDerivAt
    rwa [h0G] at this
  have hGd : ∀ (x : E3) (i : Fin 3), fderiv ℝ G 0 x i =
      if i = 2 then deriv f 0 * x 2 else x i := by
    intro x i
    have h2 : DifferentiableAt ℝ G 0 :=
      (hGs.differentiableOn (by simp)).differentiableAt (hWo.mem_nhds h0V.1)
    have hi : HasFDerivAt (fun y => G y i)
        ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp (fderiv ℝ G 0)) 0 :=
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp (0 : E3) h2.hasFDerivAt
    have hP : ∀ k : Fin 3, HasFDerivAt (fun y : E3 => y k)
        (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) 0 := fun k =>
      (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt
    fin_cases i
    · exact DFunLike.congr_fun (hi.unique (hP 0)) x
    · exact DFunLike.congr_fun (hi.unique (hP 1)) x
    · have hfd : HasDerivAt f (deriv f 0) ((fun y : E3 => y 2) 0) :=
        ((hfs.differentiableOn (by simp)).differentiableAt (hTo.mem_nhds h0T)).hasDerivAt
      have h3 : HasFDerivAt (fun y : E3 => f (y 2))
          (deriv f 0 • (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ)) 0 :=
        hfd.comp_hasFDerivAt (f := fun y : E3 => y 2) (0 : E3) (hP 2)
      exact DFunLike.congr_fun (hi.unique h3) x
  have hinj : Function.Injective ((fderiv ℝ φ.symm (φ (L j 0))).comp (fderiv ℝ G 0)) := by
    intro x y h
    have h' := congrArg (fderiv ℝ φ (L j 0)) h
    simp only [ContinuousLinearMap.comp_apply, fderiv_chart_comp_symm hφ hpφ] at h'
    ext i
    have hi := congrArg (fun z : E3 => z i) h'
    simp only [hGd] at hi
    split_ifs at hi with h2
    · subst h2
      exact mul_left_cancel₀ hf' hi
    · exact hi
  let A : E3 ≃L[ℝ] E3 :=
    (LinearEquiv.ofInjectiveEndo _ hinj : E3 ≃ₗ[ℝ] E3).toContinuousLinearEquiv
  have hA : (A : E3 →L[ℝ] E3) = (fderiv ℝ φ.symm (φ (L j 0))).comp (fderiv ℝ G 0) :=
    ContinuousLinearMap.ext fun _ => rfl
  refine ⟨Φ, V, A, hVo, h0V, hΦs, hA ▸ hd0, fun y hy => ?_, fun t ht => ?_⟩
  · have hm : Φ y ∈ φ.source := φ.map_target hy.2
    have hy' : φ (Φ y) = G y := φ.right_inv hy.2
    rw [hmemF _ hm, hmemC _ hm, hy']
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have htT : t ∈ T := ht.1
    show φ.symm (vec 0 0 (f t)) = L j t
    rw [← hline t htT, φ.left_inv htT]

/-- **A box at the edge, of either orientation.** -/
theorem exists_edgeBox (hF : L.IsSpanningSurface F) (j : Fin n) {e : ℝ} (he : e = 1 ∨ e = -1) :
    ∃ B : EdgeBox L F j, Real.sign (fderiv ℝ B.map 0).det = e := by
  obtain ⟨Φ, V, A, hV, h0V, hΦ, hA, hmem, hline⟩ := exists_edgeParametrisation hF j
  obtain ⟨Γ, h0Γ, hΓV, hΓ, hΓs, hΓs'⟩ :=
    Manifold.exists_openPartialHomeomorph_contDiffOn hV h0V hΦ hA
  obtain ⟨ρ, hρ, Θ, hΘ, hρΓ, hΘeq⟩ := Skein.Fibred.exists_contDiff_eqOn_closedBall
    Γ.open_source h0Γ hΓs
  have hd0 : fderiv ℝ Θ 0 = (A : E3 →L[ℝ] E3) := by
    refine ((hA.congr_of_eventuallyEq ?_)).fderiv
    filter_upwards [closedBall_mem_nhds (0 : E3) hρ] with x hx
    rw [hΘeq x hx, hΓ]
  have hdet0 : (fderiv ℝ Θ 0).det ≠ 0 := by
    rw [hd0]
    exact (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
  set c : E3 := vec 0 2 0 with hc
  have hcn : ‖c‖ = 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    norm_num [hc]
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (fderiv ℝ Θ (r • c)).det ≠ 0 ∧ 22 * r ≤ ρ ∧
      32 * r < Real.pi := by
    refine (eventually_nhdsWithin_of_eventually_nhds ?_).and
      ((eventually_nhdsWithin_of_eventually_nhds ?_).and
      (eventually_nhdsWithin_of_eventually_nhds ?_))
    · refine ((ContinuousLinearMap.continuous_det.comp ((hΘ.continuous_fderiv (by simp)).comp
        (continuous_id.smul continuous_const))).tendsto 0).eventually
          (isOpen_ne.mem_nhds ?_)
      simpa using hdet0
    · exact ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero 22)).eventually
        (eventually_le_nhds hρ)
    · exact ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero 32)).eventually
        (eventually_lt_nhds Real.pi_pos)
  obtain ⟨r, ⟨hdet, hr22, hr32⟩, hr⟩ := (hev.and self_mem_nhdsWithin).exists
  replace hr : 0 < r := hr
  set H : E3 ≃ₜ E3 := (Homeomorph.addRight c).trans (Homeomorph.smulOfNeZero r hr.ne') with hH
  have hHa : ∀ p, H p = r • (p + c) := fun p => rfl
  have hin : ∀ p ∈ ball (0 : E3) 20, r • (p + c) ∈ closedBall (0 : E3) ρ := by
    intro p hp
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    rw [mem_ball_zero_iff] at hp
    nlinarith [norm_add_le p c]
  have hHs : ContDiff ℝ ∞ H := by
    rw [show (H : E3 → E3) = fun p => r • (p + c) from funext hHa]
    exact (contDiff_id.add contDiff_const).const_smul r
  have hHi : ContDiff ℝ ∞ H.symm := by
    have : (H.symm : E3 → E3) = fun q => r⁻¹ • q - c := funext fun q => by
      apply H.injective
      rw [H.apply_symm_apply, hHa, sub_add_cancel, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    rw [this]
    exact (contDiff_id.const_smul r⁻¹).sub contDiff_const
  have hΓg : Γ ∈ contDiffGroupoid ∞ (𝓡 3) := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · simpa [contDiffPregroupoid] using hΓs
    · simpa [contDiffPregroupoid] using hΓs'
  set e' := (H.toOpenPartialHomeomorph.trans Γ).restr (ball 0 20) with he'
  have hsrc : e'.source = ball 0 20 := by
    rw [he', OpenPartialHomeomorph.restr_source' _ _ isOpen_ball, inter_eq_right]
    intro p hp
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      univ_inter, mem_preimage]
    exact hρΓ (hin p hp)
  have hgr : e' ∈ contDiffGroupoid ∞ (𝓡 3) := by
    rw [he']
    exact closedUnderRestriction' (G := contDiffGroupoid ∞ (𝓡 3))
      ((contDiffGroupoid ∞ (𝓡 3)).trans
        (toOpenPartialHomeomorph_mem_contDiffGroupoid H hHs hHi) hΓg) isOpen_ball
  have hval : ∀ p ∈ ball (0 : E3) 20, Θ (r • (p + c)) = Φ (r • (p + c)) ∧
      r • (p + c) ∈ V := fun p hp =>
    ⟨(hΘeq _ (hin p hp)).trans (hΓ _), hΓV (hρΓ (hin p hp))⟩
  let B : EdgeBox L F j :=
    { chart := e'
      map := fun p => Θ (r • (p + c))
      scale := r
      source_eq := hsrc
      eqOn := fun p hp => by
        show Γ (H p) = Θ (r • (p + c))
        rw [hHa, hΘeq _ (hin p hp)]
      mem_groupoid := hgr
      contDiff_map := hΘ.comp ((contDiff_id.add contDiff_const).const_smul r)
      scale_pos := hr
      scale_lt := hr32
      mem_iff := fun p hp => by
        rw [(hval p hp).1, (hmem _ (hval p hp).2).1]
        simp [halfPlane, hc, hr.ne']
        exact fun _ => ⟨fun h1 => by nlinarith, fun h1 => by nlinarith⟩
      mem_carrier_iff := fun p hp => by
        rw [(hval p hp).1, (hmem _ (hval p hp).2).2]
        simp [edgeLine, hc, hr.ne']
        exact fun _ => ⟨fun h1 => by nlinarith, fun h1 => by rw [h1]; ring⟩
      apply_line := fun s hs => by
        have he : r • (vec 0 (-2) s + c) = vec 0 0 (r * s) := by
          rw [eq_vec_iff]
          simp [hc]
        have := (hval _ hs).1
        rw [he] at this
        rw [he, this, hline _ (he ▸ (hval _ hs).2)]
      det_ne_zero := by
        have hd : HasFDerivAt (fun p => Θ (r • (p + c)))
            ((fderiv ℝ Θ (r • c)).comp (r • ContinuousLinearMap.id ℝ E3)) 0 := by
          have h0 := (hΘ.differentiable (by simp) (r • ((0 : E3) + c))).hasFDerivAt.comp (0 : E3)
            (((hasFDerivAt_id (0 : E3)).add_const c).const_smul r)
          rw [zero_add] at h0
          exact h0
        rw [hd.fderiv]
        show LinearMap.det ((fderiv ℝ Θ (r • c) : E3 →ₗ[ℝ] E3) ∘ₗ
          (r • (LinearMap.id : E3 →ₗ[ℝ] E3))) ≠ 0
        rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id]
        exact mul_ne_zero hdet (by positivity) }
  rcases lt_or_gt_of_ne B.det_ne_zero with h | h
  · rcases he with rfl | rfl
    · exact ⟨B.flip, by rw [B.det_flip]; exact Real.sign_of_pos (by linarith)⟩
    · exact ⟨B, Real.sign_of_neg h⟩
  · rcases he with rfl | rfl
    · exact ⟨B, Real.sign_of_pos h⟩
    · exact ⟨B.flip, by rw [B.det_flip]; exact Real.sign_of_neg (by linarith)⟩

end Knot.GordonLitherland
