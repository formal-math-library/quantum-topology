/-
Diffeomorphisms of the surface that move the puncture and match the ends of the arcs.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.DiffeotopyOrientation
import Canon.Lemmas.FloerTheory.BorderedMoves.Steps
import Canon.Lemmas.FloerAnalysis.BP.DiscIsotopy
import Canon.Lemmas.FloerAnalysis.ISO.PathDrag
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Germ
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables

/-!
# Pushes and ends

A point of a surface is pushed along a path by an isotopy with compact support off a closed set,
along a track homotopic to the path off that set.  Two discs with one centre are matched near it
by an isotopy supported close by that fixes the centre.  So, for two bordered diagrams whose ends
have the same directions, every orientation preserving diffeomorphism of the surfaces that
carries the puncture to the puncture becomes a match after such an isotopy.

## Main results

* `FloerTheory.BorderedSides.exists_pushAlong`: the push.
* `FloerTheory.BorderedSides.exists_ambientIsotopy_disc`: matching discs.
* `FloerTheory.BorderedSides.exists_surfaceMatch_of_diffeomorph`: matching ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric BorderedFloer FloerAnalysis FloerTheory.BorderedMoves TopologicalSpace

noncomputable section

namespace FloerTheory.BorderedSides

section Surfaces

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **A push along a path off a closed set.** -/
theorem exists_pushAlong {K : Set S} (hK : IsClosed K) {a b : S} (q : Path a b)
    (hq : ∀ t, q t ∉ K) :
    ∃ (L : Set S) (A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) (p : Path a b) (F : p.Homotopy q),
      IsCompact L ∧ Disjoint L K ∧ (∀ t : unitInterval, p t = A.map t a) ∧ (∀ z, F z ∉ K) ∧
      ∀ t, IsOrientationPreservingOn (A.map t) univ := by
  classical
  set U : Opens S := ⟨Kᶜ, hK.isOpen_compl⟩
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have := HeegaardFloer.SmoothEmbedding.isManifold_real U
  have : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace ℂ U
  have ha : a ∈ U := by simpa [U] using hq 0
  have hb : b ∈ U := by simpa [U] using hq 1
  have : Nonempty U := ⟨⟨a, ha⟩⟩
  let q' : Path (⟨a, ha⟩ : U) ⟨b, hb⟩ :=
    { toFun := fun t => ⟨q t, hq t⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  obtain ⟨C, hC, hCq⟩ := exists_compact_superset (isCompact_range q'.continuous)
  obtain ⟨D⟩ := Isotopy.exists_drag (I := 𝓘(ℝ, ℂ)) (W := interior C) isOpen_interior q'
    fun t => hCq (mem_range_self t)
  have ho : Topology.IsOpenEmbedding (Subtype.val : U → S) := U.isOpen.isOpenEmbedding_subtypeVal
  have hd : ∀ p : U, Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : U → S) p) :=
    fun p => by
      erw [Manifold.mfderiv_opens_subtype_val]
      exact Function.bijective_id
  have hfix : ∀ s p, p ∉ C → D.map s p = p := fun s p hp =>
    D.map_of_notMem s p fun h => hp (interior_subset h)
  have hfix' : ∀ s p, p ∉ C → (D.map s).symm p = p := fun s p hp =>
    D.symm_of_notMem s fun h => hp (interior_subset h)
  obtain ⟨Φ, hΦ, hΦin, hΦ0, hΦout⟩ := Manifold.exists_diffeomorph_family_extend
    (J := 𝓘(ℝ, ℂ)) ho contMDiff_subtype_val hd (g := fun s => D.map s) D.contMDiff_map
    (fun s => (D.map s).bijective)
    (fun s p => BP.bijective_of_det_ne_zero (MOV.det_mfderiv_ne_zero (D.map s) p)) hC hfix
  obtain ⟨Φ', hΦ', hΦin', -, hΦout'⟩ := Manifold.exists_diffeomorph_family_extend
    (J := 𝓘(ℝ, ℂ)) ho contMDiff_subtype_val hd (g := fun s => (D.map s).symm) D.contMDiff_symm
    (fun s => (D.map s).symm.bijective)
    (fun s p => BP.bijective_of_det_ne_zero (MOV.det_mfderiv_ne_zero (D.map s).symm p)) hC hfix'
  set L : Set S := Subtype.val '' C
  have hinv : ∀ s x, (Φ s).symm x = Φ' s x := fun s x => (Φ s).injective <| by
    show Φ s ((Φ s).symm x) = Φ s (Φ' s x)
    rw [Diffeomorph.apply_symm_apply]
    by_cases hx : x ∈ L
    · obtain ⟨w, -, rfl⟩ := hx
      rw [hΦin', hΦin, Diffeomorph.apply_symm_apply]
    · rw [hΦout' s x hx, hΦout s x hx]
  let A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ :=
    { map := Φ
      contMDiff_map := hΦ
      contMDiff_symm := by
        rw [show (fun p : ℝ × S => (Φ p.1).symm p.2) = fun p => Φ' p.1 p.2 from
          funext fun p => hinv p.1 p.2]
        exact hΦ'
      map_zero := hΦ0 0 (funext D.map_zero)
      map_eq_self := fun t x hx => hΦout t x hx }
  obtain ⟨F₀⟩ := D.homotopic
  let p : Path a b :=
    { toFun := fun t => (D.track t : S)
      continuous_toFun := continuous_subtype_val.comp D.track.continuous
      source' := congrArg Subtype.val D.track.source
      target' := congrArg Subtype.val D.track.target }
  let F : p.Homotopy q :=
    { toFun := fun z => (F₀ z : S)
      continuous_toFun := continuous_subtype_val.comp F₀.continuous
      map_zero_left := fun t => congrArg Subtype.val (F₀.map_zero_left t)
      map_one_left := fun t => congrArg Subtype.val (F₀.map_one_left t)
      prop' := fun s t ht => congrArg Subtype.val (F₀.prop' s t ht) }
  refine ⟨L, A, p, F, hC.image continuous_subtype_val, ?_, fun t => ?_, fun z => (F₀ z).2,
    fun t => FarFloer.Signs.isOrientationPreservingOn_of_diffeotopy A.map A.contMDiff_map
      A.map_zero t⟩
  · exact disjoint_left.2 fun x ⟨w, _, hw⟩ hx => w.2 (hw ▸ hx)
  · show (D.track t : S) = Φ t a
    rw [D.track_eq, ← hΦin]

/-- **Two discs with one centre differ near it by an isotopy fixing it.** -/
theorem exists_ambientIsotopy_disc {ψ₀ ψ₁ : ℂ → S} {O₀ O₁ : Set ℂ} (h₀ : BP.IsDisc ψ₀ O₀)
    (h₁ : BP.IsDisc ψ₁ O₁) (hm₀ : (0 : ℂ) ∈ O₀) (hm₁ : (0 : ℂ) ∈ O₁) (hc : ψ₀ 0 = ψ₁ 0)
    {V : Set S} (hV : V ∈ 𝓝 (ψ₀ 0)) :
    ∃ A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Vᶜ, (∀ t, A.map t (ψ₀ 0) = ψ₀ 0) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), A.map 1 (ψ₀ z) = ψ₁ z := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hcont : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ O₀ ∧ ψ₀ z ∈ V :=
    (h₀.isOpen.eventually_mem hm₀).and
      ((h₀.contMDiffOn.continuousOn.continuousAt (h₀.isOpen.mem_nhds hm₀)).eventually_mem hV)
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.1 hcont
  -- the second disc in the coordinate of the first
  set W : Set ℂ := O₁ ∩ ψ₁ ⁻¹' (ψ₀ '' O₀)
  have hW : IsOpen W := h₁.contMDiffOn.continuousOn.isOpen_inter_preimage h₁.isOpen
    (h₀.isOpen_image h₀.isOpen subset_rfl)
  have h0W : (0 : ℂ) ∈ W := ⟨hm₁, 0, hm₀, hc⟩
  set θ : ℂ → ℂ := Function.invFunOn ψ₀ O₀ ∘ ψ₁ with hθ
  have hθ' : ∀ z ∈ W, θ z ∈ O₀ ∧ ψ₀ (θ z) = ψ₁ z := fun z hz =>
    ⟨Function.invFunOn_mem hz.2, Function.invFunOn_eq hz.2⟩
  have hθs : ∀ z ∈ W, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ θ z := fun z hz => by
    obtain ⟨y, hy, hyz⟩ := hz.2
    exact (hyz ▸ (Manifold.isLocalDiffeomorphAt_invFunOn h₀.isOpen h₀.injOn hy
      (h₀.isLocalDiffeomorphAt hy)).contMDiffAt :
        ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Function.invFunOn ψ₀ O₀) (ψ₁ z)).comp z
      (h₁.contMDiffOn.contMDiffAt (h₁.isOpen.mem_nhds hz.1))
  have hθ0 : θ 0 = 0 := by
    show Function.invFunOn ψ₀ O₀ (ψ₁ 0) = 0
    rw [← hc, h₀.injOn.leftInvOn_invFunOn hm₀]
  have hdet : 0 < (fderiv ℝ θ 0).det := by
    have h := det_mfderiv_comp (g := ψ₀) (f := θ) (h₀.mdifferentiableAt (hθ' 0 h0W).1)
      ((hθs 0 h0W).mdifferentiableAt (by simp))
    have he : ψ₀ ∘ θ =ᶠ[𝓝 0] ψ₁ :=
      eventually_of_mem (hW.mem_nhds h0W) fun z hz => (hθ' z hz).2
    rw [he.mfderiv_eq] at h
    have h' := h₁.det_pos 0 hm₁
    rw [h, mfderiv_eq_fderiv (f := θ)] at h'
    exact pos_of_mul_pos_right h' (h₀.det_pos _ (hθ' 0 h0W).1).le
  obtain ⟨Θ, hΘ, hΘ0, hΘθ⟩ := Manifold.exists_supportedFamily_germ hW h0W
    (contMDiffOn_iff_contDiffOn.1 fun z hz => (hθs z hz).contMDiffWithinAt) hθ0 hdet hR
  obtain ⟨A, hA⟩ := h₀.exists_ambientIsotopy (fun z hz => (hRsub hz).1) hΘ
  refine ⟨A.restrict (compl_subset_compl.2 ?_), fun t => ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hRsub hz).2
  · show A.map t (ψ₀ 0) = ψ₀ 0
    rw [hA t 0 hm₀, hΘ0]
  · filter_upwards [hΘθ, h₀.isOpen.mem_nhds hm₀, hW.mem_nhds h0W] with z hz hz₀ hzW
    show A.map 1 (ψ₀ z) = ψ₁ z
    rw [hA 1 z hz₀, hz, (hθ' z hzW).2]

end Surfaces

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}

/-- The inverse of the chart at the puncture is a disc. -/
theorem isDisc_endChart_symm (H : AnalyticBorderedDiagram Z) :
    BP.IsDisc H.endChart.symm (ball 0 1) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  obtain ⟨-, -, htgt, h1, h2⟩ := H.endChart_spec
  have hs := StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn
    H.endChart.open_target h2
  have hs' := StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn
    H.endChart.open_source h1
  refine ⟨isOpen_ball, htgt ▸ hs, htgt ▸ H.endChart.symm.injOn, fun z hz => ?_⟩
  rw [← htgt] at hz
  set x := H.endChart.symm z
  set φ := chartAt ℂ x
  set T : ℂ → ℂ := φ ∘ H.endChart.symm
  have hφ := det_mfderiv_chartAt_pos (y := x) (mem_chart_source ℂ x)
  have hd := (hs.contMDiffAt (H.endChart.open_target.mem_nhds hz)).mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hd' := (hs'.contMDiffAt (H.endChart.open_source.mem_nhds
    (H.endChart.map_target hz))).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hne : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) H.endChart.symm z : ℂ →L[ℝ] ℂ).det ≠ 0 := fun h0 => by
    have h := det_mfderiv_comp (g := H.endChart) (f := H.endChart.symm) hd' hd
    have he : H.endChart ∘ H.endChart.symm =ᶠ[𝓝 z] id :=
      eventually_of_mem (H.endChart.open_target.mem_nhds hz) fun w hw => H.endChart.right_inv hw
    rw [he.mfderiv_eq, mfderiv_id, h0, mul_zero] at h
    have h1 : (ContinuousLinearMap.id ℝ ℂ).det = 1 := by simp [ContinuousLinearMap.det]
    exact one_ne_zero (h1.symm.trans h)
  have hTℂ : DifferentiableAt ℂ T z :=
    ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ x) (mem_chart_source ℂ x)).comp z
      (h2.mdifferentiableAt (H.endChart.open_target.mem_nhds hz))).differentiableAt
  have hcomp := det_mfderiv_comp (g := φ) (f := H.endChart.symm) (x := z)
    (mdifferentiableAt_atlas (chart_mem_atlas ℂ x) (mem_chart_source ℂ x)) hd
  rw [mfderiv_eq_fderiv, (hTℂ.hasFDerivAt.restrictScalars ℝ).fderiv] at hcomp
  refine pos_of_mul_pos_right (hcomp ▸ det_restrictScalars_pos _ fun h1 => ?_) hφ.le
  have hzero : fderiv ℂ T z = 0 := ContinuousLinearMap.ext_ring (h1.trans rfl)
  have h0 : ((0 : ℂ →L[ℂ] ℂ).restrictScalars ℝ).det = 0 := by
    simp [ContinuousLinearMap.det]
  rw [hzero] at hcomp
  exact mul_ne_zero hφ.ne' hne (hcomp.symm.trans h0)

/-- **Matching the ends.**  If the ends have the same directions, an orientation preserving
diffeomorphism of the surfaces carrying the puncture to the puncture becomes a match after an
isotopy supported near the puncture that fixes it. -/
theorem exists_surfaceMatch_of_diffeomorph (hang : H.angle = H'.angle)
    (g : H.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ H'.Surface)
    (hg : IsOrientationPreservingOn g univ) (hp : g H.puncture = H'.puncture)
    {V : Set H'.Surface} (hV : V ∈ 𝓝 H'.puncture) :
    ∃ (m : SurfaceMatch H H') (A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Vᶜ),
      (∀ t, A.map t H'.puncture = H'.puncture) ∧ ∀ x, m.map x = A.map 1 (g x) := by
  have h := isDisc_endChart_symm H
  have h' := isDisc_endChart_symm H'
  have hH : H.endChart.symm 0 = H.puncture := by
    conv_lhs => rw [← H.endChart_spec.2.1]
    exact H.endChart.left_inv H.endChart_spec.1
  have hH' : H'.endChart.symm 0 = H'.puncture := by
    conv_lhs => rw [← H'.endChart_spec.2.1]
    exact H'.endChart.left_inv H'.endChart_spec.1
  have hψ : BP.IsDisc (g ∘ H.endChart.symm) (ball 0 1) :=
    { isOpen := isOpen_ball
      contMDiffOn := g.contMDiff.comp_contMDiffOn h.contMDiffOn
      injOn := g.injective.comp_injOn h.injOn
      det_pos := fun z hz => by
        rw [det_mfderiv_comp (g.mdifferentiable (by simp) _) (h.mdifferentiableAt hz)]
        exact mul_pos (hg _ trivial) (h.det_pos z hz) }
  obtain ⟨A, hA0, hA1⟩ := exists_ambientIsotopy_disc hψ h' (mem_ball_self one_pos)
    (mem_ball_self one_pos) (by rw [Function.comp_apply, hH, hp, hH']) (V := V)
    (by rw [Function.comp_apply, hH, hp]; exact hV)
  have hfix : ∀ t, A.map t H'.puncture = H'.puncture := fun t => by
    simpa [hH, hp] using hA0 t
  refine ⟨⟨g.trans (A.map 1), fun x _ => ?_, ?_, fun q => ?_⟩, A, hfix, fun x => rfl⟩
  · have hc : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g.trans (A.map 1)) x =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (A.map 1) (g x)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x) :=
      mfderiv_comp x ((A.map 1).mdifferentiable (by simp) _) (g.mdifferentiable (by simp) x)
    rw [hc]
    exact lt_of_lt_of_eq (mul_pos (FarFloer.Signs.isOrientationPreservingOn_of_diffeotopy A.map
      A.contMDiff_map A.map_zero 1 (g x) trivial) (hg x trivial)) (det_comp_clm _ _).symm
  · show A.map 1 (g H.puncture) = H'.puncture
    rw [hp, hfix]
  · have ht : Tendsto (fun r : ℝ => (r : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I))
        (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun r : ℝ => (r : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I))
        |>.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually hA1, Ioo_mem_nhdsGT one_pos] with r hr hr01
    exact ⟨r, hr01, by simpa [hang] using hr⟩

end FloerTheory.BorderedSides

end
