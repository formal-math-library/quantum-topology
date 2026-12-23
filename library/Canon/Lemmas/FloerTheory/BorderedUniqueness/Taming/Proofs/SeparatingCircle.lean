/-
A separating circle of a closed surface has degree zero under every map to the circle.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.CircleSmoothing
import Canon.Lemmas.FloerAnalysis.CLS.DegreeRelation
import Canon.Lemmas.FloerAnalysis.CLS.NoJumpConstant
import Canon.Lemmas.FloerAnalysis.CLS.SmallGenus
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.Manifold.LevelSurfaceComplex
import Canon.Lemmas.Surface.ComplementSides
import Canon.Lemmas.Surface.StandardSmooth

/-!
# Separating circles are null-homologous

The indicator of one side of a smooth separating circle of a closed Riemann surface jumps by the
same non-zero number all along it, so by the degree relation every map to the circle has degree
zero along it.  A closed oriented surface is homeomorphic to a Riemann surface, on which an
isotopy makes the circle smooth.

## Main results

* `FloerTheory.BorderedUniqueness.degree_comp_eq_zero_of_separating`
-/

open Set Filter Metric Topology Function Complex HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis Surface
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- A function locally constant off a simple regular closed curve without jump at a point takes
one value near it off the curve. -/
private theorem exists_eventually_eq_of_hasJump_zero {c : Fin 1 → Circle → X}
    (hc : IsCurveFamily c) {f : X → ℤ} (hf : ∀ p ∉ range (c 0), ∀ᶠ z in 𝓝 p, f z = f p) {θ : ℝ}
    (h0 : HasJump f (c 0) θ 0) :
    ∃ v, ∀ᶠ z in 𝓝 (c 0 (Circle.exp θ)), z ∉ range (c 0) → f z = v := by
  obtain ⟨r, Ψ, hr, -, hΨ, -, hcurve, haxis⟩ := exists_straightening_arc one_ne_zero hc
    hc.contMDiff 0 θ (univ_mem (f := 𝓝 (c 0 (Circle.exp θ))))
  have hrange : ∀ z ∈ Ψ.source, z ∈ range (c 0) ↔ (Ψ z).im = 0 := fun z hz => by
    rw [← haxis z hz]
    exact ⟨fun h => mem_iUnion.2 ⟨0, h⟩, fun h => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      rwa [Subsingleton.elim (0 : Fin 1) k]⟩
  set x := c 0 (Circle.exp θ) with hxdef
  -- each half has one value
  have hhalf : ∀ s : ℝ, ∀ z ∈ ball (0 : ℂ) 1 ∩ {z | 0 < s * z.im},
      ∀ z' ∈ ball (0 : ℂ) 1 ∩ {z | 0 < s * z.im}, f (Ψ.symm z) = f (Ψ.symm z') := by
    intro s z hz z' hz'
    refine ((convex_ball (0 : ℂ) 1).inter
      (convex_halfSpace_gt (s • imCLM).toLinearMap.isLinear 0)).isPreconnected.constant
      (f := fun z => f (Ψ.symm z)) (fun y hy => ?_) hz hz'
    have hyt : y ∈ Ψ.target := hΨ.target_eq ▸ hy.1
    have hoff : Ψ.symm y ∉ range (c 0) := fun h => by
      have h1 := (hrange _ (Ψ.map_target hyt)).1 h
      rw [Ψ.right_inv hyt] at h1
      have := hy.2
      simp [h1] at this
    exact tendsto_nhds_of_eventually_eq
      ((Ψ.continuousAt_symm hyt).continuousWithinAt.eventually (hf _ hoff))
  -- the crossing path
  set σ : ℝ → X := fun ε => Ψ.symm (ε * I)
  have h0t : (0 : ℂ) ∈ Ψ.target := by simp [hΨ.target_eq]
  have hσ0 : σ 0 = x := by
    simp only [σ, Complex.ofReal_zero, zero_mul]
    rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source]
  have hσc : ContinuousAt σ 0 := by
    refine ContinuousAt.comp (g := Ψ.symm) ?_ (by fun_prop)
    simpa using Ψ.continuousAt_symm h0t
  set φ := chartAt ℂ x with hφ
  set D := fderiv ℝ (φ ∘ Ψ.symm) 0 with hD
  have hdiff : HasFDerivAt (φ ∘ Ψ.symm) D 0 :=
    ((hΨ.contDiffOn.differentiableOn one_ne_zero).differentiableAt
      (ball_mem_nhds (0 : ℂ) one_pos)).hasFDerivAt
  have hw : HasDerivAt (fun ε => φ (σ ε)) (D I) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => (ε : ℂ) * I) I 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hdiff) h1
  have hD1 : D 1 = (r : ℂ) * velocity (c 0) (Circle.exp θ) := by
    have h1 : HasDerivAt (fun u : ℝ => φ (Ψ.symm u)) (D 1) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := φ ∘ Ψ.symm) (0 : ℝ) (by simpa using hdiff)
        (by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 0)
    refine h1.unique ((hasDerivAt_curve (hc.contMDiff 0) θ r).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with u hu
    simp only [Function.comp_apply, hφ, hxdef, hcurve u (abs_lt.2 hu)]
  have hne : (conj (coordVelocity (c 0) x (Circle.exp θ)) * D I).im ≠ 0 := by
    have hcv : coordVelocity (c 0) x (Circle.exp θ) = velocity (c 0) (Circle.exp θ) :=
      tangentCoordChange_self (mem_extChartAt_source x)
    have hdet := hΨ.det_pos 0 (mem_ball_self one_pos)
    have heq : D = reCLM.smulRight (D 1) + imCLM.smulRight (D I) := by
      ext z
      conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • I by simp [Complex.re_add_im]]
      rw [map_add, map_smul, map_smul]
      simp
    rw [← hφ, ← hD, heq, det_reCLM_smulRight_add, hD1, map_mul, Complex.conj_ofReal, mul_assoc,
      Complex.im_ofReal_mul] at hdet
    rw [hcv]
    exact fun h => by simp [h] at hdet
  obtain ⟨n, -, hn⟩ := exists_eventually_hasJump (hc.injective 0) (hc.contMDiff 0)
    (hc.velocity_ne_zero 0) (x₀ := x) (θ := θ) (mem_chart_source ℂ x) (f := f)
    (Eventually.of_forall fun y hy => hf y hy)
  obtain ⟨hJ, hpath⟩ := hn.self_of_nhds
  obtain rfl : n = 0 := hJ.unique h0
  obtain ⟨hpos, hneg⟩ := hpath σ hσ0 hσc (D I) hw
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f (σ ε) = f (σ (-ε)) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hneg h).mono fun ε he => by omega
    · exact (hpos h).mono fun ε he => by omega
  obtain ⟨ε, ⟨hε0, hε1⟩, hεeq⟩ :=
    ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsGT one_pos).and heq).exists
  refine ⟨f (σ ε), ?_⟩
  filter_upwards [Ψ.open_source.mem_nhds hΨ.mem_source] with z hz hzo
  have hzt : Ψ z ∈ ball (0 : ℂ) 1 := hΨ.target_eq ▸ Ψ.map_source hz
  conv_lhs => rw [← Ψ.left_inv hz]
  rcases lt_or_gt_of_ne (fun h => hzo ((hrange z hz).2 h)) with h | h
  · rw [hεeq]
    exact hhalf (-1) _ ⟨hzt, by simpa using h⟩ _
      ⟨by simpa [abs_of_pos hε0] using hε1, by simpa using hε0⟩
  · exact hhalf 1 _ ⟨hzt, by simpa using h⟩ _
      ⟨by simpa [abs_of_pos hε0] using hε1, by simpa using hε0⟩

/-- A smooth separating circle of a closed Riemann surface has degree zero under every map to
the circle. -/
private theorem degree_eq_zero_of_smooth [CompactSpace X] [PreconnectedSpace X] {c : Circle → X}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hsep : ¬IsPreconnected (range c)ᶜ)
    (u : C(X, Circle)) : Circle.degree (u.comp ⟨c, hc.isEmbedding.continuous⟩) = 0 := by
  classical
  have hfam : IsCurveFamily fun _ : Fin 1 => c :=
    FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding (fun _ => hc) fun i j h =>
      absurd (Subsingleton.elim i j) h
  obtain ⟨U, V, hU, hV, hd, hUV, haU, haV, -⟩ := exists_open_sides_of_not_isPreconnected
    (fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩) ⟨c, hc.isEmbedding, rfl⟩ hsep
  set f : X → ℤ := fun x => if x ∈ U then 1 else 0 with hfdef
  have hf : ∀ p ∉ range c, ∀ᶠ z in 𝓝 p, f z = f p := fun p hp => by
    rcases (hUV.ge hp : p ∈ U ∪ V) with h | h
    · exact (hU.eventually_mem h).mono fun z hz => by simp [f, h, hz]
    · exact (hV.eventually_mem h).mono fun z hz => by
        simp [f, disjoint_right.1 hd h, disjoint_right.1 hd hz]
  -- the jump is constant along the circle
  have hloc : ∀ θ, ∃ n : ℤ, ∀ᶠ a in 𝓝 θ, HasJump f c a n := fun θ => by
    obtain ⟨n, -, hn⟩ := exists_eventually_hasJump (hfam.injective 0) (hfam.contMDiff 0)
      (hfam.velocity_ne_zero 0) (x₀ := c (Circle.exp θ)) (θ := θ) (mem_chart_source ℂ _) (f := f)
      (Eventually.of_forall fun y hy => hf y hy)
    exact ⟨n, hn.mono fun a ha => ha.1⟩
  choose n hn using hloc
  have hnl : IsLocallyConstant n := (IsLocallyConstant.iff_eventually_eq _).2 fun θ =>
    (hn θ).mono fun a ha => (hn a).self_of_nhds.unique ha
  have hJ : ∀ θ, HasJump f c θ (n 0) := fun θ =>
    hnl.apply_eq_of_preconnectedSpace 0 θ ▸ (hn θ).self_of_nhds
  have hn0 : n 0 ≠ 0 := fun h => by
    obtain ⟨v, hv⟩ := exists_eventually_eq_of_hasJump_zero hfam hf (h ▸ hJ 0)
    obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 hv
    obtain ⟨y, hyO, hyU⟩ := mem_closure_iff.1 (haU (mem_range_self _)) O hOo hxO
    obtain ⟨z, hzO, hzV⟩ := mem_closure_iff.1 (haV (mem_range_self _)) O hOo hxO
    have h1 := hO y hyO (hUV.le (Or.inl hyU))
    have h2 := hO z hzO (hUV.le (Or.inr hzV))
    simp only [f, if_pos hyU, if_neg (disjoint_right.1 hd hzV)] at h1 h2
    omega
  choose H hH using fun _ _ : Fin 1 => Surgery.exists_isCircleLift u hc.isEmbedding.continuous
  have key := sum_jump_mul_degree_eq_zero (m := 1) (fun _ => hfam) (f := f)
    (A := fun _ _ => n 0) (u := u) (H := H)
    (fun i j h => absurd (Subsingleton.elim i j) h)
    (fun p hp => hf p fun h => hp (mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨0, h⟩⟩))
    (fun i k θ _ => hJ θ) hH
    (n := fun _ _ => Circle.degree (u.comp ⟨c, hc.isEmbedding.continuous⟩))
    (fun i k θ => Circle.lift_add_two_pi (f := u.comp ⟨c, hc.isEmbedding.continuous⟩) (hH i k).1
      (hH i k).2 θ)
  simpa [hn0] using key

/-- **A separating circle of a closed surface has degree zero under every map to the circle.** -/
theorem degree_comp_eq_zero_of_separating {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : IsOfType S g 0 0) {a : C(Circle, S)} (ha : IsEmbedding a)
    (hsep : ¬IsPreconnected (range a)ᶜ) (u : C(S, Circle)) : Circle.degree (u.comp a) = 0 := by
  obtain ⟨e₀⟩ := FloerAnalysis.SmallGenus.nonempty_homeomorph_standard hS
  let f := StandardModel.defect g
  obtain ⟨cs, hR, -⟩ := Manifold.exists_riemannSurface_regularLevel
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis) (contDiff_defect g) isOpen_univ
    fun q _ hq =>
      StandardModel.fderiv_defect_ne_zero ((isRegularLevelSet_standard g).mem_iff q |>.2 hq)
  let L := Manifold.levelSurface f univ
  let e : S ≃ₜ L := e₀.trans (Homeomorph.setCongr (Set.ext fun q =>
    ((isRegularLevelSet_standard g).mem_iff q).trans (and_iff_right (mem_univ q)).symm))
  have : T2Space S := e.symm.t2Space
  have := hS.connectedSpace
  have : PreconnectedSpace L := e.surjective.denseRange.preconnectedSpace e.continuous
  have : CompactSpace (standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
  have : CompactSpace L := (e₀.symm.trans e).compactSpace
  obtain ⟨T, c, -, -, -, hc, hcr⟩ := exists_isotopy_smooth_circles (X := L)
    (a := fun _ : Fin 1 => e ∘ a) (fun _ => e.isEmbedding.comp ha)
    (fun i j h => absurd (Subsingleton.elim i j) h) isClosed_empty (fun _ => disjoint_empty _)
  let h₁ : S ≃ₜ L := e.trans (T 1)
  have hr : range (c 0) = h₁ '' range a := by
    rw [hcr 0, range_comp, image_image]
    rfl
  have hsep' : ¬IsPreconnected (range (c 0))ᶜ := fun h => hsep <| by
    rw [hr, ← h₁.image_compl] at h
    exact h₁.isEmbedding.isInducing.isPreconnected_image.1 h
  have h0 := degree_eq_zero_of_smooth (hc 0) hsep' (u.comp (h₁.symm : C(L, S)))
  -- the circle read on the smooth one
  let ρ : C(Circle, Circle) :=
    ⟨fun z => (hc 0).isEmbedding.toHomeomorph.symm ⟨h₁ (a z), hr.ge (mem_image_of_mem _ ⟨z, rfl⟩)⟩,
      (hc 0).isEmbedding.toHomeomorph.symm.continuous.comp
        ((h₁.continuous.comp a.continuous).subtype_mk _)⟩
  have hρ : ∀ z, c 0 (ρ z) = h₁ (a z) := fun z => congrArg Subtype.val
    ((hc 0).isEmbedding.toHomeomorph.apply_symm_apply _)
  have hcomp : u.comp a =
      ((u.comp (h₁.symm : C(L, S))).comp ⟨c 0, (hc 0).isEmbedding.continuous⟩).comp ρ :=
    ContinuousMap.ext fun z => by
      show u (a z) = u (h₁.symm (c 0 (ρ z)))
      rw [hρ, h₁.symm_apply_apply]
  rw [hcomp, Circle.degree_comp, h0, zero_mul]

end FloerTheory.BorderedUniqueness

end
