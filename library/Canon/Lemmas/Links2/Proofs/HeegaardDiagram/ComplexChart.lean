import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Other.Proofs.Floer.Heegaard.CurveSystem
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Orientation

/-!
# Crossing charts read on a Riemann surface

At a crossing of an alpha and a beta curve the proofs use a positive chart onto the whole plane in
which the curves are the two axes. The official crossing charts have complex values and fill the
unit disc. An orientation-preserving diffeomorphism from a Riemann surface turns the first into the
second.

## Main definitions

* `Published2.Links.HeegaardDiagram.complexOrientation`: the orientation of the complex plane.
* `Published2.Links.HeegaardDiagram.pullChart`: a crossing chart read on the Riemann surface.

## Main results

* `Published2.Links.HeegaardDiagram.exists_straightening`: the crossing chart onto the unit disc.
-/

open Set Filter Metric Topology Function Module FloerAnalysis
open Canon.Floer.Heegaard
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.HeegaardDiagram

/-- The orientation of the complex plane for which `1, i` is a positive frame. -/
def complexOrientation : Orientation ℝ ℂ (Fin (finrank ℝ ℂ)) :=
  (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation

/-- The complex plane as the euclidean plane. -/
private def coords : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

private theorem coords_apply (z : ℂ) : coords z = !₂[z.re, z.im] := by
  ext i
  fin_cases i <;> simp [coords, Complex.orthonormalBasisOneI]

/-- The coordinates of the complex plane preserve orientation. -/
private theorem preservesOrientation_coords : Canon.PreservesOrientation
    (coords : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearMap complexOrientation
    (Canon.euclideanOrientation 2) := by
  refine Canon.preservesOrientation_of_isPositiveFrame coords.bijective
    (Canon.isPositiveFrame_orientation_self _)
    (finrank_euclideanSpace_fin.trans Complex.finrank_real_complex.symm) ?_
  have h : Canon.frameMap (coords : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearMap
      (finrank_euclideanSpace_fin.trans Complex.finrank_real_complex.symm)
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)) =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm) := by
    funext i
    obtain ⟨j, rfl⟩ : ∃ j : Fin 2, i = Fin.cast finrank_euclideanSpace_fin.symm j :=
      ⟨Fin.cast finrank_euclideanSpace_fin i, rfl⟩
    ext l
    fin_cases j <;> fin_cases l <;>
      simp [Canon.frameMap, coords_apply, Basis.reindex_apply]
  rw [h]
  exact Canon.isPositiveFrame_orientation_self _

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Canon.ManifoldOrientation (𝓡 2) S}
  (Φ : X ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ S) {p : X}

omit [RiemannSurface X] in
/-- Let a diffeomorphism from a Riemann surface preserve orientation at a point. Read in the complex
chart at that point and in a positive chart of the other surface, it has positive determinant. -/
private theorem det_fderiv_pos (hΦ : Canon.PreservesOrientation
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ p : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearMap
      complexOrientation (o.orient (Φ p)))
    {c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} (hc : IsPositiveChart o c)
    (hp : Φ p ∈ c.source) :
    0 < (fderiv ℝ (coords.symm ∘ c ∘ Φ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)).det := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) c (Φ p) :=
    (contMDiffAt_of_mem_maximalAtlas hc.1 hp).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) Φ p := Φ.contMDiff.mdifferentiable (by simp) p
  have h3 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) coords.symm (c (Φ p)) :=
    coords.symm.differentiable.differentiableAt.mdifferentiableAt
  have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (coords.symm ∘ c ∘ Φ) p =
      fderiv ℝ (coords.symm ∘ c ∘ Φ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) := by
    rw [MDifferentiableAt.mfderiv (h3.comp p (h1.comp p h2))]
    simp only [mfld_simps, fderivWithin_univ]
    rfl
  rw [← h, mfderiv_comp p h3 (h1.comp p h2), mfderiv_comp p h1 h2, mfderiv_eq_fderiv,
    coords.symm.fderiv]
  refine (Canon.preservesOrientation_self_iff_det_pos _ complexOrientation).1 ?_
  exact (hΦ.comp (hc.2 _ hp)).comp (preservesOrientation_coords.symm (B := coords.symm.toLinearMap)
    fun y => coords.apply_symm_apply y)

section PullChart

variable {m k : ℕ} {H : CurveSystem S m k}

/-- A crossing chart of a system of curves, read on the Riemann surface with complex values. -/
def pullChart (c : H.CrossingChart o (Φ p)) : OpenPartialHomeomorph X ℂ :=
  Φ.toHomeomorph.toOpenPartialHomeomorph.trans
    (c.chart.trans coords.symm.toHomeomorph.toOpenPartialHomeomorph)

variable (c : H.CrossingChart o (Φ p))

omit [RiemannSurface X] in
private theorem pullChart_apply (x : X) : pullChart Φ c x = coords.symm (c.chart (Φ x)) := rfl

omit [RiemannSurface X] in
private theorem pullChart_symm_apply (z : ℂ) :
    (pullChart Φ c).symm z = Φ.symm (c.chart.symm (coords z)) := rfl

omit [RiemannSurface X] in
private theorem mem_pullChart_source {x : X} :
    x ∈ (pullChart Φ c).source ↔ Φ x ∈ c.chart.source := by simp [pullChart]

omit [RiemannSurface X] in
private theorem pullChart_target : (pullChart Φ c).target = univ := by
  ext z
  simp [pullChart, c.target_eq]

omit [RiemannSurface X] in
/-- The chart is smooth. -/
theorem contMDiffOn_pullChart :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (pullChart Φ c) (pullChart Φ c).source :=
  coords.symm.contDiff.contMDiff.comp_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas c.isPositive.1).comp Φ.contMDiff.contMDiffOn
      fun _ hx => (mem_pullChart_source Φ c).1 hx)

omit [RiemannSurface X] in
/-- Its inverse is smooth. -/
theorem contMDiff_pullChart_symm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (pullChart Φ c).symm := by
  have h1 : ContMDiff (𝓡 2) (𝓡 2) ∞ c.chart.symm := by
    rw [← contMDiffOn_univ, ← c.target_eq]
    exact contMDiffOn_symm_of_mem_maximalAtlas c.isPositive.1
  exact Φ.symm.contMDiff.comp (h1.comp coords.contDiff.contMDiff)

omit [RiemannSurface X] in
/-- The crossing lies in its domain. -/
theorem mem_source_pullChart : p ∈ (pullChart Φ c).source :=
  (mem_pullChart_source Φ c).2 c.mem_source

omit [RiemannSurface X] in
/-- In this chart the curves are the real and the imaginary axis. -/
theorem pullChart_axes {x : X} (hx : x ∈ (pullChart Φ c).source) :
    (Φ x ∈ H.alphaUnion ↔ (pullChart Φ c x).im = 0) ∧
      (Φ x ∈ H.betaUnion ↔ (pullChart Φ c x).re = 0) := by
  have h2 : ∀ v : EuclideanSpace ℝ (Fin 2), (coords.symm v).re = v 0 ∧ (coords.symm v).im = v 1 :=
    fun v => by
      have h := coords_apply (coords.symm v)
      rw [coords.apply_symm_apply] at h
      exact ⟨(congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h).symm,
        (congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) h).symm⟩
  have h := (mem_pullChart_source Φ c).1 hx
  rw [c.alpha_iff _ h, c.beta_iff _ h, pullChart_apply, (h2 _).1, (h2 _).2]
  exact ⟨Iff.rfl, Iff.rfl⟩

end PullChart

/-- **Crossing charts on a Riemann surface.** A diffeomorphism from a Riemann surface that preserves
orientation turns a crossing chart of a system of curves, shrunk, into a positive chart onto the
unit disc in which the curves are the axes. -/
theorem exists_straightening {m k : ℕ} {H : CurveSystem S m k} {A B : Set X}
    (hA : ∀ x, x ∈ A ↔ Φ x ∈ H.alphaUnion) (hB : ∀ x, x ∈ B ↔ Φ x ∈ H.betaUnion)
    (hΦ : Canon.PreservesOrientation
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ p : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearMap
      complexOrientation (o.orient (Φ p)))
    (c : H.CrossingChart o (Φ p)) :
    ∃ Ψ : OpenPartialHomeomorph X ℂ, IsStraightening 1 p Ψ ∧
      (∀ x ∈ Ψ.source, (x ∈ A ↔ (Ψ x).im = 0) ∧ (x ∈ B ↔ (Ψ x).re = 0)) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ ball (0 : ℂ) 1, Φ (Ψ.symm z) = c.chart.symm (δ • !₂[z.re, z.im]) := by
  set ψ := chartAt ℂ p
  set E := pullChart Φ c
  have hEt : E.target = univ := pullChart_target Φ c
  have hpE : p ∈ E.source := mem_source_pullChart Φ c
  have hEp : E p = 0 := by rw [pullChart_apply, c.apply_eq_zero, map_zero]
  have hE0 : E.symm 0 = p := by rw [← hEp, E.left_inv hpE]
  have hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ E.symm := contMDiff_pullChart_symm Φ c
  have hE' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ E E.source := contMDiffOn_pullChart Φ c
  set N : Set ℂ := E.symm ⁻¹' ψ.source
  have hN : IsOpen N := ψ.open_source.preimage hs.continuous
  have h0N : (0 : ℂ) ∈ N := by
    show E.symm 0 ∈ ψ.source
    rw [hE0]
    exact mem_chart_source ℂ p
  set K : ℂ → ℂ := ψ ∘ E.symm
  have hK : ContDiffOn ℝ ∞ K N := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := p)).comp hs.contMDiffOn fun z hz => hz)
  set T : ℂ → ℂ := E ∘ ψ.symm
  have hT : ContDiffOn ℝ ∞ T (ψ.target ∩ ψ.symm ⁻¹' E.source) := contMDiffOn_iff_contDiffOn.1
    (hE'.comp ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := p)).mono inter_subset_left)
      fun z hz => hz.2)
  have hTo : IsOpen (ψ.target ∩ ψ.symm ⁻¹' E.source) :=
    ψ.symm.isOpen_inter_preimage E.open_source
  have hpT : ψ p ∈ ψ.target ∩ ψ.symm ⁻¹' E.source :=
    ⟨mem_chart_target ℂ p, by
      rwa [mem_preimage, ψ.left_inv (mem_chart_source ℂ p)]⟩
  have hTp : T (ψ p) = 0 := by
    show E (ψ.symm (ψ p)) = 0
    rw [ψ.left_inv (mem_chart_source ℂ p), hEp]
  -- the determinant is positive near zero
  have hdet : 0 < (fderiv ℝ K 0).det := by
    have h1 : 0 < (fderiv ℝ T (ψ p)).det :=
      det_fderiv_pos Φ hΦ (c := c.chart) c.isPositive c.mem_source
    have hid : K ∘ T =ᶠ[𝓝 (ψ p)] id := by
      filter_upwards [hTo.mem_nhds hpT] with z hz
      show ψ (E.symm (E (ψ.symm z))) = z
      rw [E.left_inv hz.2, ψ.right_inv hz.1]
    have h2 := fderiv_comp (ψ p)
      (hTp ▸ (hK.differentiableOn (by simp)).differentiableAt (hN.mem_nhds h0N) :
        DifferentiableAt ℝ K (T (ψ p)))
      ((hT.differentiableOn (by simp)).differentiableAt (hTo.mem_nhds hpT))
    rw [hid.fderiv_eq, fderiv_id, hTp] at h2
    have h3 := congrArg ContinuousLinearMap.det h2
    have h4 : ((fderiv ℝ K 0).comp (fderiv ℝ T (ψ p))).det =
        (fderiv ℝ K 0).det * (fderiv ℝ T (ψ p)).det :=
      LinearMap.det_comp (fderiv ℝ K 0 : ℂ →ₗ[ℝ] ℂ) _
    rw [h4] at h3
    have h5 : (ContinuousLinearMap.id ℝ ℂ).det = 1 := LinearMap.det_id
    rw [h5] at h3
    exact pos_of_mul_pos_left (h3 ▸ one_pos) h1.le
  have hcont : ContinuousAt (fun z => (fderiv ℝ K z).det) 0 :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hK.continuousOn_fderiv_of_isOpen hN (by simp)).continuousAt (hN.mem_nhds h0N))
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (hN.mem_nhds h0N) (hcont.preimage_mem_nhds (Ioi_mem_nhds hdet)))
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  let Ψ : OpenPartialHomeomorph X ℂ :=
    ((E.symm.restrOpen (ball 0 δ) isOpen_ball).symm).trans
      (Homeomorph.mulLeft₀ ((δ : ℂ)⁻¹) (inv_ne_zero hδC)).toOpenPartialHomeomorph
  have hball : ∀ z ∈ ball (0 : ℂ) 1, (δ : ℂ) * z ∈ ball (0 : ℂ) δ := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    exact mul_lt_of_lt_one_right hδ hz
  have hmul : ∀ z, (Homeomorph.mulLeft₀ ((δ : ℂ)⁻¹) (inv_ne_zero hδC)).symm z = (δ : ℂ) * z :=
    fun z => (Homeomorph.symm_apply_eq _).2 (by simp [Homeomorph.coe_mulLeft₀, hδC])
  have hΨs : ∀ z, Ψ.symm z = E.symm ((δ : ℂ) * z) := fun z => by simp [Ψ]
  have hΨ : ∀ x, Ψ x = (δ : ℂ)⁻¹ * E x := fun x => by simp [Ψ]
  have ht : Ψ.target = ball 0 1 := by
    ext z
    simp only [Ψ, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.symm_source,
      Homeomorph.toOpenPartialHomeomorph_target, Homeomorph.toOpenPartialHomeomorph_symm_apply,
      mem_inter_iff, mem_univ, true_and, mem_preimage, hEt]
    rw [hmul, mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hδ.le]
    exact mul_lt_iff_lt_one_right hδ
  have hsrc : ∀ x ∈ Ψ.source, ∃ z ∈ ball (0 : ℂ) 1, Ψ.symm z = x := fun x hx =>
    ⟨Ψ x, ht ▸ Ψ.map_source hx, Ψ.left_inv hx⟩
  have hE1 : ∀ x ∈ Ψ.source, x ∈ E.source := fun x hx => by
    obtain ⟨z, -, rfl⟩ := hsrc x hx
    rw [hΨs]
    exact E.map_target (hEt ▸ mem_univ _)
  have hψ : ∀ x ∈ Ψ.source, x ∈ ψ.source := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := hsrc x hx
    rw [hΨs]
    exact (hδN (hball z hz)).1
  have hmulz : ∀ z : ℂ, (δ : ℂ) * z = (δ • ContinuousLinearMap.id ℝ ℂ) z := fun z => by simp
  have hKΨ : ψ ∘ Ψ.symm = K ∘ (δ • ContinuousLinearMap.id ℝ ℂ) := funext fun z => by
    show ψ (Ψ.symm z) = ψ (E.symm _)
    rw [hΨs, hmulz]
  have h0 : (0 : ℂ) ∈ Ψ.target := ht ▸ mem_ball_self one_pos
  have hΨ0 : Ψ.symm 0 = p := by rw [hΨs, mul_zero, hE0]
  have hLd : ∀ z : ℂ, HasFDerivAt (δ • ContinuousLinearMap.id ℝ ℂ)
      (δ • ContinuousLinearMap.id ℝ ℂ) z := fun z => (δ • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt
  refine ⟨Ψ, ⟨ht, hΨ0 ▸ Ψ.map_target h0, by rw [hΨ, hEp, mul_zero], hψ, ?_, ?_, fun w hw => ?_⟩,
    fun x hx => ?_, δ, hδ, fun z _ => ?_⟩
  · rw [hKΨ]
    exact (hK.of_le (by simp)).comp (δ • ContinuousLinearMap.id ℝ ℂ).contDiff.contDiffOn
      fun z hz => by rw [← hmulz]; exact (hδN (hball z hz)).1
  · have h1 : Ψ ∘ ψ.symm = (fun z => (δ : ℂ)⁻¹ * z) ∘ T := funext fun z => hΨ _
    rw [h1]
    refine (contDiff_const.mul contDiff_id).comp_contDiffOn ((hT.of_le (by simp)).mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨ψ.map_source (hψ x hx), by
      rw [mem_preimage, ψ.left_inv (hψ x hx)]
      exact hE1 x hx⟩
  · have hw' := hδN (hball w hw)
    rw [hKΨ, fderiv_comp w (by
      rw [← hmulz]
      exact (hK.differentiableOn (by simp)).differentiableAt (hN.mem_nhds hw'.1))
      (hLd w).differentiableAt, (hLd w).fderiv, ← hmulz]
    have h4 : ((fderiv ℝ K ((δ : ℂ) * w)).comp (δ • ContinuousLinearMap.id ℝ ℂ)).det =
        (fderiv ℝ K ((δ : ℂ) * w)).det * (δ • ContinuousLinearMap.id ℝ ℂ).det :=
      LinearMap.det_comp (fderiv ℝ K ((δ : ℂ) * w) : ℂ →ₗ[ℝ] ℂ) _
    have h5 : (δ • ContinuousLinearMap.id ℝ ℂ).det = δ ^ 2 := by
      have : (δ • ContinuousLinearMap.id ℝ ℂ).det =
        LinearMap.det (δ • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)) := rfl
      rw [this, LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex, mul_one]
    rw [h4, h5]
    exact mul_pos hw'.2 (by positivity)
  · have h1 := pullChart_axes Φ c (hE1 x hx)
    have h3 : ∀ z : ℂ, ((δ : ℂ)⁻¹ * z).im = δ⁻¹ * z.im ∧ ((δ : ℂ)⁻¹ * z).re = δ⁻¹ * z.re :=
      fun z => by
        rw [← Complex.ofReal_inv]
        exact ⟨Complex.im_ofReal_mul _ _, Complex.re_ofReal_mul _ _⟩
    have h4 : δ⁻¹ ≠ 0 := inv_ne_zero hδ.ne'
    rw [hA, hB, h1.1, h1.2, hΨ, (h3 _).1, (h3 _).2]
    simp [h4, E]
  · rw [hΨs, pullChart_symm_apply, Φ.apply_symm_apply, hmulz]
    congr 1
    ext i
    rw [coords_apply]
    fin_cases i <;> simp

end Published2.Links.HeegaardDiagram
