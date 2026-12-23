/-
The turns of regular paths against a section, read through a map to the plane.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.ArcFormula
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.WindingShift

/-!
# Turns of paths in a drawing

A map of an open set of a surface to the plane of positive Jacobian carries a section of the fourth
power of the tangent lines to a function, by the fourth power of its complex linear part.  Along a
regular path the turns against the section are then four times those of the drawn velocity, less
those of this function, up to principal arguments at the ends.  Along a path moved by a
diffeomorphism they change by the turns of the quotient of the carried section by the section.

## Main definitions

* `FloerTheory.AbsoluteGrading.pathVelocity γ t`: the velocity in the chart at the point.
* `FloerTheory.AbsoluteGrading.pathRatio σ γ t`: its fourth power over the section.
* `FloerTheory.AbsoluteGrading.drawnSection F σ`: the carried function.

## Main results

* `FloerTheory.AbsoluteGrading.increment_pathRatio_drawn`: the turns in a drawing.
* `FloerTheory.AbsoluteGrading.increment_shiftRatio_path`: the turns of a moved path.
-/

noncomputable section

open Set Filter FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
  FloerAnalysis.Increment HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
open scoped Manifold ContDiff Topology Interval

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The velocity of a path in the chart at its point. -/
def pathVelocity (γ : ℝ → S) (t : ℝ) : ℂ :=
  deriv (fun u => chartAt ℂ (γ t) (γ u)) t

/-- The fourth power of the velocity over the section. -/
def pathRatio (σ : S → ℂ) (γ : ℝ → S) (t : ℝ) : ℂ :=
  pathVelocity γ t ^ 4 / σ (γ t)

/-- The function to which a map to the plane carries a section. -/
def drawnSection (F : S → ℂ) (σ : S → ℂ) (p : S) : ℂ :=
  holFactor F p ^ 4 * σ p

/-- The turn of the drawn velocity from the velocity times the complex linear part. -/
def drawnTwist (F : S → ℂ) (γ : ℝ → S) (t : ℝ) : ℂ :=
  deriv (F ∘ γ) t / (holFactor F (γ t) * pathVelocity γ t)

/-- The derivative of a continuously differentiable path is continuous. -/
theorem continuousAt_deriv_of_contDiffAt {f : ℝ → ℂ} {t : ℝ} (h : ContDiffAt ℝ 1 f t) :
    ContinuousAt (deriv f) t :=
  ((ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).continuous.continuousAt.comp
    (h.continuousAt_fderiv one_ne_zero)).congr
      (Filter.Eventually.of_forall fun _ => fderiv_apply_one_eq_deriv)

variable [RiemannSurface S] {O : Set S} {F : S → ℂ} {σ : S → ℂ} {γ : ℝ → S} {a b t : ℝ} {p : S}

/-- The derivative of the map read in a chart. -/
theorem mfderiv_eq_fderiv_chart (hO : IsOpen O) (hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F O)
    (hp : p ∈ O) {c : OpenPartialHomeomorph S ℂ}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hpc : p ∈ c.source) :
    ContDiffAt ℝ 1 (F ∘ c.symm) (c p) ∧
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F p : ℂ →L[ℝ] ℂ) = (fderiv ℝ (F ∘ c.symm) (c p)).comp
      ((ContinuousLinearMap.toSpanSingleton ℂ
        (deriv (c ∘ (chartAt ℂ p).symm) (chartAt ℂ p p))).restrictScalars ℝ) := by
  have hFp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F (c.symm (c p)) := by
    rw [c.left_inv hpc]
    exact hF.contMDiffAt (hO.mem_nhds hp)
  have hd : ContDiffAt ℝ 1 (F ∘ c.symm) (c p) :=
    contMDiffAt_iff_contDiffAt.1 (hFp.comp _ ((contMDiffAt_symm_of_mem_maximalAtlas
      (mem_maximalAtlas_real hc) (c.map_source hpc)).of_le (by simp)))
  refine ⟨hd, ?_⟩
  set c₀ := chartAt ℂ p
  have h₁ := hasFDerivAt_inCharts (φ := F) (p := p)
    ((hF.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp))
  rw [chartAt_self_eq] at h₁
  have h₂ := ((ChartChange.hasStrictDerivAt (IsManifold.chart_mem_maximalAtlas p) hc
    (mem_chart_source ℂ p) hpc).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have h₃ : HasFDerivAt (F ∘ c.symm) (fderiv ℝ (F ∘ c.symm) (c p)) ((c ∘ c₀.symm) (c₀ p)) := by
    rw [Function.comp_apply, c₀.left_inv (mem_chart_source ℂ p)]
    exact (hd.differentiableAt one_ne_zero).hasFDerivAt
  have h₅ := HasFDerivAt.comp (c₀ p) h₃ h₂
  have h₄ : HasFDerivAt (F ∘ c₀.symm) _ (c₀ p) := h₅.congr_of_eventuallyEq (by
    filter_upwards [(c₀.continuousAt_symm (c₀.map_source (mem_chart_source ℂ p))).preimage_mem_nhds
      (c.open_source.mem_nhds (by rw [c₀.left_inv (mem_chart_source ℂ p)]; exact hpc))] with w hw
    show F (c₀.symm w) = F (c.symm (c (c₀.symm w)))
    rw [c.left_inv hw])
  have key : ∀ {f : ℂ → ℂ} {L L' : ℂ →L[ℝ] ℂ} {x : ℂ},
      HasFDerivAt f L x → HasFDerivAt f L' x → L = L' := fun h h' => h.unique h'
  exact key h₁ h₄

/-- The complex linear part read in a chart. -/
theorem clmHol_fderiv_chart (hO : IsOpen O) (hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F O)
    (hp : p ∈ O) {c : OpenPartialHomeomorph S ℂ}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hpc : p ∈ c.source) :
    clmHol (fderiv ℝ (F ∘ c.symm) (c p)) * deriv (c ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) =
      holFactor F p := by
  set L := fderiv ℝ (F ∘ c.symm) (c p)
  set m := deriv (c ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)
  rw [holFactor, (mfderiv_eq_fderiv_chart hO hF hp hc hpc).2]
  have e : L.comp ((ContinuousLinearMap.toSpanSingleton ℂ m).restrictScalars ℝ) =
      ((ContinuousLinearMap.toSpanSingleton ℂ 1).restrictScalars ℝ).comp
        (L.comp ((ContinuousLinearMap.toSpanSingleton ℂ m).restrictScalars ℝ)) := by
    ext v
    simp
  rw [e]
  exact (one_mul (clmHol L)).symm ▸ (clmHol_comp_mul 1 m L).symm

/-- The complex linear part read in a fixed chart is continuous. -/
theorem continuousAt_clmHol_chart (hO : IsOpen O) (hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F O)
    (hp : p ∈ O) {c : OpenPartialHomeomorph S ℂ}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hpc : p ∈ c.source) :
    ContinuousAt (fun q => clmHol (fderiv ℝ (F ∘ c.symm) (c q))) p := by
  have hH : Continuous fun L : ℂ →L[ℝ] ℂ => clmHol L := by
    unfold clmHol
    fun_prop
  exact (hH.continuousAt.comp
    ((mfderiv_eq_fderiv_chart hO hF hp hc hpc).1.continuousAt_fderiv one_ne_zero)).comp
      (c.continuousAt hpc)

/-- **The carried function is continuous.** -/
theorem continuousOn_drawnSection (hO : IsOpen O) (hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F O)
    (hσ : ∀ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ χ) χ.source) :
    ContinuousOn (drawnSection F σ) O := fun x hx => by
  set c := chartAt ℂ x
  have hm := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
  have hs := mem_chart_source ℂ x
  refine ((((continuousAt_clmHol_chart hO hF hx hm hs).pow 4).mul
    ((hσ _ hm).continuousAt (c.open_source.mem_nhds hs))).congr ?_).continuousWithinAt
  filter_upwards [hO.mem_nhds hx, c.open_source.mem_nhds hs] with q hqO hqc
  simp only [Pi.mul_apply, Pi.pow_apply, quarticComponent, drawnSection, ← mul_assoc, ← mul_pow,
    clmHol_fderiv_chart hO hF hqO hm hqc]

omit [RiemannSurface S] in
/-- Its zeros are those of the section. -/
theorem drawnSection_ne_zero (hpos : IsOrientationPreservingOn F O) (hp : p ∈ O) (hσ : σ p ≠ 0) :
    drawnSection F σ p ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (holFactor_ne_zero (hpos p hp))) hσ

/-- The velocity of a path read in a chart. -/
theorem hasDerivAt_path_chart (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ)
    {c : OpenPartialHomeomorph S ℂ} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (ht : γ t ∈ c.source) :
    ContDiffAt ℝ 1 (c ∘ γ) t ∧ HasDerivAt (c ∘ γ)
      (deriv (c ∘ (chartAt ℂ (γ t)).symm) (chartAt ℂ (γ t) (γ t)) * pathVelocity γ t) t := by
  have hread : ∀ {χ : OpenPartialHomeomorph S ℂ}, χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S →
      γ t ∈ χ.source → ContDiffAt ℝ 1 (χ ∘ γ) t := fun {χ} hχ h =>
    contMDiffAt_iff_contDiffAt.1 (((contMDiffAt_of_mem_maximalAtlas (mem_maximalAtlas_real hχ)
      h).of_le (by simp)).comp t (hγ t))
  refine ⟨hread hc ht, ?_⟩
  set c₀ := chartAt ℂ (γ t)
  have h₀ : HasDerivAt (c₀ ∘ γ) (pathVelocity γ t) t :=
    ((hread (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source ℂ _)).differentiableAt
      one_ne_zero).hasDerivAt
  refine ((ChartChange.hasStrictDerivAt (IsManifold.chart_mem_maximalAtlas _) hc
    (mem_chart_source ℂ _) ht).hasDerivAt.comp t h₀).congr_of_eventuallyEq ?_
  filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds
    (c₀.open_source.mem_nhds (mem_chart_source ℂ _))] with u hu
  show c (γ u) = c (c₀.symm (c₀ (γ u)))
  rw [c₀.left_inv hu]

/-- **The velocity of a drawn path** is the derivative applied to the velocity. -/
theorem hasDerivAt_drawn (hO : IsOpen O) (hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F O)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ) (ht : γ t ∈ O) :
    HasDerivAt (F ∘ γ) ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (γ t) : ℂ →L[ℝ] ℂ) (pathVelocity γ t)) t := by
  set c₀ := chartAt ℂ (γ t)
  have hm : c₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas (γ t)
  obtain ⟨hd, he⟩ := mfderiv_eq_fderiv_chart hO hF ht hm (mem_chart_source ℂ _)
  have h₂ := (hasDerivAt_path_chart hγ hm (mem_chart_source ℂ (γ t))).2
  refine (((hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t h₂).congr_deriv
    ?_).congr_of_eventuallyEq ?_
  · rw [he]
    exact congrArg _ (mul_comm _ _)
  · filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds
      (c₀.open_source.mem_nhds (mem_chart_source ℂ _))] with u hu
    show F (γ u) = F (c₀.symm (c₀ (γ u)))
    rw [c₀.left_inv hu]

/-- The ratio along a regular path is continuous. -/
theorem continuousAt_pathRatio
    (hσ : ∀ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ χ) χ.source)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ) (h0 : σ (γ t) ≠ 0) :
    ContinuousAt (pathRatio σ γ) t := by
  set c := chartAt ℂ (γ t)
  have hm : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas (γ t)
  have hs := mem_chart_source ℂ (γ t)
  have hd : ContinuousAt (deriv (c ∘ γ)) t :=
    continuousAt_deriv_of_contDiffAt (hasDerivAt_path_chart hγ hm hs).1
  have hq : quarticComponent σ c (γ t) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (ChartChange.deriv_ne_zero hm hm hs hs)) h0
  refine ((hd.pow 4).div (((hσ _ hm).continuousAt (c.open_source.mem_nhds hs)).comp
    hγ.continuous.continuousAt) hq).congr ?_
  filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hs)]
    with u hu
  simp only [Pi.div_apply, Pi.pow_apply, Function.comp_apply, quarticComponent, pathRatio,
    (hasDerivAt_path_chart hγ hm hu).2.deriv, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _
    (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _) hm (mem_chart_source ℂ _) hu))

omit [RiemannSurface S] in
/-- The velocity of the drawn path is continuous. -/
theorem continuousAt_deriv_drawn (hO : IsOpen O) (hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F O)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ) (ht : γ t ∈ O) :
    ContinuousAt (deriv (F ∘ γ)) t :=
  continuousAt_deriv_of_contDiffAt (contMDiffAt_iff_contDiffAt.1
    ((hF.contMDiffAt (hO.mem_nhds ht)).comp t (hγ t)))

/-- The twist is continuous and turns by less than a quarter. -/
theorem drawnTwist_spec (hO : IsOpen O) (hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F O)
    (hpos : IsOrientationPreservingOn F O) (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ) (ht : γ t ∈ O)
    (hv : pathVelocity γ t ≠ 0) :
    ContinuousAt (drawnTwist F γ) t ∧ 0 < (drawnTwist F γ t).re := by
  refine ⟨?_, ?_⟩
  · set c := chartAt ℂ (γ t)
    have hm : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas (γ t)
    have hs := mem_chart_source ℂ (γ t)
    have hd : ContinuousAt (deriv (c ∘ γ)) t :=
      continuousAt_deriv_of_contDiffAt (hasDerivAt_path_chart hγ hm hs).1
    have hne : clmHol (fderiv ℝ (F ∘ c.symm) (c (γ t))) * deriv (c ∘ γ) t ≠ 0 := by
      rw [(hasDerivAt_path_chart hγ hm hs).2.deriv, ← mul_assoc,
        clmHol_fderiv_chart hO hF ht hm hs]
      exact mul_ne_zero (holFactor_ne_zero (hpos _ ht)) hv
    refine ((continuousAt_deriv_drawn hO hF hγ ht).div
      ((((continuousAt_clmHol_chart hO hF ht hm hs)).comp hγ.continuous.continuousAt).mul hd)
        hne).congr ?_
    filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hs),
      hγ.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds ht)] with u hu huO
    simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply, drawnTwist,
      (hasDerivAt_path_chart hγ hm hu).2.deriv, ← mul_assoc, clmHol_fderiv_chart hO hF huO hm hu]
  · rw [drawnTwist, (hasDerivAt_drawn hO hF hγ ht).deriv]
    exact re_apply_div_clmHol_pos (hpos _ ht) hv

/-- **The turns in a drawing.** -/
theorem increment_pathRatio_drawn (hO : IsOpen O) (hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F O)
    (hpos : IsOrientationPreservingOn F O)
    (hσ : ∀ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ χ) χ.source)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ) (hγO : ∀ t ∈ uIcc a b, γ t ∈ O)
    (hv : ∀ t ∈ uIcc a b, pathVelocity γ t ≠ 0) (h0 : ∀ t ∈ uIcc a b, σ (γ t) ≠ 0) :
    increment (pathRatio σ γ) a b = 4 * increment (deriv (F ∘ γ)) a b -
      increment (drawnSection F σ ∘ γ) a b -
        4 * (Complex.log (drawnTwist F γ b) - Complex.log (drawnTwist F γ a)) := by
  set k := drawnTwist F γ
  set h := drawnSection F σ ∘ γ
  set R := pathRatio σ γ
  set D := deriv (F ∘ γ)
  have hk : ContinuousOn k (uIcc a b) := fun t ht =>
    (drawnTwist_spec hO hF hpos hγ (hγO t ht) (hv t ht)).1.continuousWithinAt
  have hkre : ∀ t ∈ uIcc a b, 0 < (k t).re := fun t ht =>
    (drawnTwist_spec hO hF hpos hγ (hγO t ht) (hv t ht)).2
  have hk0 : ∀ t ∈ uIcc a b, k t ≠ 0 := fun t ht e =>
    (hkre t ht).ne' (by rw [e, Complex.zero_re])
  have hR : ContinuousOn R (uIcc a b) := fun t ht =>
    (continuousAt_pathRatio hσ hγ (h0 t ht)).continuousWithinAt
  have hR0 : ∀ t ∈ uIcc a b, R t ≠ 0 := fun t ht =>
    div_ne_zero (pow_ne_zero _ (hv t ht)) (h0 t ht)
  have hh : ContinuousOn h (uIcc a b) :=
    (continuousOn_drawnSection hO hF hσ).comp hγ.continuous.continuousOn hγO
  have hh0 : ∀ t ∈ uIcc a b, h t ≠ 0 := fun t ht => drawnSection_ne_zero hpos (hγO t ht) (h0 t ht)
  have hD : ContinuousOn D (uIcc a b) := fun t ht =>
    (continuousAt_deriv_drawn hO hF hγ (hγO t ht)).continuousWithinAt
  have hD0 : ∀ t ∈ uIcc a b, D t ≠ 0 := fun t ht e => hk0 t ht (by simp [k, drawnTwist, D, e])
  have hpoint : ∀ t ∈ uIcc a b,
      R t * (h t * (k t * k t * (k t * k t))) = D t * D t * (D t * D t) := fun t ht => by
    have := hv t ht
    have := h0 t ht
    have := holFactor_ne_zero (hpos _ (hγO t ht))
    simp only [R, h, k, D, pathRatio, drawnTwist, drawnSection, Function.comp_apply]
    field_simp
  have hk2 : ContinuousOn (fun t => k t * k t) (uIcc a b) := hk.mul hk
  have hD2 : ContinuousOn (fun t => D t * D t) (uIcc a b) := hD.mul hD
  have hk4 : ContinuousOn (fun t => k t * k t * (k t * k t)) (uIcc a b) := hk2.mul hk2
  have hhk : ContinuousOn (fun t => h t * (k t * k t * (k t * k t))) (uIcc a b) := hh.mul hk4
  have ek : increment k a b = Complex.log (k b) - Complex.log (k a) :=
    increment_eq (hk.clog fun t ht => Or.inl (hkre t ht)) fun t ht => Complex.exp_log (hk0 t ht)
  have e := increment_congr (f := fun t => R t * (h t * (k t * k t * (k t * k t))))
    (g := fun t => D t * D t * (D t * D t)) (a := a) (b := b) hpoint
  rw [increment_mul hR hR0 hhk (fun t ht => mul_ne_zero (hh0 t ht)
      (mul_ne_zero (mul_ne_zero (hk0 t ht) (hk0 t ht)) (mul_ne_zero (hk0 t ht) (hk0 t ht)))),
    increment_mul hh hh0 hk4 (fun t ht =>
      mul_ne_zero (mul_ne_zero (hk0 t ht) (hk0 t ht)) (mul_ne_zero (hk0 t ht) (hk0 t ht))),
    increment_mul hk2 (fun t ht => mul_ne_zero (hk0 t ht) (hk0 t ht)) hk2
      (fun t ht => mul_ne_zero (hk0 t ht) (hk0 t ht)), increment_mul hk hk0 hk hk0, ek,
    increment_mul hD2 (fun t ht => mul_ne_zero (hD0 t ht) (hD0 t ht)) hD2
      (fun t ht => mul_ne_zero (hD0 t ht) (hD0 t ht)), increment_mul hD hD0 hD hD0] at e
  linear_combination e

/-- **The turns of a moved path** exceed those of the path by the turns of the quotient of the
carried section by the section, up to principal arguments at the ends. -/
theorem increment_shiftRatio_path {φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
    (hdet : IsOrientationPreservingOn φ univ)
    (hσ : ∀ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ χ) χ.source)
    (hφ : IsFixedNearZeros φ σ) (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (hv : ∀ t ∈ uIcc a b, pathVelocity γ t ≠ 0) (h0 : ∀ t ∈ uIcc a b, σ (γ t) ≠ 0) :
    increment (fun t => shiftRatio φ σ (φ (γ t))) a b =
      increment (pathRatio σ (φ ∘ γ)) a b - increment (pathRatio σ γ) a b -
        4 * (Complex.log (pathVelocity (φ ∘ γ) b / (holFactor φ (γ b) * pathVelocity γ b)) -
          Complex.log (pathVelocity (φ ∘ γ) a / (holFactor φ (γ a) * pathVelocity γ a))) := by
  set w : ℝ → ℂ := fun t => pathVelocity (φ ∘ γ) t / (holFactor φ (γ t) * pathVelocity γ t)
  have hγ' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (φ ∘ γ) := (φ.contMDiff.of_le (by simp)).comp hγ
  have hw : ∀ t ∈ uIcc a b, ContinuousAt w t ∧ 0 < (w t).re := fun t ht => by
    set c := chartAt ℂ (γ t)
    set c' := chartAt ℂ (φ (γ t))
    have hm : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas (γ t)
    have hm' : c' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S :=
      IsManifold.chart_mem_maximalAtlas (φ (γ t))
    have hs := mem_chart_source ℂ (γ t)
    have hs' := mem_chart_source ℂ (φ (γ t))
    obtain ⟨hd, hd'⟩ := hasDerivAt_path_chart hγ hm hs
    obtain ⟨he, he'⟩ := hasDerivAt_path_chart hγ' hm' hs'
    refine ⟨?_, ?_⟩
    · have hne : clmHol (fderiv ℝ (c' ∘ φ ∘ c.symm) (c (γ t))) * deriv (c ∘ γ) t ≠ 0 := by
        rw [hd'.deriv, ← mul_assoc, clmHol_fderiv_readIn φ.contMDiff hm hm' hs hs']
        exact mul_ne_zero (mul_ne_zero (ChartChange.deriv_ne_zero hm' hm' hs' hs')
          (holFactor_ne_zero (hdet _ (mem_univ _)))) (hv t ht)
      refine ((continuousAt_deriv_of_contDiffAt he).div
        (((continuousAt_clmHol_readIn φ.contMDiff hm' hs').comp hγ.continuous.continuousAt).mul
          (continuousAt_deriv_of_contDiffAt hd)) hne).congr ?_
      filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hs),
        hγ'.continuous.continuousAt.preimage_mem_nhds (c'.open_source.mem_nhds hs')] with u hu hu'
      have hne' := ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas ((φ ∘ γ) u)) hm'
        (mem_chart_source ℂ _) hu'
      simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply, w] at hne' ⊢
      rw [(hasDerivAt_path_chart hγ' hm' hu').2.deriv, (hasDerivAt_path_chart hγ hm hu).2.deriv,
        ← mul_assoc (clmHol _), clmHol_fderiv_readIn φ.contMDiff hm hm' hu hu', mul_assoc]
      simp only [Function.comp_apply]
      exact mul_div_mul_left _ _ hne'
    · have hc : c.symm (c (γ t)) = γ t := c.left_inv hs
      have h₁ := hasFDerivAt_inCharts (φ := φ) (p := γ t)
        (φ.contMDiff.mdifferentiable (by simp) _)
      have h₂ : HasDerivAt (c ∘ γ) (pathVelocity γ t) t :=
        (hd.differentiableAt one_ne_zero).hasDerivAt
      have h₃ : HasDerivAt (c' ∘ φ ∘ γ)
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (γ t) : ℂ →L[ℝ] ℂ) (pathVelocity γ t)) t := by
        refine (h₁.comp_hasDerivAt t h₂).congr_of_eventuallyEq ?_
        filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hs)]
          with u hu
        show c' (φ (γ u)) = c' (φ (c.symm (c (γ u))))
        rw [c.left_inv hu]
      have e : pathVelocity (φ ∘ γ) t =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (γ t) : ℂ →L[ℝ] ℂ) (pathVelocity γ t) := h₃.deriv
      simp only [w, e]
      exact re_apply_div_clmHol_pos (hdet _ (mem_univ _)) (hv t ht)
  have hw0 : ∀ t ∈ uIcc a b, w t ≠ 0 := fun t ht e =>
    (hw t ht).2.ne' (by rw [e, Complex.zero_re])
  have hwc : ContinuousOn w (uIcc a b) := fun t ht => (hw t ht).1.continuousWithinAt
  have h0' : ∀ t ∈ uIcc a b, σ (φ (γ t)) ≠ 0 := fun t ht => hφ.apply_ne_zero (h0 t ht)
  have hd : ∀ q, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ q : ℂ →L[ℝ] ℂ).det := fun q =>
    hdet q (mem_univ q)
  set r : ℝ → ℂ := fun t => shiftRatio φ σ (φ (γ t))
  have hr : ContinuousOn r (uIcc a b) :=
    ((continuous_shiftRatio hσ hφ).comp (φ.continuous.comp hγ.continuous)).continuousOn
  have hr0 : ∀ t ∈ uIcc a b, r t ≠ 0 := fun t _ => shiftRatio_ne_zero hd hφ _
  have hR : ContinuousOn (pathRatio σ γ) (uIcc a b) := fun t ht =>
    (continuousAt_pathRatio hσ hγ (h0 t ht)).continuousWithinAt
  have hR0 : ∀ t ∈ uIcc a b, pathRatio σ γ t ≠ 0 := fun t ht =>
    div_ne_zero (pow_ne_zero _ (hv t ht)) (h0 t ht)
  have hw2 : ContinuousOn (fun t => w t * w t) (uIcc a b) := hwc.mul hwc
  have hw4 : ContinuousOn (fun t => w t * w t * (w t * w t)) (uIcc a b) := hw2.mul hw2
  have hRw : ContinuousOn (fun t => pathRatio σ γ t * (w t * w t * (w t * w t))) (uIcc a b) :=
    hR.mul hw4
  have ek : increment w a b = Complex.log (w b) - Complex.log (w a) :=
    increment_eq (hwc.clog fun t ht => Or.inl (hw t ht).2) fun t ht => Complex.exp_log (hw0 t ht)
  have e := increment_congr
    (f := fun t => r t * (pathRatio σ γ t * (w t * w t * (w t * w t))))
    (g := pathRatio σ (φ ∘ γ)) (a := a) (b := b) fun t ht => by
      have := hv t ht
      have := h0 t ht
      have := h0' t ht
      have := holFactor_ne_zero (hd (γ t))
      simp only [r, shiftRatio, if_neg (h0' t ht), moveSection_apply, pathRatio, w,
        Function.comp_apply]
      field_simp
  rw [increment_mul hr hr0 hRw (fun t ht => mul_ne_zero (hR0 t ht)
      (mul_ne_zero (mul_ne_zero (hw0 t ht) (hw0 t ht)) (mul_ne_zero (hw0 t ht) (hw0 t ht)))),
    increment_mul hR hR0 hw4 (fun t ht =>
      mul_ne_zero (mul_ne_zero (hw0 t ht) (hw0 t ht)) (mul_ne_zero (hw0 t ht) (hw0 t ht))),
    increment_mul hw2 (fun t ht => mul_ne_zero (hw0 t ht) (hw0 t ht)) hw2
      (fun t ht => mul_ne_zero (hw0 t ht) (hw0 t ht)), increment_mul hwc hw0 hwc hw0, ek] at e
  linear_combination e

end FloerTheory.AbsoluteGrading
