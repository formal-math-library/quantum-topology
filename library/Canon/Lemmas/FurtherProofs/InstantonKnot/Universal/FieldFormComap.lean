/-
The two-forms of surfaces are natural.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Integral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.BivectorDivergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Continuity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.FieldForm

/-!
# The two-forms of surfaces are natural

The two-form of a surface is an integral over the manifold of a function with support in that of the
form `β` which is dual to the surface.  So it is determined by the values near this support, and
isometric pieces of manifolds give the same values.

## Main result

* `ConnectionField.surfaceForm_eq_of_isIdentification`: isometric pieces give the same values.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])} {O : Set M}

section Integrand

variable (θ : F.ConnectionField 𝒟 O) (β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ)

/-- The integrand of the two-form of a surface. -/
def surfaceIntegrand (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ])
    (a : Fin 2 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : M) : ℝ :=
  ∑ i, ∑ k, β x i k * (⟪(θ.toFun x).curvature A a, F.curvature A i k x⟫ -
    2 * ⟪θ.horizontal A x (a 0) i, θ.horizontal A x (a 1) k⟫)

variable {θ β} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  {a : Fin 2 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M]

theorem surfaceForm_eq_linearIntegral (hβ : IsBivector T β) :
    θ.surfaceForm β A a = linearIntegral T.volume (θ.surfaceIntegrand β A a) := by
  refine congrArg (linearIntegral T.volume) (funext fun x => ?_)
  have h := hβ.sum_mul_swap x fun i k => ⟪θ.horizontal A x (a 0) i, θ.horizontal A x (a 1) k⟫
  have h1 : ∑ i, ∑ k, β x i k * ⟪θ.horizontal A x (a 1) i, θ.horizontal A x (a 0) k⟫ =
      -∑ i, ∑ k, β x i k * ⟪θ.horizontal A x (a 0) i, θ.horizontal A x (a 1) k⟫ := by
    simp only [mul_add, Finset.sum_add_distrib, real_inner_comm] at h ⊢
    linarith
  have h2 : θ.surfaceIntegrand β A a x =
      ∑ i, ∑ k, β x i k * ⟪F.curvature A i k x, (θ.toFun x).curvature A a⟫ -
        (∑ i, ∑ k, β x i k * ⟪θ.horizontal A x (a 0) i, θ.horizontal A x (a 1) k⟫ -
          ∑ i, ∑ k, β x i k * ⟪θ.horizontal A x (a 1) i, θ.horizontal A x (a 0) k⟫) := by
    rw [h1, sub_neg_eq_add, ← two_mul]
    simp only [surfaceIntegrand, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
      mul_left_comm _ (2 : ℝ), real_inner_comm]
  refine (AlternatingMap.sub_apply ..).trans (Eq.trans ?_ h2.symm)
  simp only [LinearMap.compAlternatingMap_apply, alternate_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply]
  rfl

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- The integrand is integrable. -/
private theorem integrable_surfaceIntegrand (hO : IsOpen O) (hβO : tsupport β ⊆ O)
    (hβ : IsBivector T β) (hA : F.IsConnection A) (h𝒟 : F.IsNeighbourhood 𝒟 A)
    (ha : ∀ i, F.IsConnection (a i)) : Integrable (θ.surfaceIntegrand β A a) T.volume := by
  obtain ⟨χ, hχ, hΘ⟩ := exists_family (θ := θ) hO hβ.hasCompactSupport hβO
  -- the connections near `A` in the directions `a i`
  let B (p : Fin 2 → ℝ) (x : M) : PiLp 2 fun _ : Fin n => ℍ[ℝ] := A x + ∑ i, p i • a i x
  have hB : F.forms.IsSmoothFamily univ B := hA.1.isSmoothFamily.add
    (.sum fun i _ => (ha i).1.isSmoothFamily.smul (contDiff_apply ℝ ℝ i).contDiffOn)
  have hB0 : B 0 = A := funext fun x => by simp [B]
  obtain ⟨K, hK, m, ε, hε, h𝒟⟩ := h𝒟
  obtain ⟨U, hU𝒟, hU, h0⟩ :=
    eventually_nhds_iff.1 (hB.isSmoothLimit isOpen_univ (mem_univ 0) K hK m ε hε)
  have hB' : MapsTo B U 𝒟 := fun p hp => h𝒟 _ ⟨hB.isSmooth (mem_univ p), fun x k => by
    simp [B, hA.2 x k, (ha _).2 x k]⟩ (by simpa only [hB0] using hU𝒟 p hp)
  replace hB := hB.mono (subset_univ U)
  let Θ (p : Fin 2 → ℝ) (x : M) : (Fin 2 → ℝ) →L[ℝ] ℍ[ℝ] :=
    χ x • parameterForm (θ.toFun x).form B p
  have hΘ (v : Fin 2 → ℝ) : F.IsSmoothFamily U fun p x => Θ p x v := hΘ hU hB hB' v
  let e (i : Fin 2) : Fin 2 → ℝ := Pi.single i 1
  have hv (i : Fin 2) : variation B 0 (e i) = a i := funext fun x => by
    have h1 : HasFDerivAt (fun q => B q x)
        (∑ k, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) k).smulRight (a k x))
          0 := by
      refine (HasFDerivAt.fun_sum fun k _ => ?_).const_add (A x)
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) k).hasFDerivAt.smul_const _
    rw [variation_apply, h1.fderiv]
    fin_cases i <;> simp [e]
  have hk := (isSmoothFamily_localCurvature hU hΘ (e 0) (e 1)).isSmooth h0
  have hw (i : Fin 2) := (isSmoothFamily_mixedCurvature hU hB hΘ (e i)).isSmooth h0
  have h1 := hβ.isSmooth.integrable_inner hβ.hasCompactSupport
    ((F.isParallelPairing_innerForm.forms.isSmooth hk (isSmooth_curvatureForm hA.1)).sub
      ((F.isParallelPairing_innerForm.flip.forms.isSmooth (hw 1) (hw 0)).const_smul 2))
  simp only [inner_eq_sum_mul] at h1
  refine h1.congr (ae_of_all _ fun x => ?_)
  by_cases hx : β x = 0
  · simp [surfaceIntegrand, hx]
  have hxβ := subset_tsupport β hx
  have h2 (p : Fin 2 → ℝ) {y : M} (hy : χ y = 1) :
      Θ p y = parameterForm (θ.toFun y).form B p := by
    show χ y • parameterForm (θ.toFun y).form B p = _
    rw [hy, one_smul]
  have h3 : localCurvature (fun q => Θ q x) univ 0 (e 0) (e 1) = (θ.toFun x).curvature A a := by
    simp only [h2 _ (hχ x hxβ).eq_of_nhds]
    refine ((θ.toFun x).curvature_eq hU hB (fun q hq => ⟨hB' hq, hβO hxβ⟩) 0 h0 e).symm.trans ?_
    simp only [hB0, hv]
  have h4 (i : Fin 2) : F.mixedCurvature B Θ 0 (e i) x = θ.horizontal A x (a i) := by
    have h5 : (fun y => Θ 0 y (e i)) =ᶠ[𝓝 x] fun y => (θ.toFun y).form A (a i) := by
      filter_upwards [hχ x hxβ] with y hy
      refine (congrArg (· (e i)) (h2 0 hy)).trans ?_
      show (θ.toFun y).form (B 0) (variation B 0 (e i)) = _
      rw [hB0, hv]
    rw [θ.horizontal_apply (hB0 ▸ hB' h0) (hβO hxβ) (ha i)]
    refine congrArg₂ (· - ·) (congrFun (hv i) x) (PiLp.ext fun k => ?_)
    rw [covForm_apply, covForm_apply, MetricBundle.deriv_congr_of_eventuallyEq h5, h5.eq_of_nhds,
      hB0]
  simp only [surfaceIntegrand, ← h3, ← h4]
  rfl

end Integrand

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*}
  [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L] [SigmaCompactSpace L]
  {T' : MetricFrame I' L n} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph L M}
  [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L]
  [BorelSpace L]

/-- **The form of a surface is natural.**  It is determined by the values near the support of the
form `β` which is dual to the surface. -/
theorem surfaceForm_eq_of_isIdentification
    (h : F'.toMetricBundle.IsIdentification F.toMetricBundle j) (θ : F.ConnectionField 𝒟 O)
    {𝒟' : Set (L → PiLp 2 fun _ : Fin n => ℍ[ℝ])} {O' : Set L} (θ' : F'.ConnectionField 𝒟' O')
    {β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ}
    {β' : L → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ}
    (hβ : IsBivector T β) (hβ' : IsBivector T' β') (hO : IsOpen O) (hβO : tsupport β ⊆ O)
    (hβO' : tsupport β' ⊆ O' ∩ j.source) (hβj : tsupport β ⊆ j.target)
    (hββ' : ∀ x ∈ j.source, β' x = β (j x))
    {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {A' : L → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    {a : Fin 2 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {a' : Fin 2 → L → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : A ∈ 𝒟) (h𝒟 : F.IsNeighbourhood 𝒟 A) (hA' : A' ∈ 𝒟') (ha : ∀ i, F.IsConnection (a i))
    (ha' : ∀ i, F'.IsConnection (a' i)) (hAA' : ∀ x ∈ tsupport β', A' =ᶠ[𝓝 x] A ∘ j)
    (haa' : ∀ i, ∀ x ∈ tsupport β', a' i x = a i (j x))
    (hform : ∀ i, ∀ x ∈ tsupport β', ∀ᶠ y in 𝓝 x,
      (θ'.toFun y).form A' (a' i) = (θ.toFun (j y)).form A (a i))
    (hcurv : ∀ x ∈ tsupport β', (θ'.toFun x).curvature A' a' = (θ.toFun (j x)).curvature A a) :
    θ'.surfaceForm β' A' a' = θ.surfaceForm β A a := by
  have h1 : θ'.surfaceIntegrand β' A' a' = j.source.indicator (θ.surfaceIntegrand β A a ∘ j) := by
    funext x
    by_cases hx : β' x = 0
    · by_cases hxj : x ∈ j.source
      · rw [indicator_of_mem hxj]
        simp [surfaceIntegrand, hx, ← hββ' x hxj]
      · simp [surfaceIntegrand, hx, hxj]
    have hxβ := subset_tsupport β' hx
    have hxj := (hβO' hxβ).2
    have hxO : j x ∈ O := hβO (subset_tsupport β ((hββ' x hxj).symm.trans_ne hx))
    have h2 (i k) : F'.curvature A' i k x = F.curvature A i k (j x) :=
      (curvature_congr (hAA' x hxβ) i k).trans
        (curvature_comp h hxj ((θ.isConnection hA).1.isDiffAt _) i k)
    have h3 (i) : θ'.horizontal A' x (a' i) = θ.horizontal A (j x) (a i) := by
      have h4 : (fun y => (θ'.toFun y).form A' (a' i)) =ᶠ[𝓝 x]
        (fun y => (θ.toFun y).form A (a i)) ∘ j := hform i x hxβ
      rw [θ'.horizontal_apply hA' (hβO' hxβ).1 (ha' i), θ.horizontal_apply hA hxO (ha i),
        haa' i x hxβ]
      refine congrArg (a i (j x) - ·) (PiLp.ext fun k => ?_)
      rw [covForm_apply, covForm_apply, MetricBundle.deriv_congr_of_eventuallyEq h4, h4.eq_of_nhds,
        h.deriv_comp hxj (θ.isSmoothAt hA (ha i) hxO).isDiffAt, (hAA' x hxβ).eq_of_nhds]
      rfl
    rw [indicator_of_mem hxj]
    simp only [surfaceIntegrand, Function.comp_apply, hββ' x hxj, hcurv x hxβ, h2, h3]
  have h2 := integrable_surfaceIntegrand (θ := θ) hO hβO hβ (θ.isConnection hA) h𝒟 ha
  have h3 : Integrable (θ'.surfaceIntegrand β' A' a') T'.volume := by
    rw [h1]
    exact memLp_one_iff_integrable.1
      (h.toIsIdentification.memLp_indicator_comp (memLp_one_iff_integrable.2 h2))
  rw [surfaceForm_eq_linearIntegral hβ', surfaceForm_eq_linearIntegral hβ, linearIntegral_apply h2,
    linearIntegral_apply h3, h1, integral_indicator j.open_source.measurableSet]
  refine (h.toIsIdentification.integral_comp h2.aestronglyMeasurable).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_)
  have hy : β y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hβj h)
  simp [surfaceIntegrand, hy]

end FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField
