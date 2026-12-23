/-
The standard Kähler forms on the resolved conifold.
-/
import Canon.Geometry.Conifold.ResolvedConifold
import Canon.Lemmas.Geometry.Conifold.Transition
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# The standard Kähler forms of the resolved conifold

The standard form is the flat form of the matrix coordinates plus a multiple `c` of the area form
of the line.  It is Kähler for `c > 0`, and it is asymptotic to the cone form, since under the
transition the matrix part is the canonical form and the line part is invariant under the
Liouville flow.

## Main results

* `standardForm_isKahlerForm`, `standardForm_isAsymptotic`.
-/

namespace ConifoldTransition.ResolvedConifoldTest

noncomputable section

open scoped RealInnerProductSpace ContDiff Matrix
open Real

/-- The two-form `B(u, v) - B(v, u)` of a bilinear map `B`, as a continuous alternating map. -/
def antisymm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ) :
    V [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    (((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap).comp B)

theorem antisymm_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (u v : V) : antisymm B ![u, v] = B u v - B v u := by
  rw [antisymm, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    show (Finset.univ : Finset (Fin (1 + 1))) = {0, 1} by rfl, Finset.sum_pair (by decide)]
  simp [ContinuousAlternatingMap.ofSubsingletonLIE, sub_eq_add_neg, Fin.removeNth]

/-- The coordinate `V ↦ V i j` followed by a real part. -/
def matrixRe (i j : Fin 2) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp ((ContinuousLinearMap.proj j : (Fin 2 → ℂ) →L[ℝ] ℂ).comp
    ((ContinuousLinearMap.proj i : (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ)).comp
      (ContinuousLinearMap.snd ℝ _ _)))

/-- The coordinate `V ↦ V i j` followed by an imaginary part. -/
def matrixIm (i j : Fin 2) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℝ :=
  Complex.imCLM.comp ((ContinuousLinearMap.proj j : (Fin 2 → ℂ) →L[ℝ] ℂ).comp
    ((ContinuousLinearMap.proj i : (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ)).comp
      (ContinuousLinearMap.snd ℝ _ _)))

/-- A coordinate of the line component. -/
def lineCoord (i : Fin 3) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)

/-- The flat Kähler form of the four coordinates of the cone. -/
def coneForm : ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ :=
  antisymm ((1 / 2 : ℝ) • ((matrixRe 0 0).smulRight (matrixIm 0 0) +
    (matrixRe 0 1).smulRight (matrixIm 0 1) + (matrixRe 1 0).smulRight (matrixIm 1 0) +
    (matrixRe 1 1).smulRight (matrixIm 1 1)))

theorem coneForm_apply (u v : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    coneForm ![u, v] = (1 / 2) * ∑ i, ∑ j,
      ((u.2 i j).re * (v.2 i j).im - (v.2 i j).re * (u.2 i j).im) := by
  rw [coneForm, antisymm_apply]
  simp [matrixRe, matrixIm, Fin.sum_univ_two]
  ring

/-- The area form `n · (u × v)` of the line component, as a function of `n`. -/
def areaForm (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ :=
  x.1 0 • antisymm ((lineCoord 1).smulRight (lineCoord 2)) +
    x.1 1 • antisymm ((lineCoord 2).smulRight (lineCoord 0)) +
    x.1 2 • antisymm ((lineCoord 0).smulRight (lineCoord 1))

theorem areaForm_apply (x u v : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    areaForm x ![u, v] = x.1 0 * (u.1 1 * v.1 2 - v.1 1 * u.1 2) +
      x.1 1 * (u.1 2 * v.1 0 - v.1 2 * u.1 0) + x.1 2 * (u.1 0 * v.1 1 - v.1 0 * u.1 1) := by
  simp [areaForm, antisymm_apply, lineCoord]

/-- The standard form: the cone form plus `c` times the area form of the line. -/
def standardForm (c : ℝ) (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ :=
  coneForm + c • areaForm x

/-- The linear part of the standard form. -/
def standardLinear (c : ℝ) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →L[ℝ]
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ :=
  c • ((lineCoord 0).smulRight (antisymm ((lineCoord 1).smulRight (lineCoord 2))) +
    (lineCoord 1).smulRight (antisymm ((lineCoord 2).smulRight (lineCoord 0))) +
    (lineCoord 2).smulRight (antisymm ((lineCoord 0).smulRight (lineCoord 1))))

theorem standardForm_eq (c : ℝ) :
    standardForm c = fun x => coneForm + standardLinear c x := by
  funext x
  simp [standardForm, standardLinear, areaForm, lineCoord]

theorem contDiff_standardForm (c : ℝ) : ContDiff ℝ ∞ (standardForm c) := by
  rw [standardForm_eq]
  exact contDiff_const.add (standardLinear c).contDiff

theorem fderiv_standardForm (c : ℝ) (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    fderiv ℝ (standardForm c) x = standardLinear c := by
  rw [standardForm_eq, fderiv_const_add]
  exact (standardLinear c).fderiv

/-- The standard form with positive `c` is Kähler: an example. -/
theorem standardForm_isKahlerForm (c : ℝ) (hc : 0 < c) : IsKahlerForm (standardForm c) := by
  refine ⟨contDiff_standardForm c, fun x hx => ⟨fun u hu v hv w hw => ?_, fun u hu v hv => ?_,
    fun v hv hv0 => ?_⟩⟩
  · rw [extDeriv_apply ((contDiff_standardForm c).differentiable (by simp) x)]
    have key : ∀ d p q : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ),
        fderiv ℝ (fun y => standardForm c y ![p, q]) x d = c * areaForm d ![p, q] := by
      intro d p q
      rw [fderiv_continuousAlternatingMap_apply_const_apply
        ((contDiff_standardForm c).differentiable (by simp) x), fderiv_standardForm]
      simp [standardLinear, areaForm, lineCoord]
      ring
    rw [Fin.sum_univ_three]
    have e0 : Fin.removeNth 0 ![u, v, w] = ![v, w] := by funext i; fin_cases i <;> rfl
    have e1 : Fin.removeNth 1 ![u, v, w] = ![u, w] := by funext i; fin_cases i <;> rfl
    have e2 : Fin.removeNth 2 ![u, v, w] = ![u, v] := by funext i; fin_cases i <;> rfl
    simp [e0, e1, e2, key, areaForm_apply]
    have hn := hx.1
    have hu' := hu.2.1
    have hv' := hv.2.1
    have hw' := hw.2.1
    simp [dotProduct, Fin.sum_univ_three] at hn hu' hv' hw'
    set D := u.1 0 * (v.1 1 * w.1 2 - w.1 1 * v.1 2) + u.1 1 * (v.1 2 * w.1 0 - w.1 2 * v.1 0) +
      u.1 2 * (v.1 0 * w.1 1 - w.1 0 * v.1 1) with hD
    have d0 : D * x.1 0 = 0 := by
      rw [hD]
      linear_combination (v.1 1 * w.1 2 - w.1 1 * v.1 2) * hu' +
        (w.1 1 * u.1 2 - u.1 1 * w.1 2) * hv' + (u.1 1 * v.1 2 - v.1 1 * u.1 2) * hw'
    have d1 : D * x.1 1 = 0 := by
      rw [hD]
      linear_combination (v.1 2 * w.1 0 - w.1 2 * v.1 0) * hu' +
        (w.1 2 * u.1 0 - u.1 2 * w.1 0) * hv' + (u.1 2 * v.1 0 - v.1 2 * u.1 0) * hw'
    have d2 : D * x.1 2 = 0 := by
      rw [hD]
      linear_combination (v.1 0 * w.1 1 - w.1 0 * v.1 1) * hu' +
        (w.1 0 * u.1 1 - u.1 0 * w.1 1) * hv' + (u.1 0 * v.1 1 - v.1 0 * u.1 1) * hw'
    have hzero : D = 0 := by
      linear_combination x.1 0 * d0 + x.1 1 * d1 + x.1 2 * d2 - D * hn
    linear_combination (3 * c) * hzero
  · have hn := hx.1
    have hu' := hu.2.1
    have hv' := hv.2.1
    simp [dotProduct, Fin.sum_univ_three] at hn hu' hv'
    simp [standardForm, coneForm_apply, areaForm_apply, complexStructure, cross_apply,
      Fin.sum_univ_two]
    linear_combination c * (x.1 0 * (u.1 1 * v.1 2 - v.1 1 * u.1 2) +
      x.1 1 * (u.1 2 * v.1 0 - v.1 2 * u.1 0) + x.1 2 * (u.1 0 * v.1 1 - v.1 0 * u.1 1)) * hn
  · have hn := hx.1
    have hv' := hv.2.1
    simp [dotProduct, Fin.sum_univ_three] at hn hv'
    have hval : standardForm c x ![v, complexStructure x v] =
        (1 / 2) * (∑ i, ∑ j, Complex.normSq (v.2 i j)) +
          c * (v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2) := by
      simp [standardForm, coneForm_apply, areaForm_apply, complexStructure, cross_apply,
        Fin.sum_univ_two, Complex.normSq_apply]
      left
      linear_combination (v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2) * hn -
        (x.1 0 * v.1 0 + x.1 1 * v.1 1 + x.1 2 * v.1 2) * hv'
    rw [hval]
    by_contra hle
    have hs : ∀ i j, 0 ≤ Complex.normSq (v.2 i j) := fun i j => Complex.normSq_nonneg _
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hle
    have := hs 0 0; have := hs 0 1; have := hs 1 0; have := hs 1 1
    have h1 : v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2 = 0 := by
      nlinarith [sq_nonneg (v.1 0), sq_nonneg (v.1 1), sq_nonneg (v.1 2)]
    rw [h1] at hle
    apply hv0
    refine Prod.ext ?_ ?_
    · have z0 : v.1 0 = 0 := by nlinarith [sq_nonneg (v.1 1), sq_nonneg (v.1 2)]
      have z1 : v.1 1 = 0 := by nlinarith [sq_nonneg (v.1 0), sq_nonneg (v.1 2)]
      have z2 : v.1 2 = 0 := by nlinarith [sq_nonneg (v.1 0), sq_nonneg (v.1 1)]
      funext i
      fin_cases i <;> simp [z0, z1, z2]
    · funext i j
      apply Complex.normSq_eq_zero.1
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

/-- A two-form in the matrix coordinates is one in the quadric coordinates. -/
theorem coneForm_quadric (x y x' y' : Fin 4 → ℝ) (u v : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))
    (hu : u.2 = quadricMatrix fun k => ⟨x k, y k⟩)
    (hv : v.2 = quadricMatrix fun k => ⟨x' k, y' k⟩) :
    coneForm ![u, v] = ∑ k, (x k * y' k - x' k * y k) := by
  rw [coneForm_apply, hu, hv]
  simp [quadricMatrix, Fin.sum_univ_two, Fin.sum_univ_four]
  ring

/-- The open set of pairs on which the transition composed with the retraction is smooth. -/
def regularSet : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
  {b | b.1 ≠ 0 ∧ (cotangentRetraction b).2 ≠ 0}

theorem isOpen_regularSet : IsOpen regularSet := by
  rw [isOpen_iff_mem_nhds]
  rintro b ⟨hb, hb'⟩
  have h1 : ∀ᶠ y in nhds b, y.1 ≠ 0 := continuousAt_fst.eventually_ne hb
  have h2 : ∀ᶠ y in nhds b, (cotangentRetraction y).2 ≠ 0 :=
    (continuousAt_snd.comp (contDiffAt_cotangentRetraction hb).continuousAt).eventually_ne hb'
  exact h1.and h2

theorem mem_regularSet (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (ha : a ∈ cotangentSphere) (hp : a.2 ≠ 0) : a ∈ regularSet :=
  ⟨fun h => by simpa [h] using ha.1, by rwa [cotangentRetraction_eq ha]⟩

/-- A coordinate of the base point. -/
def coordFst (k : Fin 4) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (EuclideanSpace.proj k).comp (ContinuousLinearMap.fst ℝ _ _)

/-- A coordinate of the covector. -/
def coordSnd (k : Fin 4) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (EuclideanSpace.proj k).comp (ContinuousLinearMap.snd ℝ _ _)

/-- A point of the cone with a velocity of a covector: the matrix part of the differential. -/
theorem fderiv_conifoldMap_snd (a v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (ha : a ∈ cotangentSphere) (hp : a.2 ≠ 0) (hv : v ∈ cotangentSphereTangent a) :
    ∃ g' : ℝ, (fderiv ℝ conifoldMap a v).2 = quadricMatrix fun k =>
      ⟨g' * a.1 k + √‖a.2‖ * v.1 k,
        -(v.2 k * √‖a.2‖ - a.2 k * g') / √‖a.2‖ ^ 2⟩ := by
  let c : ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := fun t => a + t • v
  have hc : HasDerivAt c v 0 := by
    simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
  have hc0 : c 0 = a := by simp [c]
  rw [fderiv_conifoldMap_eq ha hp hv]
  have hF : HasDerivAt (fun t => coneLift (c t)) (fderiv ℝ coneLift a v) 0 :=
    ((contDiffAt_coneLift hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hc hc0.symm
  have hg : HasDerivAt (fun t => √‖(c t).2‖) (deriv (fun t => √‖(c t).2‖) 0) 0 := by
    refine DifferentiableAt.hasDerivAt ?_
    have : (c 0).2 ≠ 0 := by rwa [hc0]
    exact ((hc.differentiableAt.snd).norm ℝ this).sqrt (norm_ne_zero_iff.2 this)
  refine ⟨deriv (fun t => √‖(c t).2‖) 0, ?_⟩
  generalize deriv (fun t => √‖(c t).2‖) 0 = g' at hg ⊢
  have hq : ∀ k, HasDerivAt (fun t => (c t).1 k) (v.1 k) 0 := fun k =>
    (coordFst k).hasFDerivAt.comp_hasDerivAt 0 hc
  have hp' : ∀ k, HasDerivAt (fun t => (c t).2 k) (v.2 k) 0 := fun k =>
    (coordSnd k).hasFDerivAt.comp_hasDerivAt 0 hc
  have hz : ∀ k, HasDerivAt (fun t => conePoint (c t) k)
      (⟨g' * a.1 k + √‖a.2‖ * v.1 k,
        -(v.2 k * √‖a.2‖ - a.2 k * g') / √‖a.2‖ ^ 2⟩ : ℂ) 0 := by
    intro k
    have h := ((hg.mul (hq k)).ofReal_comp).sub
      ((((hp' k).div hg (by rw [hc0]; positivity)).ofReal_comp).mul_const Complex.I)
    rw [hc0] at h
    refine h.congr_deriv ?_
    apply Complex.ext <;> simp
    ring
  have h2 : HasDerivAt (fun t => quadricMatrix (conePoint (c t))) (quadricMatrix fun k =>
      ⟨g' * a.1 k + √‖a.2‖ * v.1 k, -(v.2 k * √‖a.2‖ - a.2 k * g') / √‖a.2‖ ^ 2⟩) 0 := by
    refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
    fin_cases i <;> fin_cases j <;> simp only [quadricMatrix, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
    exacts [(hz 0).add ((hz 1).const_mul _), (hz 2).add ((hz 3).const_mul _),
      (hz 2).neg.add ((hz 3).const_mul _), (hz 0).sub ((hz 1).const_mul _)]
  exact ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ)
    (Fin 2 → Fin 2 → ℂ)).hasFDerivAt.comp_hasDerivAt 0 hF).unique h2

/-- The transition pulls the cone form back to the canonical form of `T^*S³`. -/
theorem coneForm_conifoldMap (a u v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (ha : a ∈ cotangentSphere) (hp : a.2 ≠ 0) (hu : u ∈ cotangentSphereTangent a)
    (hv : v ∈ cotangentSphereTangent a) :
    coneForm ![fderiv ℝ conifoldMap a u, fderiv ℝ conifoldMap a v] =
      canonicalForm a ![u, v] := by
  obtain ⟨g₁, h₁⟩ := fderiv_conifoldMap_snd a u ha hp hu
  obtain ⟨g₂, h₂⟩ := fderiv_conifoldMap_snd a v ha hp hv
  rw [canonicalForm_apply, coneForm_quadric _ _ _ _ _ _ h₁ h₂]
  have hg0 : √‖a.2‖ ≠ 0 := by positivity
  have hu1 := hu.1
  have hu2 := hu.2
  have hv1 := hv.1
  have hv2 := hv.2
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four]
    at hu1 hu2 hv1 hv2 ⊢
  generalize √‖a.2‖ = g at hg0 ⊢
  field_simp
  linear_combination g₂ * g * hu2 - g₁ * g * hv2

/-- The transition after the retraction. -/
def retractedMap (b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  conifoldMap (cotangentRetraction b)

theorem contDiffAt_retractedMap (b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (hb : b ∈ regularSet) : ContDiffAt ℝ ∞ retractedMap b :=
  (contDiffAt_conifoldMap (cotangentRetraction_mem hb.1) hb.2).comp b
    (contDiffAt_cotangentRetraction hb.1)

theorem twoForm_ext {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α β : V [⋀^Fin 2]→L[ℝ] ℝ} (h : ∀ u v, α ![u, v] = β ![u, v]) : α = β := by
  refine ContinuousAlternatingMap.ext fun m => ?_
  have hm : m = ![m 0, m 1] := by funext i; fin_cases i <;> rfl
  rw [hm]
  exact h _ _

/-- The part of the pulled back standard form beyond the canonical form. -/
def linePart (c : ℝ) (b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) [⋀^Fin 2]→L[ℝ] ℝ :=
  c • pullbackTwoForm retractedMap areaForm b

/-- The discrepancy of the standard form is the pulled back area form of the line. -/
theorem conifoldDiscrepancy_standardForm (c : ℝ)
    (b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (hb : b ∈ regularSet) :
    conifoldDiscrepancy (standardForm c) b = linePart c b := by
  refine twoForm_ext fun u v => ?_
  have hr := cotangentRetraction_mem hb.1
  have hF : fderiv ℝ retractedMap b =
      (fderiv ℝ conifoldMap (cotangentRetraction b)).comp (fderiv ℝ cotangentRetraction b) :=
    fderiv_comp b ((contDiffAt_conifoldMap hr hb.2).differentiableAt (by simp))
      ((contDiffAt_cotangentRetraction hb.1).differentiableAt (by simp))
  have key : coneForm ![fderiv ℝ retractedMap b u, fderiv ℝ retractedMap b v] =
      canonicalForm (cotangentRetraction b)
        ![fderiv ℝ cotangentRetraction b u, fderiv ℝ cotangentRetraction b v] := by
    rw [hF]
    exact coneForm_conifoldMap _ _ _ hr hb.2 (fderiv_mem_cotangentSphereTangent
      ((contDiffAt_cotangentRetraction hb.1).differentiableAt (by simp))
      ((continuousAt_fst.eventually_ne hb.1).mono fun _ h => cotangentRetraction_mem h) u)
      (fderiv_mem_cotangentSphereTangent
      ((contDiffAt_cotangentRetraction hb.1).differentiableAt (by simp))
      ((continuousAt_fst.eventually_ne hb.1).mono fun _ h => cotangentRetraction_mem h) v)
  rw [conifoldDiscrepancy, linePart, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, pullbackTwoForm_apply, pullbackTwoForm_apply,
    pullbackTwoForm_apply]
  change standardForm c (retractedMap b) ![fderiv ℝ retractedMap b u, fderiv ℝ retractedMap b v] -
    canonicalForm _ _ = _
  rw [standardForm, ContinuousAlternatingMap.add_apply, key, ContinuousAlternatingMap.smul_apply]
  ring

/-- The flat cone form has no discrepancy. -/
theorem conifoldDiscrepancy_coneForm (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (ha : a ∈ cotangentSphere) (hp : a.2 ≠ 0) : conifoldDiscrepancy (standardForm 0) a = 0 := by
  rw [conifoldDiscrepancy_standardForm 0 a (mem_regularSet a ha hp)]
  simp [linePart]

/-- The linear map `antisymm`. -/
def antisymmL (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℝ).comp
    (ContinuousLinearMap.compL ℝ V (V →L[ℝ] ℝ) (V [⋀^Fin 1]→L[ℝ] ℝ)
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ)
        (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap))

theorem pullback_areaForm_eq (b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    pullbackTwoForm retractedMap areaForm b =
      lineCoord 0 (retractedMap b) • antisymmL _ (((lineCoord 1).comp
          (fderiv ℝ retractedMap b)).smulRight ((lineCoord 2).comp (fderiv ℝ retractedMap b))) +
        lineCoord 1 (retractedMap b) • antisymmL _ (((lineCoord 2).comp
          (fderiv ℝ retractedMap b)).smulRight ((lineCoord 0).comp (fderiv ℝ retractedMap b))) +
        lineCoord 2 (retractedMap b) • antisymmL _ (((lineCoord 0).comp
          (fderiv ℝ retractedMap b)).smulRight ((lineCoord 1).comp (fderiv ℝ retractedMap b))) := by
  refine twoForm_ext fun u v => ?_
  have hL : ∀ B, antisymmL (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) B = antisymm B :=
    fun B => rfl
  rw [pullbackTwoForm_apply, areaForm_apply]
  simp [hL, antisymm_apply, lineCoord]

theorem contDiffAt_linePart (c : ℝ) (b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (hb : b ∈ regularSet) : ContDiffAt ℝ ∞ (linePart c) b := by
  have hg := contDiffAt_retractedMap b hb
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ retractedMap) b := hg.fderiv_right (by simp)
  have hx : ∀ i, ContDiffAt ℝ ∞ (fun y => lineCoord i (retractedMap y)) b := fun i =>
    (lineCoord i).contDiff.contDiffAt.comp b hg
  have hl : ∀ i, ContDiffAt ℝ ∞ (fun y => (lineCoord i).comp (fderiv ℝ retractedMap y)) b :=
    fun i => contDiffAt_const.clm_comp hD
  have hterm : ∀ i j k, ContDiffAt ℝ ∞ (fun y => lineCoord i (retractedMap y) • antisymmL _
      (((lineCoord j).comp (fderiv ℝ retractedMap y)).smulRight
        ((lineCoord k).comp (fderiv ℝ retractedMap y)))) b := by
    intro i j k
    let A : ((EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) →L[ℝ]
        (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) →L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) [⋀^Fin 2]→L[ℝ] ℝ := antisymmL _
    refine (hx i).smul ?_
    have hpair := (hl j).smulRight (hl k)
    exact (A.contDiff (n := ∞)).contDiffAt.comp b hpair
  have h : linePart c = fun y => c • pullbackTwoForm retractedMap areaForm y := rfl
  simp only [h, pullback_areaForm_eq]
  exact (((hterm 0 1 2).add (hterm 1 2 0)).add (hterm 2 0 1)).const_smul c

/-- The Liouville flow preserves the regular set. -/
theorem liouvilleFlow_regularSet (s : ℝ) (b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    cotangentRetraction (liouvilleFlow s b) = liouvilleFlow s (cotangentRetraction b) ∧
      (b ∈ regularSet → liouvilleFlow s b ∈ regularSet) :=
  ⟨cotangentRetraction_liouvilleFlow s b, fun hb => ⟨hb.1, by
    rw [cotangentRetraction_liouvilleFlow]
    exact smul_ne_zero (exp_pos s).ne' hb.2⟩⟩

/-- The line part does not change under the Liouville flow. -/
theorem linePart_liouvilleFlow (c s : ℝ)
    (b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (hb : b ∈ regularSet) :
    pullbackTwoForm (liouvilleFlow s) (linePart c) b = linePart c b := by
  let L : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →L[ℝ]
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (exp s • ContinuousLinearMap.snd ℝ _ _)
  let M : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (exp (s / 2) • ContinuousLinearMap.snd ℝ _ _)
  have hL : liouvilleFlow s = L := rfl
  have hcomp : retractedMap ∘ L = M ∘ retractedMap := by
    funext y
    rw [Function.comp_apply, Function.comp_apply, ← hL, retractedMap,
      (liouvilleFlow_regularSet s y).1, conifoldMap_liouvilleFlow]
    rfl
  have hd1 : DifferentiableAt ℝ retractedMap (L b) :=
    (contDiffAt_retractedMap _ ((liouvilleFlow_regularSet s b).2 hb)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ retractedMap b :=
    (contDiffAt_retractedMap b hb).differentiableAt (by simp)
  have hder : (fderiv ℝ retractedMap (L b)).comp L = M.comp (fderiv ℝ retractedMap b) := by
    have h1 := fderiv_comp b hd1 L.differentiableAt
    rw [hcomp, fderiv_comp b M.differentiableAt hd2, L.fderiv, M.fderiv] at h1
    exact h1.symm
  refine twoForm_ext fun u v => ?_
  rw [pullbackTwoForm_apply, hL, L.fderiv, linePart, linePart,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
    pullbackTwoForm_apply, pullbackTwoForm_apply]
  have hu : fderiv ℝ retractedMap (L b) (L u) = M (fderiv ℝ retractedMap b u) :=
    DFunLike.congr_fun hder u
  have hv : fderiv ℝ retractedMap (L b) (L v) = M (fderiv ℝ retractedMap b v) :=
    DFunLike.congr_fun hder v
  have hb' : retractedMap (L b) = M (retractedMap b) := congrFun hcomp b
  rw [hu, hv, hb']
  simp [areaForm_apply, M]

/-- The standard form is asymptotic to the cone form: an example. -/
theorem standardForm_isAsymptotic (c : ℝ) : IsAsymptoticToConeForm (standardForm c) := by
  refine ⟨1, one_pos, fun k => ?_⟩
  have hK : IsCompact {a | a ∈ cotangentSphere ∧ ‖a.2‖ = 1} := by
    refine ((isCompact_sphere 0 1).prod (isCompact_sphere 0 1)).of_isClosed_subset ?_
      (fun a ha => ⟨by simpa using ha.1.1, by simpa using ha.2⟩)
    exact ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hcont : ContinuousOn (fun a => ‖iteratedFDeriv ℝ k (linePart c) a‖)
      {a | a ∈ cotangentSphere ∧ ‖a.2‖ = 1} := by
    intro a ha
    have hreg := mem_regularSet a ha.1 (fun h => by simpa [h] using ha.2)
    exact ((contDiffAt_linePart c a hreg).iteratedFDeriv_right (m := 0)
      (by exact_mod_cast le_top)).continuousAt.norm.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.bddAbove_image hcont
  refine ⟨C, fun s _ a ha hp => ?_⟩
  have hreg := mem_regularSet a ha (fun h => by simp [h] at hp)
  have heq : pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy (standardForm c)) =ᶠ[nhds a]
      linePart c := by
    filter_upwards [isOpen_regularSet.mem_nhds hreg] with y hy
    rw [← linePart_liouvilleFlow c s y hy, pullbackTwoForm, pullbackTwoForm,
      conifoldDiscrepancy_standardForm c _ ((liouvilleFlow_regularSet s y).2 hy)]
  rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds]
  simpa using hC (Set.mem_image_of_mem _ ⟨ha, hp⟩)

end

end ConifoldTransition.ResolvedConifoldTest
