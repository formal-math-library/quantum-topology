/-
The flat connection which replaces an integral normal form in a tube.
-/
import Canon.Gauge.ChernSimons
import Canon.Lemmas.Gauge.ChernSimons.TraceForm
import Canon.Lemmas.Gauge.KirkKlassen.DiscGauge
import Canon.Lemmas.Gauge.KirkKlassen.FamilyDerivativeTube
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The flat model of an integral normal form

If a connection is the normal form `-2πi H (k du + b dv)` in a tube, `k` an integer, and is flat
outside the tube of radius `1 / 2`, it agrees outside the tube of radius `7 / 10` with a flat
connection: inside it is `G⁻¹ dG + b dv G⁻¹ (-2πi H) G` for an extension `G` of the loop of the
meridian over the disc.  The Chern–Simons forms differ by an exact form and `-8 k b g'`, `g'` the
radial derivative of the cut-off, so the functional drops by `2 k b`.

## Main results

* `Gauge.extDeriv_tube_apply`: the exterior derivative of a one-form in the coordinates of a tube.
* `Gauge.exists_isFlat_of_tubeNormalForm`: the flat model.
-/

open Set Filter MeasureTheory Manifold Module
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

/-- The angle form of the plane with weight `turnWeight`, on a vector. -/
def turnCoeff (e z : ℂ) : ℝ :=
  turnWeight (Complex.normSq z) / (2 * Real.pi) * (starRingEnd ℂ z * e).im

/-- It is smooth. -/
theorem contDiff_turnCoeff (e : ℂ) : ContDiff ℝ ∞ (turnCoeff e) :=
  ((contDiff_turnWeight.comp Knot.contDiff_normSq).div_const _).mul
    (Complex.imCLM.contDiff.comp (Complex.conjCLE.contDiff.mul contDiff_const))

/-- The differential of the angle form is the radial derivative over `π` times the area. -/
theorem fderiv_turnCoeff_sub (z : ℂ) :
    fderiv ℝ (turnCoeff Complex.I) z 1 - fderiv ℝ (turnCoeff 1) z Complex.I =
      deriv turnPrimitive (Complex.normSq z) / Real.pi := by
  have hd : ∀ e v : ℂ, fderiv ℝ (turnCoeff e) z v =
      deriv turnWeight (Complex.normSq z) * (2 * (z.re * v.re + z.im * v.im)) / (2 * Real.pi) *
          (z.re * e.im - z.im * e.re) +
        turnWeight (Complex.normSq z) / (2 * Real.pi) * (v.re * e.im - v.im * e.re) := by
    intro e v
    have hsq : HasFDerivAt (fun q : ℂ => q.re * q.re + q.im * q.im) _ z :=
      (Complex.reCLM.hasFDerivAt.mul Complex.reCLM.hasFDerivAt).add
        (Complex.imCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt)
    have hk : HasFDerivAt (fun q : ℂ => turnWeight (q.re * q.re + q.im * q.im)) _ z :=
      (contDiff_turnWeight.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z hsq
    have hc : HasFDerivAt (fun q : ℂ => q.re * e.im - q.im * e.re) _ z :=
      (Complex.reCLM.hasFDerivAt.mul_const e.im).sub (Complex.imCLM.hasFDerivAt.mul_const e.re)
    have h := ((hk.mul_const (2 * Real.pi)⁻¹).mul hc).congr_of_eventuallyEq
      (f₁ := turnCoeff e) (Eventually.of_forall fun q => by
        simp [turnCoeff, Complex.normSq_apply, Complex.mul_im]
        ring)
    rw [h.fderiv]
    simp [Complex.normSq_apply]
    ring
  have hder : deriv turnPrimitive (Complex.normSq z) = turnWeight (Complex.normSq z) +
      Complex.normSq z * deriv turnWeight (Complex.normSq z) :=
    ((hasDerivAt_id (Complex.normSq z)).mul
      (contDiff_turnWeight.differentiable (by simp) _).hasDerivAt).deriv.trans (by simp)
  rw [hd, hd, hder, Complex.normSq_apply]
  have := Real.pi_ne_zero
  simp
  field_simp
  ring

/-- The integral of a directional derivative of a function with compact support vanishes. -/
theorem integral_fderiv_apply_eq_zero {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfs : HasCompactSupport f) (v : ℂ) : ∫ z, fderiv ℝ f z v = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ℂ))
    (f := fun _ => (1 : ℂ)) (g := f) (v := v) (by simp) ?_ ?_
    (fun x _ => differentiableAt_const _) (fun x _ => (hf.differentiable (by simp)) x)
  · simpa using h
  · simpa using ((hf.continuous_fderiv (by simp)).clm_apply continuous_const
      ).integrable_of_hasCompactSupport (hfs.fderiv_apply (𝕜 := ℝ) v)
  · simpa using hf.continuous.integrable_of_hasCompactSupport hfs

/-- The algebra of the Chern–Simons density of a pulled-back flat form. -/
theorem traceCLM_flat_density (c : ℝ) (β a₁ a₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    traceCLM 2 ((c • β) * (a₂ * a₁ - a₁ * a₂) - a₁ * (c • (a₂ * β - β * a₂)) +
        a₂ * (c • (a₁ * β - β * a₁))) +
      (2 : ℝ) • traceCLM 2 ((c • β) * (a₁ * a₂ - a₂ * a₁)) =
      -(c • (traceCLM 2 (β * (a₁ * a₂)) - traceCLM 2 (β * (a₂ * a₁)))) := by
  have e : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, traceCLM 2 (X * (Y * β)) = traceCLM 2 (β * (X * Y)) :=
    fun X Y => by rw [← mul_assoc, traceCLM_mul_comm]
  have e' : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, traceCLM 2 (X * (β * Y)) = traceCLM 2 (β * (Y * X)) :=
    fun X Y => by rw [traceCLM_mul_comm, mul_assoc]
  simp only [smul_mul_assoc, mul_smul_comm, mul_sub, map_sub, map_add, map_smul, e, e']
  module

/-- The derivative of the disc gauge is skew for its left translation. -/
theorem star_fderiv_discGauge (k : ℤ) (z v : ℂ) :
    star (fderiv ℝ (fun q => (discGauge k q : Matrix (Fin 2) (Fin 2) ℂ)) z v) =
      -(star (discGauge k z : Matrix (Fin 2) (Fin 2) ℂ) *
        fderiv ℝ (fun q => (discGauge k q : Matrix (Fin 2) (Fin 2) ℂ)) z v *
        star (discGauge k z : Matrix (Fin 2) (Fin 2) ℂ)) := by
  set G : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun q => (discGauge k q : Matrix (Fin 2) (Fin 2) ℂ)
  have hd := ((contDiff_coe_discGauge k).differentiable (by simp) z).hasFDerivAt
  have hGG : G z * star (G z) = 1 := Matrix.mem_unitaryGroup_iff.mp (discGauge k z).2.1
  have hone : HasFDerivAt (fun q => star (G q) * G q) (0 : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) z :=
    (hasFDerivAt_const (1 : Matrix (Fin 2) (Fin 2) ℂ) z).congr_of_eventuallyEq
      (Eventually.of_forall fun q => Matrix.mem_unitaryGroup_iff'.mp (discGauge k q).2.1)
  have h := congrArg (fun L : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L v)
    ((hd.star.mul' hd).unique hone)
  simp [starL'] at h
  have h' := congrArg (· * star (G z)) h
  simp only [G, add_mul, zero_mul, mul_assoc] at h' hGG
  rw [hGG, mul_one] at h'
  rw [mul_assoc, eq_neg_iff_add_eq_zero]
  exact (add_comm _ _).trans h'

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {K : Knot.Link (𝓡 3) Y 1}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The map of a tube as a map of the normed space `ℝ × ℂ`. -/
theorem contMDiff_tube (T : Knot.Tube K) : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T 0) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact T.contMDiff' 0

/-- **The exterior derivative in a tube.**  If the values of a smooth one-form on the coordinate
vectors `u`, `u'` have the derivatives `L`, `L'`, its exterior derivative on them is
`L' u - L u'`. -/
theorem extDeriv_tube_apply (T : Knot.Tube K)
    {η : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hη : IsSmoothForm (𝓡 3) η) {p : ℝ × ℂ} {u u' : ℝ × ℂ}
    {L L' : (ℝ × ℂ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hL : HasFDerivAt (fun q => η (T 0 q) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) q u]) L p)
    (hL' : HasFDerivAt (fun q => η (T 0 q) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) q u']) L' p) :
    Manifold.extDeriv (𝓡 3) η (T 0 p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p u,
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p u'] = L' u - L u' := by
  have hT := contMDiff_tube T
  set γ : ℝ × ℂ → (ℝ × ℂ) [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) η
  have hγd : DifferentiableAt ℝ γ p := by
    have h := (contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun q => hT q)
      (hη.contDiffWithinAt (T 0 p))).differentiableWithinAt (by simp)
    rw [formInChart_modelSpace, ModelWithCorners.range_eq_univ] at h
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] at h
    exact differentiableWithinAt_univ.1 h
  have hpull := extDeriv_pullback_apply (Eventually.of_forall fun q => hT q)
    (hη.differentiableWithinAt (T 0 p))
  have hγ : ∀ q w, γ q ![w] = η (T 0 q) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) q w] := fun q w => by
    refine congrArg (η (T 0 q)) (funext fun i => ?_)
    fin_cases i
    rfl
  have hap : ∀ w (M : (ℝ × ℂ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ),
      HasFDerivAt (fun q => η (T 0 q) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) q w]) M p →
      ∀ z, fderiv ℝ γ p z ![w] = M z := fun w M hM z => by
    have h1 := (ContinuousAlternatingMap.apply ℝ (ℝ × ℂ) (Matrix (Fin 2) (Fin 2) ℂ)
      ![w]).hasFDerivAt.comp p hγd.hasFDerivAt
    exact congrArg (fun N : (ℝ × ℂ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => N z)
      (h1.unique (hM.congr_of_eventuallyEq (Eventually.of_forall fun q => hγ q w)))
  have hd : _root_.extDeriv γ p ![u, u'] = L' u - L u' := by
    rw [← extDerivWithin_univ, extDerivWithin_one_apply hγd.differentiableWithinAt
      uniqueDiffWithinAt_univ, fderivWithin_univ, hap u' L' hL' u, hap u L hL u']
  rw [← congrFun (extDeriv_self (E := ℝ × ℂ) (k := 1) γ) p, hpull] at hd
  rw [← hd]
  show _ = Manifold.extDeriv (𝓡 3) η (T 0 p) fun i =>
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p (![u, u'] i)
  congr 1
  funext i
  fin_cases i <;> rfl

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The differential of a tube is onto. -/
theorem surjective_mfderiv_tube (T : Knot.Tube K) (p : ℝ × ℂ) :
    Function.Surjective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p) := by
  have hi : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p) := by
    have h := T.mfderiv_injective 0 p
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  set L : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (L : (ℝ × ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))
    (by simp [Complex.finrank_real_complex])).1 hi

variable [T2Space Y]

/-- The one-form `Ĝ⁻¹ dĜ + b dv Ĝ⁻¹ (-2πi H) Ĝ`, `Ĝ` the disc gauge read in the tube. -/
def flatInnerForm (T : Knot.Tube K) (k : ℤ) (b : ℝ) :
    (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ := fun y =>
  (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)
      (star (discGauge k (tubeExtend T discFactor y) : Matrix (Fin 2) (Fin 2) ℂ))
    ).compContinuousAlternatingMap
      (Manifold.extDeriv (𝓡 3) (fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (TangentSpace (𝓡 3) z) (Fin 0)
        (discGauge k (tubeExtend T discFactor z) : Matrix (Fin 2) (Fin 2) ℂ)) y) +
  ((ContinuousLinearMap.lsmul ℝ ℝ).flip
      (b • (star (discGauge k (tubeExtend T discFactor y) : Matrix (Fin 2) (Fin 2) ℂ) *
        turnGenerator * (discGauge k (tubeExtend T discFactor y) : Matrix (Fin 2) (Fin 2) ℂ)))
    ).compContinuousAlternatingMap (parallelForm T y)

/-- The disc gauge read in the tube is smooth. -/
theorem contMDiff_discGauge_tubeExtend (T : Knot.Tube K) (k : ℤ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      fun y => (discGauge k (tubeExtend T discFactor y) : Matrix (Fin 2) (Fin 2) ℂ) :=
  (contDiff_coe_discGauge k).contMDiff.comp
    (contMDiff_tubeExtend T contDiff_discFactor periodic_discFactor fun s w hw => by
      simp [discFactor, tubeCut_normSq_eq_zero hw])

/-- It is smooth. -/
theorem isSmoothForm_flatInnerForm (T : Knot.Tube K) (k : ℤ) (b : ℝ) :
    IsSmoothForm (𝓡 3) (flatInnerForm T k b) := by
  have hG := contMDiff_discGauge_tubeExtend T k
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      fun y => star (discGauge k (tubeExtend T discFactor y) : Matrix (Fin 2) (Fin 2) ℂ) :=
    (starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] Matrix (Fin 2) (Fin 2) ℂ).contDiff.contMDiff.comp hG
  refine IsSmoothForm.add ?_ ?_
  · exact IsSmoothForm.bilinear_comp _ hs ((isSmoothForm_constOfIsEmpty_iff _).2 hG).extDeriv
  · refine IsSmoothForm.bilinear_comp _ ?_ (isSmoothForm_parallelForm T)
    exact (contDiff_const_smul b).contMDiff.comp (contDiff_mul.comp_contMDiff
      ((contDiff_mul.comp_contMDiff (hs.prodMk_space contMDiff_const)).prodMk_space hG))

/-- The value on a vector. -/
theorem flatInnerForm_apply (T : Knot.Tube K) (k : ℤ) (b : ℝ) (y : Y) (v : TangentSpace (𝓡 3) y) :
    flatInnerForm T k b y ![v] =
      star (discGauge k (tubeExtend T discFactor y) : Matrix (Fin 2) (Fin 2) ℂ) *
          NormedSpace.fromTangentSpace _ (mfderiv (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
            (fun z => (discGauge k (tubeExtend T discFactor z) : Matrix (Fin 2) (Fin 2) ℂ)) y v) +
        (parallelForm T y ![v] * b) •
          (star (discGauge k (tubeExtend T discFactor y) : Matrix (Fin 2) (Fin 2) ℂ) *
            turnGenerator *
            (discGauge k (tubeExtend T discFactor y) : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [← smul_smul]
  refine congrArg₂ (· + ·) (congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ =>
    star (discGauge k (tubeExtend T discFactor y) : Matrix (Fin 2) (Fin 2) ℂ) * X) ?_) rfl
  exact extDeriv_constOfIsEmpty_apply _ y
    ((contMDiff_discGauge_tubeExtend T k).mdifferentiableAt (by simp)) v

/-- Its values on the coordinate vectors of the tube. -/
theorem flatInnerForm_mfderiv (T : Knot.Tube K) (k : ℤ) (b : ℝ) {p : ℝ × ℂ} (hp : ‖p.2‖ < 4 / 5)
    (v : ℝ × ℂ) :
    flatInnerForm T k b (T 0 p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p v] =
      star (discGauge k p.2 : Matrix (Fin 2) (Fin 2) ℂ) *
          fderiv ℝ (fun z => (discGauge k z : Matrix (Fin 2) (Fin 2) ℂ)) p.2 v.2 +
        (b * (-v.1 / (2 * Real.pi))) • (star (discGauge k p.2 : Matrix (Fin 2) (Fin 2) ℂ) *
          turnGenerator * (discGauge k p.2 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hW : tubeExtend T discFactor (T 0 p) = p.2 := by
    rw [tubeExtend_apply T periodic_discFactor]
    simp [discFactor, tubeCut_normSq_eq_one hp.le]
  have hG := contMDiff_discGauge_tubeExtend T k
  have hv : parallelForm T (T 0 p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p v] =
      -v.1 / (2 * Real.pi) := by
    have h := tubeNormalForm_mfderiv T 0 1 hp v
    rw [tubeNormalForm_apply] at h
    simp only [zero_mul, one_mul, zero_add] at h
    exact smul_left_injective ℝ (fun h0 => by
      have := congrFun (congrFun h0 0) 0
      simp [turnGenerator] at this) h
  have hev : (fun q : ℝ × ℂ => (discGauge k (tubeExtend T discFactor (T 0 q)) :
      Matrix (Fin 2) (Fin 2) ℂ)) =ᶠ[𝓝 p] fun q => (discGauge k q.2 : Matrix (Fin 2) (Fin 2) ℂ) := by
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp] with q hq
    rw [tubeExtend_apply T periodic_discFactor]
    simp [discFactor, tubeCut_normSq_eq_one (le_of_lt hq)]
  have hd := (hG.mdifferentiableAt (by simp) (x := T 0 p)).hasMFDerivAt.comp p
    ((contMDiff_tube T p).mdifferentiableAt (by simp)).hasMFDerivAt
  have hd' : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
      (fun q : ℝ × ℂ => (discGauge k (tubeExtend T discFactor (T 0 q)) :
        Matrix (Fin 2) (Fin 2) ℂ)) p
      ((fderiv ℝ (fun z => (discGauge k z : Matrix (Fin 2) (Fin 2) ℂ)) p.2).comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ)) :=
    (((contDiff_coe_discGauge k).differentiable (by simp) p.2).hasFDerivAt.comp p
      hasFDerivAt_snd).hasMFDerivAt.congr_of_eventuallyEq hev
  have hdd := congrArg (fun L : (ℝ × ℂ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L v)
    (hd.mfderiv.symm.trans hd'.mfderiv)
  rw [flatInnerForm_apply, hv, hW, mul_comm _ b]
  congr 2

/-- Its values lie in the Lie algebra of `SU(2)`. -/
theorem flatInnerForm_mem (T : Knot.Tube K) (k : ℤ) (b : ℝ) (y : Y)
    (v : Fin 1 → TangentSpace (𝓡 3) y) :
    flatInnerForm T k b y v ∈ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  have hG := contMDiff_discGauge_tubeExtend T k
  set g := discGauge k (tubeExtend T discFactor y)
  have h1 := (mem_lieAlgebra_specialUnitaryGroup_iff _).1
    (star_mul_mfderiv_mem_lieAlgebra (U := univ)
      (h := fun z => discGauge k (tubeExtend T discFactor z)) (fun z _ => hG z) (mem_univ y) (v 0))
  have h2 := (mem_lieAlgebra_specialUnitaryGroup_iff _).1
    (smul_turnGenerator_mem (parallelForm T y ![v 0] * b))
  rw [hv, flatInnerForm_apply, mem_lieAlgebra_specialUnitaryGroup_iff, ← smul_mul_assoc,
    ← mul_smul_comm]
  set X := (parallelForm T y ![v 0] * b) • turnGenerator
  have hgg : (g : Matrix (Fin 2) (Fin 2) ℂ) * star (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp g.2.1
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_add, neg_add]
    refine congrArg₂ (· + ·) h1.1 ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h2.1, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    simp [mul_assoc]
  · rw [Matrix.trace_add, Matrix.trace_mul_comm _ (g : Matrix (Fin 2) (Fin 2) ℂ), ← mul_assoc, hgg,
      one_mul, h2.2, add_zero]
    exact h1.2

/-- For `‖w‖ ≥ 1 / 2` it is the normal form of the angles `k` and `b`. -/
theorem flatInnerForm_eq_tubeNormalForm (T : Knot.Tube K) (k : ℤ) (b : ℝ) {s : ℝ} {w : ℂ}
    (hw : 1 / 2 ≤ ‖w‖) (hw' : ‖w‖ < 4 / 5) :
    flatInnerForm T k b (T 0 (s, w)) = tubeNormalForm T k b (T 0 (s, w)) := by
  have hD := surjective_mfderiv_tube T (s, w)
  refine ContinuousAlternatingMap.ext fun x => ?_
  obtain ⟨v, hv⟩ := hD (x 0)
  have hx : x = ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (s, w) v] := by
    funext i
    fin_cases i
    exact hv.symm
  obtain ⟨hlog, hcomm⟩ := star_discGauge_mul_fderiv k hw v.2
  rw [hx]
  refine (flatInnerForm_mfderiv T k b (p := (s, w)) hw' v).trans
    ((tubeNormalForm_mfderiv T k b (p := (s, w)) hw' v).trans ?_).symm
  have hXX : star (discGauge k w : Matrix (Fin 2) (Fin 2) ℂ) * turnGenerator *
      (discGauge k w : Matrix (Fin 2) (Fin 2) ℂ) = turnGenerator := by
    rw [mul_assoc, ← hcomm.eq, ← mul_assoc,
      Matrix.mem_unitaryGroup_iff'.mp (discGauge k w).2.1, one_mul]
  dsimp only
  rw [hlog, hXX]
  exact add_smul _ _ _

variable [CompactSpace Y]

/-- **The flat model.**  An integral normal form in a tube, flat outside the tube of radius
`1 / 2`, can be replaced inside the tube of radius `7 / 10` by a flat connection, and the
Chern–Simons functional drops by `2 k b`. -/
theorem exists_isFlat_of_tubeNormalForm (oY : Manifold.Orientation (𝓡 3) Y)
    (T : Knot.Tube K) (hT : T.PreservesOrientation oY) (k : ℤ) (b : ℝ)
    (A : Connection (𝓡 3) Y (specialUnitaryGroup (Fin 2) ℂ))
    (hin : ∀ s w, ‖w‖ < 4 / 5 → A (T 0 (s, w)) = tubeNormalForm T k b (T 0 (s, w)))
    (hout : ∀ y, (∀ s w, T 0 (s, w) = y → 1 / 2 < ‖w‖) → A.curvature y = 0) :
    ∃ A' : Connection (𝓡 3) Y (specialUnitaryGroup (Fin 2) ℂ), A'.IsFlat ∧
      (∀ y, (∀ s w, T 0 (s, w) = y → 7 / 10 < ‖w‖) → A' y = A y) ∧
      chernSimons oY A' = chernSimons oY A - ((2 * k * b : ℝ) : ℂ) := by
  classical
  set O := T 0 '' (univ ×ˢ Metric.ball (0 : ℂ) (4 / 5))
  set C := T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) (7 / 10))
  have hO : IsOpen O := T.isOpenMap 0 _ (isOpen_univ.prod Metric.isOpen_ball)
  have hC : IsOpen Cᶜ := (T.isCompact_image_closedBall 0 _).isClosed.isOpen_compl
  have hmemC : ∀ y, y ∈ Cᶜ ↔ ∀ s w, T 0 (s, w) = y → 7 / 10 < ‖w‖ := fun y =>
    ⟨fun h s w he => not_le.1 fun hw => h ⟨(s, w), ⟨trivial, mem_closedBall_zero_iff.2 hw⟩, he⟩,
      fun h ⟨⟨s, w⟩, ⟨_, hw⟩, he⟩ => not_lt.2 (mem_closedBall_zero_iff.1 hw) (h s w he)⟩
  let η : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ := fun y =>
    if y ∈ O then flatInnerForm T k b y else A y
  have hηO : ∀ y ∈ O, η y = flatInnerForm T k b y := fun y hy => if_pos hy
  have hηC : ∀ y ∈ Cᶜ, η y = A y := by
    intro y hy
    by_cases h : y ∈ O
    · obtain ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := h
      rw [hηO _ ⟨(s, w), ⟨trivial, hw⟩, rfl⟩, flatInnerForm_eq_tubeNormalForm T k b
        (((hmemC _).1 hy s w rfl).le.trans' (by norm_num)) (mem_ball_zero_iff.1 hw),
        hin s w (mem_ball_zero_iff.1 hw)]
    · exact if_neg h
  have hcov : ∀ y, y ∈ O ∨ y ∈ Cᶜ := fun y => by
    by_contra! h
    obtain ⟨⟨s, w⟩, ⟨-, hw⟩, he⟩ := not_not.1 h.2
    exact h.1 ⟨(s, w), ⟨trivial,
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).trans_lt (by norm_num))⟩, he⟩
  have hsm : IsSmoothForm (𝓡 3) η := by
    intro y₀ z hz
    have hloc : ∀ (W : Set Y) (θ : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ]
        Matrix (Fin 2) (Fin 2) ℂ), IsOpen W → IsSmoothForm (𝓡 3) θ → (∀ y ∈ W, η y = θ y) →
        (extChartAt (𝓡 3) y₀).symm z ∈ W →
        ContDiffWithinAt ℝ ∞ (formInChartB (𝓡 3) y₀ η) (extChartAt (𝓡 3) y₀).target z := by
      intro W θ hW hθ he hzW
      refine (hθ y₀ z hz).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds
          ((continuousAt_extChartAt_symm'' hz).preimage_mem_nhds (hW.mem_nhds hzW))] with x hx
        ext v
        simp only [formInChart_apply, he _ hx]
      · ext v
        simp only [formInChart_apply, he _ hzW]
    rcases hcov ((extChartAt (𝓡 3) y₀).symm z) with h | h
    exacts [hloc O _ hO (isSmoothForm_flatInnerForm T k b) hηO h, hloc Cᶜ _ hC A.smooth' hηC h]
  let A' : Connection (𝓡 3) Y (specialUnitaryGroup (Fin 2) ℂ) := ⟨η, hsm, fun y v => by
    by_cases h : y ∈ O
    · rw [show η y = _ from hηO y h]
      exact flatInnerForm_mem T k b y v
    · rw [show η y = _ from if_neg h]
      exact A.mem_lieAlgebra' y v⟩
  -- outside the smaller tube nothing changes
  have hdC : ∀ y ∈ Cᶜ, Manifold.extDeriv (𝓡 3) η y = Manifold.extDeriv (𝓡 3) A.toFun y :=
    fun y hy => extDeriv_congr_of_eqOn hC hηC hy
  -- the coordinates of the tube
  set D := fun p => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p with hD
  set G : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z => (discGauge k z : Matrix (Fin 2) (Fin 2) ℂ)
  have hGs : ContDiff ℝ ∞ G := contDiff_coe_discGauge k
  set dG := fderiv ℝ G
  have hdGs : ContDiff ℝ ∞ dG := hGs.fderiv_right (m := ∞) le_rfl
  have hval' : ∀ q : ℝ × ℂ, ‖q.2‖ < 4 / 5 → ∀ u : ℝ × ℂ, η (T 0 q) ![D q u] =
      star (G q.2) * dG q.2 u.2 +
        (b * (-u.1 / (2 * Real.pi))) • (star (G q.2) * turnGenerator * G q.2) := fun q hq u => by
    rw [hηO _ ⟨q, ⟨trivial, mem_ball_zero_iff.2 hq⟩, rfl⟩]
    exact flatInnerForm_mfderiv T k b hq u
  have hval : ∀ q : ℝ × ℂ, ‖q.2‖ < 4 / 5 → ∀ u : ℝ × ℂ, A (T 0 q) ![D q u] =
      ((k : ℝ) * turnCoeff u.2 q.2 + b * (-u.1 / (2 * Real.pi))) • turnGenerator := fun q hq u => by
    rw [hin q.1 q.2 hq]
    exact tubeNormalForm_mfderiv T _ _ hq u
  have hext' : ∀ p : ℝ × ℂ, ‖p.2‖ < 4 / 5 → ∀ u u' : ℝ × ℂ,
      Manifold.extDeriv (𝓡 3) η (T 0 p) ![D p u, D p u'] +
        (η (T 0 p) ![D p u] * η (T 0 p) ![D p u'] - η (T 0 p) ![D p u'] * η (T 0 p) ![D p u]) =
      0 := by
    intro p hp u u'
    have hG : HasFDerivAt (fun q : ℝ × ℂ => G q.2)
        ((dG p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
      ((hGs.differentiable (by simp) p.2).hasFDerivAt).comp p hasFDerivAt_snd
    have hdG : HasFDerivAt (fun q : ℝ × ℂ => dG q.2)
        ((fderiv ℝ dG p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
      ((hdGs.differentiable (by simp) p.2).hasFDerivAt).comp p hasFDerivAt_snd
    have hst := hG.star
    have hev : ∀ᶠ q in 𝓝 p, ‖q.2‖ < 4 / 5 :=
      (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp
    have hcoef := fun w : ℝ × ℂ => ((hst.mul' (hdG.clm_apply (hasFDerivAt_const w.2 p))).add
      (((hst.mul_const' turnGenerator).mul' hG).const_smul (b * (-w.1 / (2 * Real.pi))))
        ).congr_of_eventuallyEq (hev.mono fun q hq => hval' q hq w)
    rw [extDeriv_tube_apply T hsm (hcoef u) (hcoef u'), hval' p hp, hval' p hp]
    have hsym : fderiv ℝ dG p.2 u.2 u'.2 = fderiv ℝ dG p.2 u'.2 u.2 :=
      (hGs.contDiffAt.isSymmSndFDerivAt
        (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)) _ _
    have hGG : G p.2 * star (G p.2) = 1 := Matrix.mem_unitaryGroup_iff.mp (discGauge k p.2).2.1
    have hskew : ∀ z, star (dG p.2 z) = -(star (G p.2) * dG p.2 z * star (G p.2)) :=
      star_fderiv_discGauge k p.2
    simp [starL', hskew, hsym]
    simp only [mul_assoc, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
      ← mul_assoc (G p.2) (star (G p.2)), hGG, one_mul]
    module
  refine ⟨A', fun y => ?_, fun y hy => hηC y ((hmemC y).2 hy), ?_⟩
  · rcases hcov y with h | h
    · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := h
      refine ContinuousAlternatingMap.ext fun x => ?_
      have hs := surjective_mfderiv_tube T p
      obtain ⟨u, hu⟩ := hs (x 0)
      obtain ⟨u', hu'⟩ := hs (x 1)
      have hx : x = ![D p u, D p u'] := by
        funext i
        fin_cases i
        exacts [hu.symm, hu'.symm]
      rw [hx]
      show Manifold.extDeriv (𝓡 3) η (T 0 p) ![D p u, D p u'] +
        wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ _) η η (T 0 p) ![D p u, D p u'] = 0
      rw [wedgeOne_apply_one]
      exact hext' p (mem_ball_zero_iff.1 hp) u u'
    · have hA := hout y fun s w he => ((hmemC y).1 h s w he).trans' (by norm_num)
      rw [Connection.curvature] at hA ⊢
      rw [Pi.add_apply] at hA ⊢
      rw [show Manifold.extDeriv (𝓡 3) A'.toFun y = _ from hdC y h,
        wedgeOne_congr (I := 𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ))
          (hηC y h) (hηC y h)]
      exact hA
  -- the integral
  have hfs : ∀ B : Connection (𝓡 3) Y (specialUnitaryGroup (Fin 2) ℂ),
      IsSmoothForm (𝓡 3) (chernSimons.form B) := fun B =>
    IsSmoothForm.clm_comp contMDiff_const
      ((B.smooth'.wedgeOne _ B.smooth'.extDeriv).add
        ((B.smooth'.wedgeOne _ (B.smooth'.wedgeOne _ B.smooth')).const_smul _))
  set θ := chernSimons.form A' - chernSimons.form A
  have hθ : IsSmoothForm (𝓡 3) θ := (hfs A').sub (hfs A)
  have hθC : ∀ y ∈ Cᶜ, θ y = 0 := fun y hy => by
    refine ContinuousAlternatingMap.ext fun x => sub_eq_zero.2 ?_
    rw [eq_vecCons_three x]
    refine (A'.csFormOf_apply traceCLM_mul_comm (2 / 3) y _ _ _).trans
      (Eq.trans ?_ (A.csFormOf_apply traceCLM_mul_comm (2 / 3) y _ _ _).symm)
    rw [show Manifold.extDeriv (𝓡 3) A'.toFun y = _ from hdC y hy,
      show A'.toFun y = _ from hηC y hy]
  -- the exact part
  set σ : ℂ → ℂ → ℂ := fun e z => traceCLM 2 (turnGenerator * (dG z e * star (G z))) +
    ((8 * Real.pi ^ 2 * k * turnCoeff e z : ℝ) : ℂ)
  have hσ : ∀ e, ContDiff ℝ ∞ (σ e) := fun e =>
    ((traceCLM 2).contDiff.comp (contDiff_const.mul ((hdGs.clm_apply contDiff_const).mul
      ((starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] Matrix (Fin 2) (Fin 2) ℂ).contDiff.comp hGs)))
      ).add (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_turnCoeff e)))
  have hσ0 : ∀ e z, 1 / 2 ≤ ‖z‖ → σ e z = 0 := by
    intro e z hz
    obtain ⟨hlog, hcomm⟩ := star_discGauge_mul_fderiv k hz e
    have hGG : G z * star (G z) = 1 := Matrix.mem_unitaryGroup_iff.mp (discGauge k z).2.1
    have h1 : dG z e = G z * (((k : ℝ) * turnCoeff e z) • turnGenerator) := by
      rw [show ((k : ℝ) * turnCoeff e z) • turnGenerator = star (G z) * dG z e from hlog.symm,
        ← mul_assoc, hGG, one_mul]
    simp only [σ, h1]
    rw [mul_smul_comm, hcomm.eq, smul_mul_assoc, mul_assoc turnGenerator, hGG, mul_one,
      mul_smul_comm, map_smul, trace_turnGenerator_mul, Complex.real_smul]
    push_cast
    ring
  have hσs : ∀ e, HasCompactSupport (σ e) := fun e =>
    HasCompactSupport.intro (isCompact_closedBall 0 (1 / 2)) fun z hz =>
      hσ0 e z (le_of_lt (by simpa using hz))
  have hσi : ∀ e v : ℂ, ∫ z in Metric.closedBall (0 : ℂ) (7 / 10), fderiv ℝ (σ e) z v = 0 := by
    intro e v
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_,
      integral_fderiv_apply_eq_zero (hσ e) (hσs e)]
    have hz' : 1 / 2 < ‖z‖ := lt_trans (by norm_num) (by simpa using hz : 7 / 10 < ‖z‖)
    have : σ e =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.tendsto.eventually (eventually_gt_nhds hz')]
        with q hq using hσ0 e q hq.le
    simp [this.fderiv_eq]
  -- the density
  have hdensity : ∀ p ∈ Ico (0 : ℝ) (2 * Real.pi) ×ˢ Metric.closedBall (0 : ℂ) (7 / 10),
      θ (T 0 p) ![D p (1, 0), D p (0, 1), D p (0, Complex.I)] =
        (b / (2 * Real.pi)) • (fderiv ℝ (σ Complex.I) p.2 1 - fderiv ℝ (σ 1) p.2 Complex.I) -
          ((8 * b * k * deriv turnPrimitive (Complex.normSq p.2) : ℝ) : ℂ) := by
    intro p hp
    have hp' : ‖p.2‖ < 4 / 5 := (mem_closedBall_zero_iff.1 hp.2).trans_lt (by norm_num)
    set z := p.2
    -- the normal form
    have hA0 : ∀ u : ℝ × ℂ, HasFDerivAt (fun q => A (T 0 q) ![D q u])
        ((((k : ℝ) • fderiv ℝ (turnCoeff u.2) z).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight
          turnGenerator) p := fun u => by
      have h := (((((contDiff_turnCoeff u.2).differentiable (by simp) p.2).hasFDerivAt.comp p
        hasFDerivAt_snd).const_mul (k : ℝ)).add_const (b * (-u.1 / (2 * Real.pi)))).smul_const
          turnGenerator
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp')
          fun q hq => hval q hq u)
      ext <;> simp [z]
    have hzero : turnCoeff 0 = fun _ => 0 := funext fun q => by simp [turnCoeff]
    have hAd : chernSimons.form A (T 0 p) ![D p (1, 0), D p (0, 1), D p (0, Complex.I)] =
        ((4 * b * k * deriv turnPrimitive (Complex.normSq z) : ℝ) : ℂ) := by
      refine (A.csFormOf_apply traceCLM_mul_comm (2 / 3) (T 0 p) _ _ _).trans ?_
      rw [extDeriv_tube_apply T A.smooth' (hA0 (0, 1)) (hA0 (0, Complex.I)),
        extDeriv_tube_apply T A.smooth' (hA0 (1, 0)) (hA0 (0, Complex.I)),
        extDeriv_tube_apply T A.smooth' (hA0 (1, 0)) (hA0 (0, 1)), hval p hp', hval p hp',
        hval p hp']
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', smul_apply, hzero, fderiv_const_apply,
        zero_apply, map_zero, smul_eq_mul, mul_zero, zero_smul, sub_self,
        add_zero, zero_add, ← sub_smul, ← mul_sub, fderiv_turnCoeff_sub, smul_mul_smul_comm,
        map_smul, Complex.real_smul]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      simp [turnCoeff]
      rw [trace_turnGenerator_mul]
      push_cast
      field_simp
      ring
    -- the flat form
    have hd := (hGs.differentiable (by simp) z).hasFDerivAt
    have hGG : G z * star (G z) = 1 := Matrix.mem_unitaryGroup_iff.mp (discGauge k z).2.1
    have hG1 : star (G z) * G z = 1 := Matrix.mem_unitaryGroup_iff'.mp (discGauge k z).2.1
    set β := star (G z) * turnGenerator * G z
    set a₁ := star (G z) * dG z 1
    set a₂ := star (G z) * dG z Complex.I
    have h0 : η (T 0 p) ![D p (1, 0)] = (-(b / (2 * Real.pi))) • β := by
      rw [hval' p hp']
      simp only [map_zero, mul_zero, zero_add]
      congr 1
      ring
    have h1 : η (T 0 p) ![D p (0, 1)] = a₁ := by rw [hval' p hp']; simp [a₁, z]
    have h2 : η (T 0 p) ![D p (0, Complex.I)] = a₂ := by rw [hval' p hp']; simp [a₂, z]
    have hAd' : chernSimons.form A' (T 0 p) ![D p (1, 0), D p (0, 1), D p (0, Complex.I)] =
        (b / (2 * Real.pi)) • (traceCLM 2 (β * (a₁ * a₂)) - traceCLM 2 (β * (a₂ * a₁))) := by
      refine (A'.csFormOf_apply traceCLM_mul_comm (2 / 3) (T 0 p) _ _ _).trans ?_
      rw [eq_neg_of_add_eq_zero_left (hext' p hp' (0, 1) (0, Complex.I)),
        eq_neg_of_add_eq_zero_left (hext' p hp' (1, 0) (0, Complex.I)),
        eq_neg_of_add_eq_zero_left (hext' p hp' (1, 0) (0, 1)),
        show A'.toFun (T 0 p) = η (T 0 p) from rfl, h0, h1, h2]
      have := traceCLM_flat_density (-(b / (2 * Real.pi))) β a₁ a₂
      refine (Eq.trans ?_ this).trans (by rw [neg_smul, neg_neg])
      rw [show (3 : ℝ) * (2 / 3) = 2 by norm_num]
      congr 2
      simp only [smul_mul_assoc, mul_smul_comm, mul_sub, mul_neg, smul_sub]
      module
    have hcurl : fderiv ℝ (σ Complex.I) z 1 - fderiv ℝ (σ 1) z Complex.I =
        (traceCLM 2 (β * (a₁ * a₂)) - traceCLM 2 (β * (a₂ * a₁))) +
          ((8 * Real.pi * k * deriv turnPrimitive (Complex.normSq z) : ℝ) : ℂ) := by
      have hdσ : ∀ e v, fderiv ℝ (σ e) z v =
          traceCLM 2 (turnGenerator * (fderiv ℝ dG z v e * star (G z))) +
          traceCLM 2 (turnGenerator * (dG z e * star (dG z v))) +
          ((8 * Real.pi ^ 2 * k * fderiv ℝ (turnCoeff e) z v : ℝ) : ℂ) := by
        intro e v
        have h := ((traceCLM 2).hasFDerivAt.comp z
          ((((hdGs.differentiable (by simp) z).hasFDerivAt.clm_apply (hasFDerivAt_const e z)).mul'
            hd.star).const_mul turnGenerator)).add
          (Complex.ofRealCLM.hasFDerivAt.comp z
            (((contDiff_turnCoeff e).differentiable (by simp) z).hasFDerivAt.const_mul
              (8 * Real.pi ^ 2 * k)))
        rw [show fderiv ℝ (σ e) z = _ from h.fderiv]
        simp [starL']
        ring
      have hsym : fderiv ℝ dG z 1 Complex.I = fderiv ℝ dG z Complex.I 1 :=
        (hGs.contDiffAt.isSymmSndFDerivAt
        (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)) _ _
      have hb : ∀ v e, traceCLM 2 (turnGenerator * (dG z e * star (dG z v))) =
          -traceCLM 2 (β * (star (G z) * dG z e * (star (G z) * dG z v))) := by
        intro v e
        have hs : star (dG z v) = -(star (G z) * dG z v * star (G z)) :=
          star_fderiv_discGauge k z v
        have e0 : β * (star (G z) * dG z e * (star (G z) * dG z v)) =
            star (G z) * (turnGenerator * (dG z e * (star (G z) * dG z v))) := by
          simp only [β, mul_assoc, ← mul_assoc (G z) (star (G z)), hGG, one_mul]
        rw [hs, mul_neg, mul_neg, map_neg, e0, traceCLM_mul_comm (star (G z))]
        simp only [mul_assoc]
      rw [hdσ, hdσ, hsym, hb, hb]
      simp only [a₁, a₂, eq_add_of_sub_eq (fderiv_turnCoeff_sub z)]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast
      field_simp
      ring
    show chernSimons.form A' (T 0 p) _ - chernSimons.form A (T 0 p) _ = _
    rw [hAd, hAd', hcurl, smul_add]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    simp [Complex.real_smul]
    field_simp
    ring
  have hsum : Manifold.integral (𝓡 3) oY (chernSimons.form A') =
      Manifold.integral (𝓡 3) oY θ + Manifold.integral (𝓡 3) oY (chernSimons.form A) := by
    rw [← integral_add_of_continuousInCharts (𝓡 3) oY hθ.continuousInCharts
      (hfs A).continuousInCharts (by rw [finrank_euclideanSpace_fin])]
    simp [θ]
  have hint : Manifold.integral (𝓡 3) oY θ = ((-(16 * Real.pi ^ 2 * k * b) : ℝ) : ℂ) := by
    rw [integral_eq_setIntegral_tube oY T hT hθ.continuousInCharts (r := 7 / 10)
      (fun y hy => hθC y hy),
      setIntegral_congr_fun (measurableSet_Ico.prod Metric.isClosed_closedBall.measurableSet)
        hdensity, Measure.volume_eq_prod]
    set f : ℂ → ℂ := fun z => (b / (2 * Real.pi)) •
      (fderiv ℝ (σ Complex.I) z 1 - fderiv ℝ (σ 1) z Complex.I) -
        ((8 * b * k * deriv turnPrimitive (Complex.normSq z) : ℝ) : ℂ)
    have hbox := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℂ))
      (fun _ => (1 : ℂ)) f (Ico (0 : ℝ) (2 * Real.pi)) (Metric.closedBall (0 : ℂ) (7 / 10))
    simp only [one_mul] at hbox
    refine hbox.trans ?_
    simp only [f]
    have hc : ∀ e v, IntegrableOn (fun z => fderiv ℝ (σ e) z v)
        (Metric.closedBall (0 : ℂ) (7 / 10)) := fun e v =>
      (((hσ e).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
        |>.integrableOn_compact (isCompact_closedBall _ _)
    have hg : IntegrableOn
        (fun z => ((8 * b * k * deriv turnPrimitive (Complex.normSq z) : ℝ) : ℂ))
        (Metric.closedBall (0 : ℂ) (7 / 10)) :=
      ((Complex.continuous_ofReal.comp ((continuous_const (y := 8 * b * (k : ℝ))).mul
        ((contDiff_turnPrimitive.continuous_deriv (by simp)).comp Knot.contDiff_normSq.continuous)))
        ).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hc2 : IntegrableOn (fun z => (b / (2 * Real.pi)) •
        (fderiv ℝ (σ Complex.I) z 1 - fderiv ℝ (σ 1) z Complex.I))
        (Metric.closedBall (0 : ℂ) (7 / 10)) :=
      ((hc Complex.I 1).sub (hc 1 Complex.I)).smul (b / (2 * Real.pi))
    rw [setIntegral_const, Real.volume_real_Ico_of_le Real.two_pi_pos.le, integral_sub hc2 hg,
      integral_smul, integral_sub (hc _ _) (hc _ _), hσi,
      hσi, sub_self, smul_zero, zero_sub, integral_complex_ofReal, integral_const_mul,
      setIntegral_closedBall_deriv_comp_normSq contDiff_turnPrimitive (by norm_num)]
    have h1 : Real.smoothTransition ((((7 / 10 : ℝ) ^ 2) - 9 / 100) / (16 / 100)) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    rw [turnPrimitive, turnPrimitive, turnWeight, h1]
    simp
    ring
  rw [chernSimons, chernSimons, hsum, hint]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp
  ring

end Gauge
