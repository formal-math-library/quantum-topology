/-
The normal form of an `SU(2)` connection in a tube of a knot, as a form on the whole manifold.
-/
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeCoordinates
import Canon.Lemmas.Knot.TubeShrink
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.LocalRightInverse

/-!
# The normal form in a tube

Let `T` be a tube of a knot.  A point `T (s, w)` has the angles `u = arg w / 2π` and
`v = -s / 2π`, in turns.  There are global one-forms `turnForm T` and `parallelForm T` which on
`‖w‖ ≤ 4 / 5` are `χ du` and `dv`, where `χ` is `1` for `‖w‖ ≥ 1 / 2` and vanishes near the core.

## Main definitions and results

* `Gauge.tubeNormalForm T a b`: the form `-2πi H (a turnForm + b parallelForm)`,
  `H = diag (1, -1)`, a smooth form with values in the Lie algebra of `SU(2)`.
* `Gauge.tubeNormalForm_mfderiv`: its pull-back to `‖w‖ ≤ 4 / 5`.
* `Gauge.turnForm_apply_eq`, `Gauge.parallelForm_apply_eq`: where `u` and `v` have smooth lifts
  and `1 / 2 ≤ ‖w‖ ≤ 4 / 5` the two forms are their differentials.
-/

open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator
open Set Filter

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

namespace Gauge

noncomputable section

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {K : Knot.Link (𝓡 3) Y 1}

open Classical in
/-- A function of the coordinates of a tube, extended by `0`. -/
def tubeExtend (T : Knot.Tube K) (φ : ℝ × ℂ → ℂ) (y : Y) : ℂ :=
  if h : ∃ p, T 0 p = y then φ h.choose else 0

theorem tubeExtend_apply (T : Knot.Tube K) {φ : ℝ × ℂ → ℂ}
    (hper : ∀ w, Function.Periodic (fun s => φ (s, w)) (2 * Real.pi)) (p : ℝ × ℂ) :
    tubeExtend T φ (T 0 p) = φ p := by
  have h : ∃ q, T 0 q = T 0 p := ⟨p, rfl⟩
  rw [tubeExtend, dif_pos h]
  obtain ⟨-, hw, k, hk⟩ := T.injective h.choose_spec
  rw [show h.choose = (p.1 + k * (2 * Real.pi), p.2) from Prod.ext (eq_add_of_sub_eq' hk) hw]
  exact (hper p.2).int_mul k p.1

theorem contMDiff_tubeExtend [T2Space Y] [IsManifold (𝓡 3) ∞ Y] (T : Knot.Tube K)
    {φ : ℝ × ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hper : ∀ w, Function.Periodic (fun s => φ (s, w)) (2 * Real.pi))
    (hsupp : ∀ s w, 9 / 10 ≤ ‖w‖ → φ (s, w) = 0) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (tubeExtend T φ) := by
  intro y
  by_cases hy : y ∈ T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) (9 / 10))
  · obtain ⟨q, -, rfl⟩ := hy
    have hT : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T 0) := by
      have h := T.contMDiff 0
      rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    have hTi : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) q) := by
      have h := T.mfderiv_injective 0 q
      rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    have hfin : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      simp [Complex.finrank_real_complex]
    set D : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) q
    obtain ⟨g, hgq, hg, hge⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
      (hT q) ⟨hTi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (D : (ℝ × ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) hfin).1 hTi⟩
    refine (hφ.contDiffAt.comp_contMDiffAt hg).congr_of_eventuallyEq ?_
    filter_upwards [hge] with z hz
    conv_lhs => rw [← hz]
    exact tubeExtend_apply T hper _
  · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(T.isCompact_image_closedBall 0 _).isClosed.isOpen_compl.mem_nhds hy] with z hz
    rw [tubeExtend]
    split_ifs with h
    · exact hsupp _ _ (not_lt.1 fun hw => absurd
        ⟨h.choose, ⟨mem_univ _, mem_closedBall_zero_iff.2 hw.le⟩, h.choose_spec⟩ hz)
    · rfl

/-- A function of the squared radius, `1` up to `4 / 5` and `0` from `9 / 10` on. -/
def tubeCut (r : ℝ) : ℝ := Real.smoothTransition ((81 / 100 - r) / (17 / 100))

theorem contDiff_tubeCut : ContDiff ℝ ∞ tubeCut :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem tubeCut_normSq_eq_one {w : ℂ} (hw : ‖w‖ ≤ 4 / 5) : tubeCut (Complex.normSq w) = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [Complex.normSq_eq_norm_sq, le_div_iff₀ (by norm_num : (0 : ℝ) < 17 / 100)]
  nlinarith [norm_nonneg w]

theorem tubeCut_normSq_eq_zero {w : ℂ} (hw : 9 / 10 ≤ ‖w‖) : tubeCut (Complex.normSq w) = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num))
  rw [Complex.normSq_eq_norm_sq]
  nlinarith

/-- The disc coordinate, cut off. -/
def discFactor (p : ℝ × ℂ) : ℂ := (tubeCut (Complex.normSq p.2) : ℂ) * p.2

/-- The circle coordinate of the reversed parallel, cut off. -/
def parallelFactor (p : ℝ × ℂ) : ℂ :=
  (tubeCut (Complex.normSq p.2) : ℂ) * Complex.exp (-(p.1 * Complex.I))

/-- A weight with value `1 / r` from `1 / 4` on which vanishes near `0`. -/
def turnWeight (r : ℝ) : ℝ := Real.smoothTransition ((r - 9 / 100) / (16 / 100)) / r

theorem contDiff_turnWeight : ContDiff ℝ ∞ turnWeight := by
  refine contDiff_iff_contDiffAt.2 fun r => ?_
  by_cases hr : r < 9 / 100
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hr] with t ht
    rw [turnWeight, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), zero_div]
  · exact (Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffAt.div contDiffAt_id
      (by simp; linarith)

/-- The form `g(|z|²) Im (z̄ dz) / 2π` of the plane. -/
def planeAngleForm (g : ℝ → ℝ) (z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
    ((g (Complex.normSq z) / (2 * Real.pi)) •
      Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ z)))

theorem planeAngleForm_apply (g : ℝ → ℝ) (z : ℂ) (v : Fin 1 → ℂ) :
    planeAngleForm g z v = g (Complex.normSq z) / (2 * Real.pi) * (starRingEnd ℂ z * v 0).im :=
  rfl

theorem isSmoothForm_planeAngleForm {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    Manifold.IsSmoothForm 𝓘(ℝ, ℂ) (planeAngleForm g) := by
  refine (Manifold.isSmoothForm_modelSpace_iff 𝓘(ℝ, ℂ) (planeAngleForm g)).2 ?_
  have h : ContDiff ℝ ∞ fun z : ℂ => (show ℂ [⋀^Fin 1]→L[ℝ] ℝ from planeAngleForm g z) := by
    refine (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ)
      (0 : Fin 1)).contDiff.comp ?_
    refine ((hg.comp Knot.contDiff_normSq).div_const _).smul ?_
    exact (contDiff_const (c := Complex.imCLM)).clm_comp
      ((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp Complex.conjCLE.contDiff)
  exact h.contDiffOn

/-- The one-form `χ du` of a tube, extended. -/
def turnForm (T : Knot.Tube K) : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ :=
  Manifold.pullback (𝓡 3) 𝓘(ℝ, ℂ) (tubeExtend T discFactor) (planeAngleForm turnWeight)

/-- The one-form `dv` of a tube, extended. -/
def parallelForm (T : Knot.Tube K) : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ :=
  Manifold.pullback (𝓡 3) 𝓘(ℝ, ℂ) (tubeExtend T parallelFactor) (planeAngleForm fun _ => 1)

theorem periodic_discFactor (w : ℂ) :
    Function.Periodic (fun s => discFactor (s, w)) (2 * Real.pi) := fun _ => rfl

theorem periodic_parallelFactor (w : ℂ) :
    Function.Periodic (fun s => parallelFactor (s, w)) (2 * Real.pi) := fun s => by
  simp only [parallelFactor]
  rw [show (-(((s + 2 * Real.pi : ℝ) : ℂ) * Complex.I)) =
    -(s * Complex.I) + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem contDiff_discFactor : ContDiff ℝ ∞ discFactor :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_tubeCut.comp (Knot.contDiff_normSq.comp contDiff_snd))).mul
    contDiff_snd

theorem contDiff_parallelFactor : ContDiff ℝ ∞ parallelFactor :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_tubeCut.comp (Knot.contDiff_normSq.comp contDiff_snd))).mul
    (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).neg.cexp)

/-- The generator `-2πi diag (1, -1)`. -/
def turnGenerator : Matrix (Fin 2) (Fin 2) ℂ :=
  (-(2 * Real.pi * Complex.I)) • Matrix.diagonal ![1, -1]

theorem smul_turnGenerator_mem (r : ℝ) :
    r • turnGenerator ∈ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
  refine (mem_lieAlgebra_specialUnitaryGroup_iff _).2 ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [turnGenerator]
  · simp [turnGenerator]

/-- The normal form `-2πi H (a du + b dv)` of a tube, extended. -/
def tubeNormalForm (T : Knot.Tube K) (a b : ℝ) :
    (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ := fun y =>
  ((ContinuousLinearMap.id ℝ ℝ).smulRight turnGenerator).compContinuousAlternatingMap
    (a • turnForm T y + b • parallelForm T y)

theorem tubeNormalForm_apply (T : Knot.Tube K) (a b : ℝ) (y : Y)
    (v : Fin 1 → TangentSpace (𝓡 3) y) :
    tubeNormalForm T a b y v = (a * turnForm T y v + b * parallelForm T y v) • turnGenerator :=
  rfl

theorem tubeNormalForm_mem (T : Knot.Tube K) (a b : ℝ) (y : Y)
    (v : Fin 1 → TangentSpace (𝓡 3) y) :
    tubeNormalForm T a b y v ∈ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
  rw [tubeNormalForm_apply]
  exact smul_turnGenerator_mem _

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y]

theorem isSmoothForm_turnForm (T : Knot.Tube K) : Manifold.IsSmoothForm (𝓡 3) (turnForm T) :=
  (isSmoothForm_planeAngleForm contDiff_turnWeight).pullback
    (contMDiff_tubeExtend T contDiff_discFactor periodic_discFactor fun s w hw => by
      simp [discFactor, tubeCut_normSq_eq_zero hw])

theorem isSmoothForm_parallelForm (T : Knot.Tube K) :
    Manifold.IsSmoothForm (𝓡 3) (parallelForm T) :=
  (isSmoothForm_planeAngleForm contDiff_const).pullback
    (contMDiff_tubeExtend T contDiff_parallelFactor periodic_parallelFactor fun s w hw => by
      simp [parallelFactor, tubeCut_normSq_eq_zero hw])

theorem isSmoothForm_tubeNormalForm (T : Knot.Tube K) (a b : ℝ) :
    Manifold.IsSmoothForm (𝓡 3) (tubeNormalForm T a b) := fun y₁ =>
  ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
    (Matrix (Fin 2) (Fin 2) ℂ) (Fin 1)
    ((ContinuousLinearMap.id ℝ ℝ).smulRight turnGenerator)).contDiff.comp_contDiffOn
      (((isSmoothForm_turnForm T).const_smul a).add
        ((isSmoothForm_parallelForm T).const_smul b) y₁)).congr fun _ _ => rfl

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
theorem tubeNormalForm_apply_eq_add (T : Knot.Tube K) (a b : ℝ) (y : Y)
    (v : Fin 1 → TangentSpace (𝓡 3) y) :
    tubeNormalForm T a b y v =
      a • tubeNormalForm T 1 0 y v + b • tubeNormalForm T 0 1 y v := by
  simp only [tubeNormalForm_apply, smul_smul, ← add_smul]
  congr 1
  ring

/-- The two forms on `‖w‖ ≤ 4 / 5`, in the coordinates of the tube. -/
theorem tubeNormalForm_mfderiv (T : Knot.Tube K) (a b : ℝ) {p : ℝ × ℂ} (hp : ‖p.2‖ < 4 / 5)
    (v : ℝ × ℂ) :
    tubeNormalForm T a b (T 0 p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p v] =
      (a * (turnWeight (Complex.normSq p.2) / (2 * Real.pi) * (starRingEnd ℂ p.2 * v.2).im) +
        b * (-v.1 / (2 * Real.pi))) • turnGenerator := by
  have hTc : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T 0) := by
    have h := T.contMDiff 0
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  have hT : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p := (hTc p).mdifferentiableAt (by simp)
  have hev : ∀ᶠ q in 𝓝 p, tubeCut (Complex.normSq q.2) = 1 := by
    filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds hp]
      with q hq using tubeCut_normSq_eq_one (le_of_lt hq)
  -- the chain rule for an extended function
  have key : ∀ (φ φ' : ℝ × ℂ → ℂ) (L : (ℝ × ℂ) →L[ℝ] ℂ), ContDiff ℝ ∞ φ →
      (∀ w, Function.Periodic (fun s => φ (s, w)) (2 * Real.pi)) →
      (∀ s w, 9 / 10 ≤ ‖w‖ → φ (s, w) = 0) → φ =ᶠ[𝓝 p] φ' → HasFDerivAt φ' L p →
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (tubeExtend T φ) (T 0 p)
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p v) = L v := by
    intro φ φ' L hφ hper hsupp hφ' hL
    have h1 := ((contMDiff_tubeExtend T hφ hper hsupp (T 0 p)).mdifferentiableAt (by simp)
      ).hasMFDerivAt.comp p hT.hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) (tubeExtend T φ ∘ T 0) p L := by
      refine (hL.hasMFDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [hφ'] with q hq
      exact (tubeExtend_apply T hper q).trans hq
    exact congrArg (fun L : (ℝ × ℂ) →L[ℝ] ℂ => L v) (h1.mfderiv.symm.trans h2.mfderiv)
  have h1 := key discFactor Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℂ) contDiff_discFactor
    periodic_discFactor (fun s w hw => by simp [discFactor, tubeCut_normSq_eq_zero hw])
    (hev.mono fun q hq => by simp [discFactor, hq]) hasFDerivAt_snd
  have h2 := key parallelFactor (fun q => Complex.exp (-(q.1 * Complex.I)))
    (Complex.exp (-(p.1 * Complex.I)) •
      -((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)).smulRight Complex.I))
    contDiff_parallelFactor periodic_parallelFactor
    (fun s w hw => by simp [parallelFactor, tubeCut_normSq_eq_zero hw])
    (hev.mono fun q hq => by simp [parallelFactor, hq])
    (((Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_fst).mul_const
      Complex.I).neg.cexp.congr_fderiv
      (by ext <;> simp))
  rw [tubeNormalForm_apply]
  congr 2
  · congr 1
    rw [turnForm, Manifold.pullback_apply]
    refine (planeAngleForm_apply _ _ _).trans ?_
    let X : ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (tubeExtend T discFactor) (T 0 p)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p v)
    show _ * (starRingEnd ℂ (tubeExtend T discFactor (T 0 p)) * X).im = _
    rw [show X = v.2 from h1, tubeExtend_apply T periodic_discFactor]
    simp [discFactor, tubeCut_normSq_eq_one hp.le]
  · congr 1
    rw [parallelForm, Manifold.pullback_apply]
    refine (planeAngleForm_apply _ _ _).trans ?_
    let X : ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (tubeExtend T parallelFactor) (T 0 p)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p v)
    show _ * (starRingEnd ℂ (tubeExtend T parallelFactor (T 0 p)) * X).im = _
    rw [show X = Complex.exp (-(p.1 * Complex.I)) * -(v.1 * Complex.I) from h2.trans (by simp; rfl),
      tubeExtend_apply T periodic_parallelFactor]
    have he : starRingEnd ℂ (Complex.exp (-(p.1 * Complex.I))) *
        Complex.exp (-(p.1 * Complex.I)) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      simp
    simp only [parallelFactor, tubeCut_normSq_eq_one hp.le, Complex.ofReal_one, one_mul]
    rw [← mul_assoc, he, one_mul]
    simp
    ring

/-- Where the angles have smooth lifts and `1 / 2 ≤ ‖w‖ < 4 / 5` the form `turnForm` is the
differential of the lift of `u`. -/
theorem turnForm_apply_eq (T : Knot.Tube K) {U : Set Y} (hU : IsOpen U) {l : Y → ℝ × ℝ}
    (hl : ∀ z ∈ U, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ T 0 (-(2 * Real.pi * (l z).2),
      (ρ : ℂ) * Complex.exp (2 * Real.pi * (l z).1 * Complex.I)) = z) {y : Y} (hyU : y ∈ U)
    (hls : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) l y)
    (hy : ∃ s w, T 0 (s, w) = y ∧ 1 / 2 ≤ ‖w‖ ∧ ‖w‖ < 4 / 5) (v : TangentSpace (𝓡 3) y) :
    turnForm T y ![v] = (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) l y v : ℝ × ℝ).1 := by
  obtain ⟨s, w, he, hw1, hw2⟩ := hy
  set W := tubeExtend T discFactor
  have hWs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) W y :=
    (contMDiff_tubeExtend T contDiff_discFactor periodic_discFactor (fun s w hw => by
      simp [discFactor, tubeCut_normSq_eq_zero hw]) y).mdifferentiableAt (by simp)
  have hin : ∀ᶠ z in 𝓝 y, z ∈ U ∧ z ∈ T 0 '' (univ ×ˢ Metric.ball (0 : ℂ) (4 / 5)) := by
    filter_upwards [hU.mem_nhds hyU, (T.isOpenMap 0 _ (isOpen_univ.prod
      Metric.isOpen_ball)).mem_nhds ⟨(s, w), ⟨trivial, mem_ball_zero_iff.2 hw2⟩, he⟩]
      with z h1 h2 using ⟨h1, h2⟩
  -- `W` is the radius times the exponential of the lift
  have hW : ∀ᶠ z in 𝓝 y, ∃ ρ : ℝ, W z = ρ * Complex.exp (2 * Real.pi * (l z).1 * Complex.I) := by
    filter_upwards [hin] with z ⟨hzU, ⟨s', w'⟩, ⟨_, hw'⟩, hz⟩
    obtain ⟨ρ, -, -, hρ⟩ := hl z hzU
    refine ⟨ρ, ?_⟩
    obtain ⟨-, hww, -⟩ := T.injective (hρ.trans hz.symm)
    show tubeExtend T discFactor z = _
    rw [← hz, tubeExtend_apply T periodic_discFactor, hz]
    simp only [discFactor]
    rw [tubeCut_normSq_eq_one (mem_ball_zero_iff.1 hw').le, ← hww, Complex.ofReal_one, one_mul]
  set u₀ := (l y).1
  have he' : HasFDerivAt (fun q : ℝ × ℝ => Complex.exp (-(2 * Real.pi * q.1 * Complex.I)))
      (Complex.exp (-(2 * Real.pi * u₀ * Complex.I)) • -(((2 * Real.pi : ℂ) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))).smulRight Complex.I)) (l y) :=
    (((Complex.ofRealCLM.hasFDerivAt.comp _ hasFDerivAt_fst).const_mul
      (2 * Real.pi : ℂ)).mul_const Complex.I).neg.cexp.congr_fderiv (by ext <;> simp [u₀, mul_comm])
  have hcomp := (Complex.imCLM.hasFDerivAt.hasMFDerivAt).comp y
    (hWs.hasMFDerivAt.mul' (he'.hasMFDerivAt.comp y hls.hasMFDerivAt))
  have hzero : (Complex.imCLM ∘
      (W * ((fun q : ℝ × ℝ => Complex.exp (-(2 * Real.pi * q.1 * Complex.I))) ∘ l))) =ᶠ[𝓝 y]
        fun _ => 0 := by
    filter_upwards [hW] with z ⟨ρ, hz⟩
    simp only [Function.comp_apply, Pi.mul_apply, hz, Complex.imCLM_apply]
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one, Complex.ofReal_im]
  let X : ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) W y v
  let d : ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) l y v : ℝ × ℝ).1
  have h0 := congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℝ => L v)
    (((hasMFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hzero).mfderiv.symm.trans hcomp.mfderiv)
  change (0 : ℝ) = (W y * (Complex.exp (-(2 * Real.pi * u₀ * Complex.I)) *
      -((2 * Real.pi : ℂ) * (d : ℂ) * Complex.I)) +
    X * Complex.exp (-(2 * Real.pi * u₀ * Complex.I))).im at h0
  obtain ⟨ρ, hρ⟩ := hW.self_of_nhds
  set E := Complex.exp (2 * Real.pi * u₀ * Complex.I)
  have hE' : Complex.exp (-(2 * Real.pi * u₀ * Complex.I)) = E⁻¹ := Complex.exp_neg _
  have hEn : ‖E‖ = 1 := by
    rw [show E = Complex.exp (((2 * Real.pi * u₀ : ℝ) : ℂ) * Complex.I) by
      simp only [E]; push_cast; ring_nf, Complex.norm_exp_ofReal_mul_I]
  have hWn : ‖W y‖ = ‖w‖ := by
    show ‖tubeExtend T discFactor y‖ = _
    rw [← he, tubeExtend_apply T periodic_discFactor]
    simp [discFactor, tubeCut_normSq_eq_one hw2.le]
  have hρ2 : Complex.normSq (W y) = ρ ^ 2 := by
    rw [hρ, map_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, hEn]
    ring
  have hρ0 : 1 / 4 ≤ ρ ^ 2 := by
    rw [← hρ2, Complex.normSq_eq_norm_sq, hWn]
    nlinarith
  rw [turnForm, Manifold.pullback_apply]
  refine (planeAngleForm_apply _ _ _).trans ?_
  show turnWeight (Complex.normSq (W y)) / (2 * Real.pi) *
    (starRingEnd ℂ (W y) * X).im = d
  rw [hρ2, turnWeight, Real.smoothTransition.one_of_one_le
    ((one_le_div (by norm_num)).2 (by linarith))]
  have hcE : starRingEnd ℂ E = E⁻¹ := (Complex.inv_eq_conj hEn).symm
  have hE0 : E ≠ 0 := fun h => by simp [h] at hEn
  rw [hρ, hE', show (ρ : ℂ) * E * (E⁻¹ * -((2 * Real.pi : ℂ) * (d : ℂ) * Complex.I)) =
    ((-(2 * Real.pi * d * ρ) : ℝ) : ℂ) * Complex.I by
      rw [← mul_assoc, mul_inv_cancel_right₀ hE0]; push_cast; ring] at h0
  rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im] at h0
  show 1 / ρ ^ 2 / (2 * Real.pi) * (starRingEnd ℂ (W y) * X).im = d
  rw [hρ, map_mul, Complex.conj_ofReal, hcE, mul_assoc, Complex.im_ofReal_mul]
  have hρne : ρ ≠ 0 := fun h => by rw [h] at hρ0; norm_num at hρ0
  rw [show (E⁻¹ * X).im = 2 * Real.pi * d * ρ by rw [mul_comm]; linarith]
  field_simp

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- Where the angles have smooth lifts and `‖w‖ < 4 / 5` the form `parallelForm` is the
differential of the lift of `v`. -/
theorem parallelForm_apply_eq (T : Knot.Tube K) {U : Set Y} (hU : IsOpen U) {l : Y → ℝ × ℝ}
    (hl : ∀ z ∈ U, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ T 0 (-(2 * Real.pi * (l z).2),
      (ρ : ℂ) * Complex.exp (2 * Real.pi * (l z).1 * Complex.I)) = z) {y : Y} (hyU : y ∈ U)
    (hls : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) l y)
    (hy : ∃ s w, T 0 (s, w) = y ∧ ‖w‖ < 4 / 5) (v : TangentSpace (𝓡 3) y) :
    parallelForm T y ![v] = (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) l y v : ℝ × ℝ).2 := by
  obtain ⟨s, w, he, hw⟩ := hy
  set S := tubeExtend T parallelFactor
  have hS : S =ᶠ[𝓝 y] fun z => Complex.exp (2 * Real.pi * (l z).2 * Complex.I) := by
    filter_upwards [hU.mem_nhds hyU, (T.isOpenMap 0 _ (isOpen_univ.prod
      Metric.isOpen_ball)).mem_nhds ⟨(s, w), ⟨trivial, mem_ball_zero_iff.2 hw⟩, he⟩]
      with z hzU ⟨⟨s', w'⟩, ⟨_, hw'⟩, hz⟩
    obtain ⟨ρ, -, -, hρ⟩ := hl z hzU
    obtain ⟨-, hww, k, hk⟩ := T.injective (hρ.trans hz.symm)
    show tubeExtend T parallelFactor z = _
    rw [← hz, tubeExtend_apply T periodic_parallelFactor, hz]
    simp only [parallelFactor]
    rw [tubeCut_normSq_eq_one (mem_ball_zero_iff.1 hw').le, Complex.ofReal_one, one_mul,
      show s' = -(2 * Real.pi * (l z).2) - k * (2 * Real.pi) by linarith,
      show -((((-(2 * Real.pi * (l z).2) - k * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) =
        2 * Real.pi * (l z).2 * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  set v₀ := (l y).2
  have hh : HasFDerivAt (fun q : ℝ × ℝ => Complex.exp (2 * Real.pi * q.2 * Complex.I))
      (Complex.exp (2 * Real.pi * v₀ * Complex.I) • (((2 * Real.pi : ℂ) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))).smulRight Complex.I)) (l y) :=
    (((Complex.ofRealCLM.hasFDerivAt.comp _ hasFDerivAt_snd).const_mul
      (2 * Real.pi : ℂ)).mul_const Complex.I).cexp.congr_fderiv (by ext <;> simp [v₀, mul_comm])
  have hd := congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℂ => L v)
    ((hh.hasMFDerivAt.comp y hls.hasMFDerivAt).congr_of_eventuallyEq hS).mfderiv
  set d : ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) l y v : ℝ × ℝ).2
  change (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) S y v : ℂ) =
    Complex.exp (2 * Real.pi * v₀ * Complex.I) * ((2 * Real.pi : ℂ) * (d : ℂ) * Complex.I) at hd
  rw [parallelForm, Manifold.pullback_apply]
  refine (planeAngleForm_apply _ _ _).trans ?_
  let X : ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) S y v
  change X = _ at hd
  show (1 : ℝ) / (2 * Real.pi) * (starRingEnd ℂ (S y) * X).im = _
  rw [hd, hS.eq_of_nhds, ← mul_assoc, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal, map_ofNat, v₀]
  field_simp

end

end Gauge
