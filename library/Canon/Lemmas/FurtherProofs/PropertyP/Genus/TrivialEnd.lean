/-
Flat connections on the ends of products with a torus on which they are trivial.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.GaugeGerm
import Canon.Lemmas.FurtherProofs.PropertyP.Count.ClassFarOut
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Volume
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnedDeformation
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.EndFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.FlatTori
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.Marginal

/-!
# Trivial ends of products with a torus

On an end of the product of a torus and a surface a flat connection has a sign, the change of its
parallel frames along the end.  If the connection tends to the trivial connection, then the sign is
positive.

## Main result

* `FurtherProofs.PropertyP.SurfaceEnd.IsEndFrame.sign_eq_one`
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- A lower bound of the integrals over the lines of a cube bounds the integral over the cube. -/
theorem one_le_setLIntegral_cube {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ≥0∞}
    (hf : Measurable f) (i : ι) (h : ∀ x, 1 ≤ ∫⁻ θ in Ico 0 1, f (Function.update x i θ)) :
    1 ≤ ∫⁻ x in univ.pi fun _ => Ico 0 1, f x := by
  have h1 := lmarginal_le_of_subset (μ := fun _ : ι => volume.restrict (Ico (0 : ℝ) 1))
    (Finset.subset_univ {i}) measurable_const hf (f := fun _ => 1) fun x => by
      rw [lmarginal_singleton, lmarginal_singleton]
      simpa using h x
  have h2 := h1 0
  rw [lmarginal_univ, lmarginal_univ] at h2
  rw [volume_pi, Measure.restrict_pi_pi]
  simpa [Measure.pi_univ] using h2

namespace SurfaceEnd

variable {P : Type} [TopologicalSpace P] [ChartedSpace ℂ P]
  {v : Fin 2 → (p : P) → TangentSpace 𝓘(ℝ, ℂ) p} [IsManifold 𝓘(ℝ, ℂ) ∞ P] [T2Space P]
  [SigmaCompactSpace P] {E : SurfaceEnd v} {n : Fin 2 → ℤ}
  {hv : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ v univ} {A : Fin 4 → torusPiece n hv → ℍ[ℝ]} {σ : ℤˣ}
  {a : ℝ × (Fin 3 → ℝ) → ℍ[ℝ]} {u : torusPiece n hv → ℍ[ℝ]}

/-- The field around the end. -/
theorem mfderiv_logEnd_single (y : ℝ × (Fin 3 → ℝ)) :
    mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) (𝓡 4) (E.logEnd n hv) y ((0, Pi.single 2 1) : ℝ × (Fin 3 → ℝ)) =
      ∑ j, (E.torusEnd n hv).turn y.2 3 j • (torusPiece n hv).frame j (E.logEnd n hv y) := by
  have h0 : (0 : ℝ) < Real.exp y.1 := Real.exp_pos _
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ))
      (fun y : ℝ × (Fin 3 → ℝ) => (Real.exp y.1, y.2)) y _ :=
    ((hasFDerivAt_fst.exp (x := y)).prodMk hasFDerivAt_snd).hasMFDerivAt
  have h2 := (((E.torusEnd n hv).contMDiffOn_toFun.contMDiffAt (x := (Real.exp y.1, y.2))
    ((isOpen_lt continuous_const continuous_fst).mem_nhds h0)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp y h1
  refine (DFunLike.congr_fun h2.mfderiv _).trans (Eq.trans ?_
    (((E.torusEnd n hv).mfderiv_toFun _ y.2 3 h0).trans (one_smul ℝ _)))
  exact congrArg (mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) (𝓡 4) (E.torusEnd n hv).toFun
    (Real.exp y.1, y.2)) (Prod.ext (show Real.exp y.1 • (0 : ℝ) = 0 from smul_zero _) rfl)

/-- **The change around the end** of the quotient of a transformation and a parallel frame. -/
theorem IsEndFrame.norm_fderiv_le (h : E.IsEndFrame A σ a) {y : ℝ × (Fin 3 → ℝ)}
    (hu : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ u (E.logEnd n hv y)) (hu1 : ‖u (E.logEnd n hv y)‖ = 1) :
    ‖fderiv ℝ (fun y => (a y)⁻¹ * u (E.logEnd n hv y)) y (0, Pi.single 2 1)‖ ≤
      ‖toForm (gaugeTransform (torusPiece n hv).frame u A) (E.logEnd n hv y)‖ := by
  set w : ℝ × (Fin 3 → ℝ) := (0, Pi.single 2 1)
  have he := (torusPiece n hv).isLocalFrameOn
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) (𝓡 4) (E.logEnd n hv) y :=
    ((E.isOddMap_logEnd n hv).contMDiff y).mdifferentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (u ∘ E.logEnd n hv) y :=
    ((hu.mdifferentiableAt (by simp)).comp y h1).differentiableAt
  have ha : DifferentiableAt ℝ a y :=
    (contDiffOn_univ.1 h.isFrameAlong.contDiffOn).differentiable (by simp) y
  have ha1 : ‖a y‖ = 1 := h.isFrameAlong.norm_eq_one y (mem_univ _)
  have ha0 : a y ≠ 0 := norm_ne_zero_iff.1 (ha1.symm ▸ one_ne_zero)
  have hu0 : u (E.logEnd n hv y) ≠ 0 := norm_ne_zero_iff.1 (hu1.symm ▸ one_ne_zero)
  have h3 := DFunLike.congr_fun (formPullback_gaugeTransform (he := he) (A := A) h1
    (hu.mdifferentiableAt (by simp))) w
  have h4 : fderiv ℝ (fun y => (a y)⁻¹ * u (E.logEnd n hv y)) y w =
      (a y)⁻¹ * u (E.logEnd n hv y) *
        formPullback he (E.logEnd n hv) (gaugeTransform (torusPiece n hv).frame u A) y w := by
    have h5 : fderiv ℝ a y w = -(formPullback he (E.logEnd n hv) A y w * a y) :=
      h.isFrameAlong.fderiv_eq y w (mem_univ _)
    rw [h3, Local.gaugeForm_apply]
    refine (Gauge.RadialGauge.fderiv_mul_apply (a := fun y => (a y)⁻¹) (ha.inv ha0) h2 w).trans ?_
    rw [fderiv_inv_apply ha ha0, h5]
    simp only [Function.comp_apply, mul_add, mul_assoc, mul_inv_cancel_left₀ hu0]
    simp [ha0, mul_assoc, add_comm]
  rw [h4, norm_mul, norm_mul, norm_inv, ha1, hu1, inv_one, one_mul, one_mul,
    formPullback_apply_of_mfderiv_eq (mfderiv_logEnd_single y)]
  have h5 := (E.torusEnd n hv).turn_mem y.2
  exact (PiLp.norm_apply_le (formTurn ((E.torusEnd n hv).turn y.2) (toForm _ _)) 3).trans_eq
    (norm_formTurn (Matrix.mem_specialOrthogonalGroup_iff.1 h5).1 _)

/-- If the sign is negative, then the integrals around the end are large. -/
theorem IsEndFrame.one_le_setLIntegral (h : E.IsEndFrame A (-1) a) {r : ℝ}
    (hu : ∀ x, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ u (E.logEnd n hv (r, x)) ∧
      ‖u (E.logEnd n hv (r, x))‖ = 1) (x : Fin 3 → ℝ) :
    1 ≤ ∫⁻ θ in Ico 0 1, ‖toForm (gaugeTransform (torusPiece n hv).frame u A)
      (E.logEnd n hv (r, Function.update x 2 θ))‖ₑ ^ 2 := by
  let p (θ : ℝ) : ℝ × (Fin 3 → ℝ) := (r, Function.update x 2 θ)
  let c (y : ℝ × (Fin 3 → ℝ)) : ℍ[ℝ] := (a y)⁻¹ * u (E.logEnd n hv y)
  have hp (θ : ℝ) : HasDerivAt p (0, Pi.single 2 1) θ :=
    (hasDerivAt_const θ r).prodMk (hasDerivAt_update x 2 θ)
  have hpc : ContDiff ℝ ∞ p := contDiff_const.prodMk (contDiff_update ∞ x 2)
  have ha : ContDiff ℝ ∞ fun y => (a y)⁻¹ := by
    have h1 : (fun y => (a y)⁻¹) = conjugation ∘ a := funext fun y =>
      (star_eq_inv_of_norm (h.isFrameAlong.norm_eq_one y (mem_univ _))).symm
    rw [h1]
    exact conjugation.contDiff.comp (contDiffOn_univ.1 h.isFrameAlong.contDiffOn)
  have hc (θ : ℝ) : ContDiffAt ℝ ∞ c (p θ) := ha.contDiffAt.mul
    ((hu _).1.comp (p θ) ((E.isOddMap_logEnd n hv).contMDiff _)).contDiffAt
  have h1 : ContDiff ℝ ∞ (c ∘ p) :=
    contDiff_iff_contDiffAt.2 fun θ => (hc θ).comp θ hpc.contDiffAt
  have h2 (θ : ℝ) : deriv (c ∘ p) θ = fderiv ℝ c (p θ) (0, Pi.single 2 1) :=
    (((hc θ).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ (hp θ)).deriv
  have h3 : p 1 = p 0 + (0, Pi.single 2 1) := Prod.ext (add_zero r).symm (funext fun i => by
    fin_cases i <;> simp [p])
  have h4 : (c ∘ p) 1 = -(c ∘ p) 0 := by
    have h4 : a (p 0 + (0, Pi.single 2 1)) = -a (p 0) := by
      have h4 := (h.isSignedTurn r).add_single (p 0).2
      rw [Units.val_neg, Units.val_one, neg_one_smul] at h4
      have h5 : p 0 + (0, Pi.single 2 1) = (r, (p 0).2 + Pi.single 2 1) :=
        Prod.ext (add_zero r) rfl
      rw [h5, h4]
    show (a (p 1))⁻¹ * u (E.logEnd n hv (p 1)) = -((a (p 0))⁻¹ * u (E.logEnd n hv (p 0)))
    rw [h3, logEnd_add_single, h4, inv_neg, neg_mul]
  have h5 : ‖(c ∘ p) 0‖ = 1 := by
    show ‖(a (p 0))⁻¹ * u (E.logEnd n hv (p 0))‖ = 1
    rw [norm_mul, norm_inv, (hu _).2, h.isFrameAlong.norm_eq_one _ (mem_univ _), inv_one, one_mul]
  have h6 := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc
    (h1.of_le (by simp)).contDiffOn (zero_le_one' ℝ)
  have h7 : ‖(c ∘ p) 1 - (c ∘ p) 0‖ₑ = 1 + 1 := by
    rw [h4, ← ofReal_norm, ← neg_add', norm_neg, ← two_smul ℝ, norm_smul, h5]
    norm_num
  rw [h7, restrict_Ico_eq_restrict_Icc.symm] at h6
  have h8 := h6.trans (lintegral_mono fun θ => ?_ : _ ≤ ∫⁻ θ in Ico 0 1, (1 + ‖toForm
    (gaugeTransform (torusPiece n hv).frame u A) (E.logEnd n hv (p θ))‖ₑ ^ 2))
  · rw [lintegral_add_left measurable_const] at h8
    simpa using h8
  · refine ((h2 θ ▸ enorm_le_iff_norm_le.2 (h.norm_fderiv_le (hu _).1 (hu _).2)).trans ?_ :
      ‖deriv (c ∘ p) θ‖ₑ ≤ _)
    rcases le_total ‖toForm (gaugeTransform (torusPiece n hv).frame u A) (E.logEnd n hv (p θ))‖ₑ 1
      with h9 | h9
    · exact h9.trans le_self_add
    · exact (le_self_pow₀ h9 two_ne_zero).trans le_add_self

/-- **The sign of a trivial end** is positive. -/
theorem IsEndFrame.sign_eq_one [MeasurableSpace (torusPiece n hv)] [BorelSpace (torusPiece n hv)]
    (h : E.IsEndFrame A σ a) (hA : IsConnection (𝓡 4) pairTwist A) {τ : torusPiece n hv → ℝ}
    (hτ : Continuous τ) (hE : ∀ t x, 0 < t → τ ((E.torusEnd n hv).toFun (t, x)) = t)
    (hA' : HasTrivialEnds (torusPiece n hv).frame pairTwist τ A) : σ = 1 := by
  by_contra hσ
  obtain rfl : σ = -1 := (Int.units_eq_one_or σ).resolve_left hσ
  obtain ⟨u, R, hu, hL, -⟩ := hA'
  have he := (torusPiece n hv).isLocalFrameOn
  set C := toForm (gaugeTransform (torusPiece n hv).frame u A) with hC
  have hCc (x) (hx : R < τ x) : ContinuousAt C x := by
    have h1 := (isOpen_lt continuous_const hτ).mem_nhds hx
    refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i =>
      (contMDiffAt_gaugeTransform he ((hA i).1 x) ?_).continuousAt)
    filter_upwards [h1] with y hy using ⟨(hu y hy).1, (hu y hy).2.1⟩
  set T := max R 0 with hT
  have hm : MeasurableSet {x | T < τ x} := (isOpen_lt continuous_const hτ).measurableSet
  have h1 : Integrable ({x | T < τ x}.indicator fun x => ‖C x‖ ^ 2)
      (frameVolume (torusPiece n hv).frame) :=
    (integrable_indicator_iff hm).2 (IntegrableOn.mono_set
      ((memLp_two_iff_integrable_sq_norm hL.1).1 hL) fun x hx => (le_max_left R 0).trans_lt hx)
  have h2 : IntegrableOn (fun p => ‖C ((E.torusEnd n hv).toFun p)‖ ^ 2)
      (Ioi T ×ˢ univ.pi fun _ => Ico 0 1) := by
    refine ((((E.torusEnd n hv).integrableOn_region_iff he h1.1.restrict).1
      h1.integrableOn).mono_set (prod_mono (Ioi_subset_Ioi (le_max_right R 0))
        subset_rfl)).congr_fun (fun p hp => indicator_of_mem ?_ _)
          (measurableSet_Ioi.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ico))
    exact hp.1.trans_eq (hE p.1 p.2 ((le_max_right R 0).trans_lt hp.1)).symm
  have h3 := h2.hasFiniteIntegral
  rw [HasFiniteIntegral, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact h2.1.enorm)] at h3
  refine h3.not_ge ((Real.volume_Ioi (a := T)).symm.trans_le ?_)
  rw [← setLIntegral_one]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := (le_max_right R 0).trans_lt ht
  have h4 (x : Fin 3 → ℝ) : E.logEnd n hv (Real.log t, x) = (E.torusEnd n hv).toFun (t, x) := by
    rw [logEnd, Real.exp_log ht0]
  have h5 (x : Fin 3 → ℝ) : R < τ (E.logEnd n hv (Real.log t, x)) := by
    rw [h4, hE t x ht0]
    exact (le_max_left R 0).trans_lt ht
  have h6 : Continuous fun x => C (E.logEnd n hv (Real.log t, x)) :=
    continuous_iff_continuousAt.2 fun x => (hCc _ (h5 x)).comp (f := fun x => E.logEnd n hv (_, x))
      ((E.isOddMap_logEnd n hv).contMDiff.continuous.comp (Continuous.prodMk_right _)).continuousAt
  refine (one_le_setLIntegral_cube (h6.enorm.measurable.pow_const 2) 2 (h.one_le_setLIntegral
    fun x => ⟨(hu _ (h5 x)).1, (hu _ (h5 x)).2.1⟩)).trans_eq (lintegral_congr fun x => ?_)
  rw [h4, enorm_pow, enorm_norm]

end SurfaceEnd

end FurtherProofs.PropertyP
