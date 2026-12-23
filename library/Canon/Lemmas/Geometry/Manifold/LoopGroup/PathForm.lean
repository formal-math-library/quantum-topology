/-
The two-form on connections as a function of a continuous parallel transport.
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.LoopVariation
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The two-form of a continuous transport

On continuous paths in a C⋆-algebra, with `α^h = h α h⁻¹`, the form
`½ ∫ ((∫₀ᵗ α^h, β^h) - (∫₀ᵗ β^h, α^h))` is bilinear in `(α, β)` and depends smoothly on the path
`h` in the uniform norm.  For the transport `h` of a continuous connection it is the two-form on
connections.

## Main definitions

* `LoopGauge.pathPrimitive`: the primitive of a path that vanishes at zero.
* `LoopGauge.pathForm`: the form.

## Main results

* `LoopGauge.contDiff_pathForm`: smooth dependence on the path.
* `LoopGauge.loopTwoForm_eq_pathForm`: its values on variations.
-/

open Set MeasureTheory QuasiHamiltonian
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace LoopGauge

section Primitive

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The primitive of a continuous path, as a linear map. -/
def pathPrimitiveLin [CompleteSpace V] : C(Icc (0 : ℝ) 1, V) →ₗ[ℝ] C(Icc (0 : ℝ) 1, V) where
  toFun f := ⟨fun t => ∫ u in (0 : ℝ)..t, IccExtend zero_le_one f u,
    (intervalIntegral.continuous_primitive
      (fun _ _ => (f.continuous.Icc_extend').intervalIntegrable _ _) 0).comp continuous_subtype_val⟩
  map_add' f g := ContinuousMap.ext fun t => by
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
    rw [← intervalIntegral.integral_add (f.continuous.Icc_extend'.intervalIntegrable _ _)
      (g.continuous.Icc_extend'.intervalIntegrable _ _)]
    rfl
  map_smul' c f := ContinuousMap.ext fun t => by
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply]
    rw [← intervalIntegral.integral_smul]
    rfl

/-- **The primitive** of a continuous path that vanishes at zero. -/
def pathPrimitive [CompleteSpace V] : C(Icc (0 : ℝ) 1, V) →L[ℝ] C(Icc (0 : ℝ) 1, V) :=
  pathPrimitiveLin.mkContinuous 1 fun f => by
    rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
    intro t
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖f‖)
      fun u _ => f.norm_coe_le_norm _).trans ?_
    rw [sub_zero, abs_of_nonneg t.2.1]
    exact mul_le_of_le_one_right (norm_nonneg f) t.2.2

/-- The values of the primitive. -/
theorem pathPrimitive_apply [CompleteSpace V] (f : C(Icc (0 : ℝ) 1, V)) (t : Icc (0 : ℝ) 1) :
    pathPrimitive f t = ∫ u in (0 : ℝ)..t, IccExtend zero_le_one f u := rfl

end Primitive

variable {A : Type*} [CStarAlgebra A]

/-- The pairing of two continuous paths. -/
def pathPairing (B : A →L[ℝ] A →L[ℝ] ℝ) :
    C(Icc (0 : ℝ) 1, A) →L[ℝ] C(Icc (0 : ℝ) 1, A) →L[ℝ] ℝ :=
  have cB : ∀ f g : C(Icc (0 : ℝ) 1, A), IntervalIntegrable
      (fun u => B (IccExtend zero_le_one f u) (IccExtend zero_le_one g u)) volume 0 1 := fun f g =>
    ((B.continuous.comp f.continuous.Icc_extend').clm_apply
      g.continuous.Icc_extend').intervalIntegrable _ _
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ
    (fun f g => ∫ u in (0 : ℝ)..1, B (IccExtend zero_le_one f u) (IccExtend zero_le_one g u))
    (fun f g k => by
      rw [← intervalIntegral.integral_add (cB f k) (cB g k)]
      exact intervalIntegral.integral_congr fun u _ => by simp [IccExtend])
    (fun c f k => by
      rw [← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun u _ => by simp [IccExtend])
    (fun f g k => by
      rw [← intervalIntegral.integral_add (cB f g) (cB f k)]
      exact intervalIntegral.integral_congr fun u _ => by simp [IccExtend])
    (fun c f k => by
      rw [← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun u _ => by simp [IccExtend])) ‖B‖ fun f g => by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖B‖ * ‖f‖ * ‖g‖)
      fun u _ => (B.le_opNorm₂ _ _).trans ?_).trans (by simp)
    gcongr <;> exact ContinuousMap.norm_coe_le_norm _ _

/-- The values of the pairing. -/
theorem pathPairing_apply (B : A →L[ℝ] A →L[ℝ] ℝ) (f g : C(Icc (0 : ℝ) 1, A)) :
    pathPairing B f g =
      ∫ u in (0 : ℝ)..1, B (IccExtend zero_le_one f u) (IccExtend zero_le_one g u) := rfl

/-- Conjugation by a path. -/
def pathConj (h : C(Icc (0 : ℝ) 1, A)) : C(Icc (0 : ℝ) 1, A) →L[ℝ] C(Icc (0 : ℝ) 1, A) :=
  (ContinuousLinearMap.mul ℝ C(Icc (0 : ℝ) 1, A) h).comp
    ((ContinuousLinearMap.mul ℝ C(Icc (0 : ℝ) 1, A)).flip (star h))

/-- The values of the conjugation. -/
@[simp] theorem pathConj_apply (h f : C(Icc (0 : ℝ) 1, A)) (t : Icc (0 : ℝ) 1) :
    pathConj h f t = h t * f t * star (h t) := by
  simp [pathConj, mul_assoc]

/-- The conjugation depends smoothly on the path. -/
theorem contDiff_pathConj : ContDiff ℝ ∞ (pathConj (A := A)) :=
  (ContinuousLinearMap.mul ℝ C(Icc (0 : ℝ) 1, A)).contDiff.clm_comp
    ((ContinuousLinearMap.mul ℝ C(Icc (0 : ℝ) 1, A)).flip.contDiff.comp
      (starL' ℝ : C(Icc (0 : ℝ) 1, A) ≃L[ℝ] C(Icc (0 : ℝ) 1, A)).contDiff)

/-- The first half of the form. -/
def pathHalf (B : A →L[ℝ] A →L[ℝ] ℝ) (h : C(Icc (0 : ℝ) 1, A)) :
    C(Icc (0 : ℝ) 1, A) →L[ℝ] C(Icc (0 : ℝ) 1, A) →L[ℝ] ℝ :=
  (((pathPairing B).comp (pathPrimitive.comp (pathConj h))).flip.comp (pathConj h)).flip

/-- **The two-form of a transport.** -/
def pathForm (B : A →L[ℝ] A →L[ℝ] ℝ) (h : C(Icc (0 : ℝ) 1, A)) :
    C(Icc (0 : ℝ) 1, A) →L[ℝ] C(Icc (0 : ℝ) 1, A) →L[ℝ] ℝ :=
  (2⁻¹ : ℝ) • (pathHalf B h - (pathHalf B h).flip)

/-- The values of the form. -/
theorem pathForm_apply (B : A →L[ℝ] A →L[ℝ] ℝ) (h α β : C(Icc (0 : ℝ) 1, A)) :
    pathForm B h α β = 2⁻¹ * (pathPairing B (pathPrimitive (pathConj h α)) (pathConj h β) -
      pathPairing B (pathPrimitive (pathConj h β)) (pathConj h α)) := rfl

/-- The form is alternating. -/
theorem pathForm_swap (B : A →L[ℝ] A →L[ℝ] ℝ) (h α β : C(Icc (0 : ℝ) 1, A)) :
    pathForm B h β α = -pathForm B h α β := by
  rw [pathForm_apply, pathForm_apply]
  ring

/-- The form depends smoothly on the path. -/
theorem contDiff_pathForm (B : A →L[ℝ] A →L[ℝ] ℝ) : ContDiff ℝ ∞ (pathForm B) := by
  have hflip : ∀ {f : C(Icc (0 : ℝ) 1, A) →
      C(Icc (0 : ℝ) 1, A) →L[ℝ] C(Icc (0 : ℝ) 1, A) →L[ℝ] ℝ}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun h => (f h).flip := fun hf =>
    ContDiff.comp (g := fun L : C(Icc (0 : ℝ) 1, A) →L[ℝ] C(Icc (0 : ℝ) 1, A) →L[ℝ] ℝ => L.flip)
      (ContinuousLinearMap.flipₗᵢ ℝ C(Icc (0 : ℝ) 1, A) C(Icc (0 : ℝ) 1, A) ℝ
        ).toContinuousLinearEquiv.contDiff hf
  have h₁ : ContDiff ℝ ∞ (pathHalf B) :=
    hflip ((hflip (contDiff_const.clm_comp (contDiff_const.clm_comp contDiff_pathConj))).clm_comp
      contDiff_pathConj)
  exact ((h₁.sub (hflip h₁)).const_smul (2⁻¹ : ℝ))

variable {a h α β x y : ℝ → A}

/-- A variation, carried to the start by a unitary solution of `h' = h a`, is the primitive of the
carried direction. -/
theorem conj_variation_eq_integral (ha : ∀ t, star (a t) = -a t)
    (hh : ∀ t, HasDerivAt h (h t * a t) t) (hα : Continuous α)
    (hx : IsVariation (commutatorMap A) a α x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    h t * x t * star (h t) = ∫ u in (0 : ℝ)..t, h u * α u * star (h u) := by
  have hc : Continuous h := continuous_iff_continuousAt.2 fun t => (hh t).continuousAt
  have hg : Continuous fun u => h u * α u * star (h u) := (hc.mul hα).mul hc.star
  have hd : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun r => h r * x r * star (h r)) (h u * α u * star (h u)) u := fun u hu' => by
    refine (((hh u).mul (hx.hasDerivAt u hu')).mul (hh u).star).congr_deriv ?_
    simp only [commutatorMap, Pi.mul_apply, _root_.sub_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', star_mul, ha, mul_sub, sub_mul, add_mul, mul_neg, neg_mul,
      mul_assoc]
    abel
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (((hc.continuousOn.mul hx.continuousOn).mul hc.star.continuousOn).mono
      (Icc_subset_Icc le_rfl ht.2))
    (fun u hu' => hd u ⟨hu'.1, hu'.2.trans_le ht.2⟩) (hg.intervalIntegrable _ _)]
  simp [hx.apply_zero]

/-- **The two-form on connections** is the form of the transport. -/
theorem loopTwoForm_eq_pathForm {B : A →L[ℝ] A →L[ℝ] ℝ} (ha : ∀ t, star (a t) = -a t)
    (hh : ∀ t, HasDerivAt h (h t * a t) t) (hα : Continuous α)
    (hβ : Continuous β)
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c d, B (h t * c * star (h t)) (h t * d * star (h t)) = B c d)
    (hx : IsVariation (commutatorMap A) a α x) (hy : IsVariation (commutatorMap A) a β y)
    {hp αp βp : C(Icc (0 : ℝ) 1, A)} (ehp : ∀ t, hp t = h t) (eα : ∀ t, αp t = α t)
    (eβ : ∀ t, βp t = β t) :
    loopTwoForm B x α y β = pathForm B hp αp βp := by
  have hc : Continuous h := continuous_iff_continuousAt.2 fun t => (hh t).continuousAt
  have hext : ∀ (f : C(Icc (0 : ℝ) 1, A)) (g : ℝ → A), (∀ t, f t = g t) →
      ∀ u ∈ Icc (0 : ℝ) 1, IccExtend zero_le_one (pathConj hp f) u = h u * g u * star (h u) :=
    fun f g e u hu' => by rw [IccExtend_of_mem _ _ hu', pathConj_apply, ehp, e]
  have hprim : ∀ (f : C(Icc (0 : ℝ) 1, A)) (g z : ℝ → A), (∀ t, f t = g t) → Continuous g →
      IsVariation (commutatorMap A) a g z → ∀ u ∈ Icc (0 : ℝ) 1,
        IccExtend zero_le_one (pathPrimitive (pathConj hp f)) u = h u * z u * star (h u) :=
    fun f g z e hg hz u hu' => by
      rw [IccExtend_of_mem _ _ hu', pathPrimitive_apply,
        conj_variation_eq_integral ha hh hg hz hu']
      refine intervalIntegral.integral_congr fun v hv => hext f g e v ?_
      rw [uIcc_of_le hu'.1] at hv
      exact ⟨hv.1, hv.2.trans hu'.2⟩
  rw [pathForm_apply, pathPairing_apply, pathPairing_apply, loopTwoForm]
  refine congrArg (2⁻¹ * ·) ?_
  have cB : ∀ f g : C(Icc (0 : ℝ) 1, A), IntervalIntegrable
      (fun u => B (IccExtend zero_le_one f u) (IccExtend zero_le_one g u)) volume 0 1 := fun f g =>
    ((B.continuous.comp f.continuous.Icc_extend').clm_apply
      g.continuous.Icc_extend').intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub (cB _ _) (cB _ _)]
  refine intervalIntegral.integral_congr fun u hu' => ?_
  rw [uIcc_of_le zero_le_one] at hu'
  simp only [hprim αp α x eα hα hx u hu', hprim βp β y eβ hβ hy u hu', hext αp α eα u hu',
    hext βp β eβ u hu', hB u hu']

end LoopGauge
