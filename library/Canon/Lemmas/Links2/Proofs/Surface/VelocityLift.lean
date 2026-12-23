/-
The lift of a curve by its velocity and the official tangent lift.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Links2.Proofs.Surface.SimpleClosedCurve
import Canon.Lemmas.Links2.Proofs.Topology.LoopRepresents
import Canon.Manifold.PuncturedTangentBundle
import Canon.Other.Proofs.Skein.SpinStructure

/-!
# The velocity lift of a curve

`Canon.SimpleClosedCurve.velocityLift` lifts a curve of period one to the nonzero tangent vectors by
its velocity.  The official `Manifold.PuncturedTangentBundle.tangentLift` does so for a curve on the
unit circle, run through at unit speed.  On the same curve the first lift is `2π` times the second.

## Main results

* `Published2.Links.Surface.tangentLift_exp`: the two lifts of a curve.
* `Published2.Links.Surface.loopRepresents_velocityLift_iff`: they represent the same classes of the
  fundamental group of the nonzero tangent vectors.
-/

open scoped Manifold ContDiff Real Topology
open Manifold

noncomputable section

namespace Published2.Links.Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F]

omit [IsManifold I ∞ F] in
/-- The curve on the circle, read on the line. -/
theorem onCircle_circleExp (γ : Canon.SimpleClosedCurve I F) :
    (fun t : ℝ => onCircle γ (Circle.exp t)) = fun t => γ (t / (2 * π)) := funext fun t => by
  rw [← onCircle_exp γ, mul_div_cancel₀ t (by positivity)]

omit [IsManifold I ∞ F] in
/-- The derivative of a curve run with period `2π`. -/
theorem mfderiv_div (γ : Canon.SimpleClosedCurve I F) (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) I (fun t => γ (t / (2 * π))) t : ℝ →L[ℝ] E) (1 : ℝ) =
      (2 * π)⁻¹ • γ.velocity (t / (2 * π)) := by
  have h1 : HasDerivAt (fun t : ℝ => t / (2 * π)) (2 * π)⁻¹ t := by
    simpa using (hasDerivAt_id t).div_const (2 * π)
  let D : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I γ.toFun (t / (2 * π))
  have h2 := ((γ.contMDiff_toFun.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    h1.hasFDerivAt.hasMFDerivAt).mfderiv
  refine (DFunLike.congr_fun h2 (1 : ℝ)).trans ?_
  show D ((1 : ℝ) • (2 * π)⁻¹) = (2 * π)⁻¹ • D 1
  rw [← map_smul, smul_eq_mul, smul_eq_mul, one_mul, mul_one]

omit [IsManifold I ∞ F] in
/-- The curve on the circle is smooth in the sense asked by the official tangent lift. -/
theorem contMDiff_onCircle_exp (γ : Canon.SimpleClosedCurve I F) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => onCircle γ (Circle.exp t) := by
  rw [onCircle_circleExp]
  exact γ.contMDiff_toFun.comp (contDiff_id.div_const (2 * π)).contMDiff

omit [IsManifold I ∞ F] in
/-- The curve on the circle is regular. -/
theorem mfderiv_onCircle_exp_ne_zero (γ : Canon.SimpleClosedCurve I F) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => onCircle γ (Circle.exp t)) t ≠ 0 := by
  rw [onCircle_circleExp]
  intro h
  have h1 := (mfderiv_div γ t).symm.trans (DFunLike.congr_fun h (1 : ℝ))
  exact γ.immersion _ ((smul_eq_zero.1 h1).resolve_left (by positivity))

/-- The official tangent lift of a curve. -/
def tangentLift (γ : Canon.SimpleClosedCurve I F) : C(Circle, PuncturedTangentBundle I F) :=
  PuncturedTangentBundle.tangentLift (onCircle γ) (contMDiff_onCircle_exp γ)
    (mfderiv_onCircle_exp_ne_zero γ)

/-- **The two lifts of a curve.**  At the angle `2πt` the official tangent lift of a curve on the
circle is the velocity lift at the time `t`, divided by `2π`. -/
theorem tangentLift_exp (γ : Canon.SimpleClosedCurve I F) (t : ℝ) :
    (tangentLift γ (Circle.exp (2 * π * t))).1 =
      ⟨γ t, (2 * π)⁻¹ • (γ.velocityLift t).1.2⟩ := by
  refine (circleVelocity_exp_eq_tangentMap (onCircle γ)
    ((contMDiff_onCircle_exp γ).of_le (by simp)) _).trans ?_
  rw [onCircle_circleExp]
  have h : ∀ s, s = t → (⟨γ s, (2 * π)⁻¹ • γ.velocity s⟩ : TangentBundle I F) =
      ⟨γ t, (2 * π)⁻¹ • γ.velocity t⟩ := by
    rintro s rfl
    rfl
  exact (congrArg (Bundle.TotalSpace.mk _) (mfderiv_div γ (2 * π * t))).trans
    (h _ (mul_div_cancel_left₀ t (by positivity)))

/-- Stretching tangent vectors is continuous. -/
theorem continuous_smul_tangent :
    Continuous fun p : ℝ × TangentBundle I F => (⟨p.2.1, p.1 • p.2.2⟩ : TangentBundle I F) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  refine (FiberBundle.continuousAt_totalSpace _ _).2 ⟨?_, ?_⟩
  · exact ((FiberBundle.continuous_proj E (TangentSpace I : F → Type _)).comp
      continuous_snd).continuousAt
  · set e := trivializationAt E (TangentSpace I : F → Type _) p.2.1
    have h := (continuousAt_fst (p := p)).smul
      ((FiberBundle.continuousAt_totalSpace _ _).1 (continuousAt_snd (p := p))).2
    refine h.congr ?_
    have hb : ∀ᶠ q in 𝓝 p, q.2.1 ∈ e.baseSet :=
      ((FiberBundle.continuous_proj E (TangentSpace I : F → Type _)).comp
        continuous_snd).continuousAt.eventually
          (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' p.2.1))
    filter_upwards [hb] with q hq
    exact ((e.linear ℝ hq).map_smul q.1 q.2.2).symm

/-- The velocity lift and the official tangent lift of a curve represent the same classes of the
fundamental group of the nonzero tangent vectors. -/
theorem loopRepresents_velocityLift_iff (γ : Canon.SimpleClosedCurve I F)
    {v₀ : PuncturedTangentBundle I F} {g : FundamentalGroup (PuncturedTangentBundle I F) v₀} :
    Canon.LoopRepresents γ.velocityLift g ↔ FundamentalGroup.RepresentsLoop g (tangentLift γ) := by
  have hpos : ∀ s : unitInterval, 0 < 1 + (s : ℝ) * (2 * π - 1) := fun s => by
    nlinarith [s.2.1, s.2.2, Real.two_le_pi]
  -- stretch the tangent lift from length one to length `2π`
  let H : C(unitInterval × Circle, PuncturedTangentBundle I F) :=
    ⟨fun p => ⟨⟨(tangentLift γ p.2).1.1, (1 + (p.1 : ℝ) * (2 * π - 1)) • (tangentLift γ p.2).1.2⟩,
      smul_ne_zero (hpos p.1).ne' (tangentLift γ p.2).2⟩,
      (continuous_smul_tangent.comp ((continuous_const.add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).prodMk
          (continuous_subtype_val.comp
            ((tangentLift γ).continuous.comp continuous_snd)))).subtype_mk _⟩
  let c : C(Circle, PuncturedTangentBundle I F) := H.comp ⟨fun z => (1, z), by fun_prop⟩
  have h0 : ∀ z, H (0, z) = tangentLift γ z := fun z => Subtype.ext <| by
    show (⟨_, (1 + ((0 : unitInterval) : ℝ) * (2 * π - 1)) • (tangentLift γ z).1.2⟩ :
      TangentBundle I F) = (tangentLift γ z).1
    rw [Set.Icc.coe_zero, zero_mul, add_zero, one_smul]
  have hc : ∀ t : ℝ, c (Circle.exp (2 * π * t)) = γ.velocityLift t := fun t => Subtype.ext <| by
    have h : ∀ v w : TangentBundle I F, v = w →
        (⟨v.1, (1 + ((1 : unitInterval) : ℝ) * (2 * π - 1)) • v.2⟩ : TangentBundle I F) =
          ⟨w.1, (2 * π) • w.2⟩ := by
      rintro v _ rfl
      rw [Set.Icc.coe_one, one_mul, add_sub_cancel]
    refine (h _ _ (tangentLift_exp γ t)).trans (congrArg (Bundle.TotalSpace.mk _) ?_)
    exact smul_inv_smul₀ (by positivity) _
  rw [Topology.loopRepresents_iff_representsLoop hc]
  exact FundamentalGroup.representsLoop_congr (ContinuousMap.Homotopic.symm ⟨⟨H, h0, fun z => rfl⟩⟩)

end Published2.Links.Surface
