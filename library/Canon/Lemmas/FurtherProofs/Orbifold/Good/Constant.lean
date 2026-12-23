/-
Instantons without energy are regular.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Constant
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Invariance
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Obstructions
import Canon.FurtherNotions.InstantonFloer.Instanton

/-!
# Instantons without energy

An instanton without energy does not depend on the time, up to a gauge transformation.  If the
critical connections on the slice are regular, the linearised equation there is an isomorphism.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsInstanton.exists_constant`: instantons without energy
  are constant.
* `FurtherProofs.Orbifold.SliceTerm.IsInstanton.isRegularWith_empty`: they are regular.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (ImaginaryForm imaginaryPart pathForm pathVelocity timeSlice
  toForm toForm_imaginaryPart)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

/-- There are no obstructions at a regular critical connection. -/
private theorem isRegularWith_constant {N : SliceDatum I}
    {b : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : N.term.IsCritical b)
    (hker : ∀ v, N.term.hessian hb.1 v = 0 → v = 0) :
    N.term.IsRegularWith ∅ (pathForm fun _ => b) := by
  intro ψ hψ _
  have hf := SliceDatum.isField_constant hb.1
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hC := N.bundle.cylinder.imaginaryForms.isEmbedded hC₀
  have hp : MemLp (fun x => imaginaryPart (ψ x)) 2 N.frame.cylinder.volume :=
    imaginaryPart.comp_memLp' hψ.memLp
  have hp' : ∀ᵐ x ∂N.frame.cylinder.volume, toForm (hp.toLp _ x) = ψ x := by
    filter_upwards [hp.coeFn_toLp] with x hx
    rw [hx, toForm_imaginaryPart (hψ.re_eq_zero x)]
  have hD := SliceDatum.isInvertible_sliceDeriv hb.1 hker hf.1 hf.2 (fun _ => rfl) hC
  obtain ⟨J, hJ⟩ := hD.bijective.2 (hp.toLp _)
  have h1 := hψ.inner_sliceDeriv_eq_zero hf.1 hf.2 hC hp' J
  have h2 := inner_self_eq_zero.1 ((congrArg (inner ℝ _) hJ.symm).trans h1)
  rw [h2] at hp'
  have h3 : (fun x => ‖ψ x‖) =ᵐ[N.frame.cylinder.volume] fun _ => 0 := by
    filter_upwards [hp', Lp.coeFn_zero (ImaginaryForm 4) 2 N.frame.cylinder.volume] with x hx hx'
    rw [← hx, hx', Pi.zero_apply, map_zero, norm_zero]
  exact funext fun x => norm_eq_zero.1
    (congrFun ((hψ.isSmooth.continuous_norm.ae_eq_iff_eq _ continuous_const).1 h3) x)

namespace SliceTerm.IsInstanton

variable {N : Type} [TopologicalSpace N] [OrbifoldSpace I N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F} {A : ℝ × N → FormSpace}

/-- **Instantons without energy are constant** up to a gauge transformation. -/
theorem exists_constant (hA : S.IsInstanton A) (h0 : ∫ t, F.sliceEnergy A t = 0) :
    ∃ b, S.IsCritical b ∧ F.cylinder.IsGaugeEquivalent A (pathForm fun _ => b) := by
  obtain ⟨u, hu, -, hu0⟩ := F.exists_temporalGauge hA.isConnection
  have hA' := hA.gaugeTransform hu
  set a := timeSlice (F.cylinder.gaugeTransform u A)
  have h1 : pathForm a = F.cylinder.gaugeTransform u A := funext fun p =>
    PiLp.ext (Fin.cases (hu0 p).symm fun i => rfl)
  have ha : S.IsFlowLine univ a :=
    S.isFlowLine_timeSlice hA'.isConnection hu0 hA'.selfDualCurvature_add
  have h2 : F.sliceEnergy A = 0 :=
    (hA.isConnection.continuous_sliceEnergy.ae_eq_iff_eq _ continuous_const).1
      ((integral_eq_zero_iff_of_nonneg (QuaternionBundle.sliceEnergy_nonneg A) hA.integrable).1 h0)
  have h3 : pathVelocity a = 0 := funext fun t => funext fun y => by
    have hc : Continuous fun y => ∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ (t, y)‖ ^ 2 :=
      hA.isConnection.continuous_sum_sq_curvature_zero.comp (Continuous.prodMk_right t)
    have h5 := congrFun ((hc.ae_eq_iff_eq T.volume continuous_const).1
      ((integral_eq_zero_iff_of_nonneg (fun y => Finset.sum_nonneg fun i _ => sq_nonneg _)
        (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).1 (congrFun h2 t))) y
    refine norm_eq_zero.1 (sq_eq_zero_iff.1 (Eq.trans ?_ h5))
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
    rw [← ha.isConnectionPath.curvature_pathForm_zero (t, y) i, h1,
      QuaternionBundle.norm_curvature_gaugeTransform (hA.isConnection.1.isDiffAt _)
        (hu.1.isSmoothAt _) (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu _)]
  have h4 (t : ℝ) : a t = a 0 := funext fun y => is_const_of_deriv_eq_zero
    (f := fun t => a t y) (fun t => (ha.hasDerivAt t (mem_univ t) y).differentiableAt)
    (fun t => congrFun (congrFun h3 t) y) t 0
  refine ⟨a 0, S.isCritical_iff.2 ⟨ha.isConnectionPath.isConnection 0, fun y => ?_⟩, u, hu, ?_⟩
  · exact neg_eq_zero.1
      ((ha.hasDerivAt 0 (mem_univ 0) y).deriv.symm.trans (congrFun (congrFun h3 0) y))
  · rw [← h1]
    exact congrArg pathForm (funext h4)

variable [SecondCountableTopology N] [IsNearlyDouble I N]

/-- **Instantons without energy are regular.** -/
theorem isRegularWith_empty (hS : S.IsRegular) (hA : S.IsInstanton A)
    (h0 : ∫ t, F.sliceEnergy A t = 0) : S.IsRegularWith ∅ A := by
  obtain ⟨b, hb, u, hu, h⟩ := hA.exists_constant h0
  rw [← isRegularWith_gaugeTransform_iff hA.isConnection hu, h]
  borelize N
  exact isRegularWith_constant (N := { Slice := N, frame := T, bundle := F, term := S }) hb
    (hS b hb)

end SliceTerm.IsInstanton

end FurtherProofs.Orbifold
