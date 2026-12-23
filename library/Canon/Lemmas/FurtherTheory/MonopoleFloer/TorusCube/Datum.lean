/-
The flat three-torus as a slice, and the paths of its critical points on the closed line.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Means
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Operators
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Turning
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CosineTame

/-!
# The flat three-torus as a slice

The signs of operators over a cylinder belong to a slice with its data, among them its measurable
space.  For the flat three-torus, here are that slice, the two motions of its critical points on
`[-∞, ∞]`, and the operators of the points for the measurable space of the slice.

## Main definitions

* `TorusCube.datum`: the flat three-torus with its first unit vector field.
* `TorusCube.crossTime`, `TorusCube.turnTime`: the two motions.

## Main results

* `TorusCube.isConverging_crossTime`, `TorusCube.isConverging_turnTime`: the motions converge.
* `TorusCube.exists_haveOperators_datum`: the operators along a path.
* `TorusCube.exists_haveOperators_square`: the operators of points which depend on two times.
* `TorusCube.cubeOperator_eq`: the equation.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed.Cylinder

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherTheory.TorusCube

/-- The perturbation zero is tame. -/
private theorem isTame_zero [MeasurableSpace (FlatTorus 3)] [BorelSpace (FlatTorus 3)] :
    IsTame isLocalFrameOn_torus (torusFrame 0) 0 := by
  have h1 := (IsPhaseFunction.const (e := torusFrame (d := 3)) (L := ℝ) (r := 0)
    contDiff_const).isTame (m := volume) isLocalFrameOn_torus
      ⟨contMDiff_torusFrame 0, torusFrame_ne_zero 0⟩ isCompact_empty fun _ _ _ _ => rfl
  rwa [show cosineGradient volume ∅ _ _ = 0 from funext fun x =>
    Prod.ext (funext fun y => setIntegral_empty) (funext fun y => setIntegral_empty)] at h1

/-- The flat three-torus with its first unit vector field, as a slice. -/
def datum : SliceDatum where
  Slice := FlatTorus 3
  connectedSpace := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
  frame := torusFrame
  isLocalFrameOn := isLocalFrameOn_torus
  field := torusFrame 0
  contMDiff_field := contMDiff_torusFrame 0
  field_ne_zero := torusFrame_ne_zero 0
  perturbation := 0
  isTame := by
    borelize (FlatTorus 3)
    exact isTame_zero

/-- The coefficients of the two eigenspaces are bounded with all derivatives. -/
private theorem isBddSmooth_flow (j : ℕ) :
    IsBddSmooth j fun t => (flowStable t, flowUnstable t) := by
  have h0 (t : ℝ) : ‖(flowStable t, flowUnstable t)‖ ≤ 1 := by
    have h := flowUnstable_sq_add t
    refine max_le ?_ ?_ <;> rw [Real.norm_eq_abs, abs_le_one_iff_mul_self_le_one]
    · nlinarith [sq_nonneg (flowUnstable t)]
    · nlinarith [sq_nonneg (flowStable t)]
  induction j with
  | zero => exact ⟨(contDiff_flowStable.prodMk contDiff_flowUnstable).continuous, 1, h0⟩
  | succ j ih =>
    refine ⟨⟨1, h0⟩, _, fun t => (hasDerivAt_flowStable t).prodMk (hasDerivAt_flowUnstable t), ?_⟩
    have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => (-(2 * x.2 ^ 2) * x.1, 2 * x.1 ^ 2 * x.2) := by
      fun_prop
    refine isBddSmooth_comp ih h1 fun k => ?_
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × ℝ) 1).exists_bound_of_continuousOn
      (h1.continuous_iteratedFDeriv (m := k) (mod_cast le_top)).continuousOn
    exact ⟨C, fun t => hC _ (mem_closedBall_zero_iff.2 (h0 t))⟩

/-- The coefficients of the two eigenspaces on the closed line. -/
private def flowTime : EReal → ℝ × ℝ :=
  EReal.rec (motive := fun _ => ℝ × ℝ) (1, 0) (fun t => (flowStable t, flowUnstable t)) (0, 1)

private theorem isConverging_flowTime : IsConverging flowTime :=
  ⟨isBddSmooth_flow, tendsto_flow_atBot.2.prodMk_nhds tendsto_flow_atBot.1,
    tendsto_flow_atTop.2.prodMk_nhds tendsto_flow_atTop.1⟩

/-- The motion of a component of the one-form from `-1` to `1`. -/
def crossTime : EReal → ℝ := EReal.rec (motive := fun _ => ℝ) (-1) crossForm 1

theorem isConverging_crossTime : IsConverging crossTime := by
  have h := isConverging_comp isConverging_flowTime (g := fun x => x.2 ^ 2 - x.1 ^ 2) (by fun_prop)
  convert h using 2 with a
  induction a <;> simp [crossTime, flowTime, crossForm]

/-- The motion of the spinor from `x` to `y`. -/
def turnTime (x y : ℍ[ℝ]) : EReal → ℍ[ℝ] := EReal.rec (motive := fun _ => ℍ[ℝ]) x (turnSpinor x y) y

theorem isConverging_turnTime (x y : ℍ[ℝ]) : IsConverging (turnTime x y) := by
  have h := isConverging_flowTime.map ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight x +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight y)
  convert h using 2 with a
  induction a <;> simp [turnTime, flowTime, turnSpinor]

variable {ν : Fin 3 → ℝ} {β : ℝ} {m : EReal → Fin 3 → ℝ} {p : EReal → ℍ[ℝ]}

/-- The operator is affine in each component of the one-form. -/
private theorem meanCoeff_update (m : Fin 3 → ℝ) (k : Fin 3) (x : ℝ) (p : ℍ[ℝ]) :
    meanCoeff ν β (Function.update m k x) p = meanCoeff ν β (Function.update m k (-1)) p +
      ((x + 1) / 2) • (meanCoeff ν β (Function.update m k 1) p -
        meanCoeff ν β (Function.update m k (-1)) p) := by
  have h : Function.update m k x = Function.update m k (-1) +
      ((x + 1) / 2) • (Function.update m k 1 - Function.update m k (-1)) := funext fun j => by
    by_cases hj : j = k
    · subst hj
      simp only [Function.update_self, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    · simp [Function.update_of_ne hj]
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := extendedValue.surjective v
  simp only [add_apply, smul_apply, sub_apply, meanCoeff_apply, ← map_sub, ← map_smul, ← map_add]
  refine congrArg _ (Prod.ext ?_ (Prod.ext (funext fun j => ?_) ?_))
  · simp
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Prod.snd_sub,
      Prod.fst_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, congrFun h j]
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub]
    rw [h, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
    module

/-- One component at rest. -/
private theorem isConverging_update (hm : IsConverging m) (k : Fin 3) (x : ℝ) :
    IsConverging fun b => Function.update (m b) k x := by
  have h := (hm.map (.id ℝ _ - .single ℝ (fun _ : Fin 3 => ℝ) k ∘L .proj k)).add
    (.const (Pi.single k x))
  convert h using 2 with b
  funext j
  by_cases hj : j = k
  · subst hj
    simp
  · simp [hj]

/-- Two measurable spaces with the same open sets are equal. -/
private theorem measurableSpace_eq (i : MeasurableSpace (FlatTorus 3)) [BorelSpace (FlatTorus 3)] :
    i = FlatTorus.instMeasurableSpace :=
  BorelSpace.measurable_eq.trans BorelSpace.measurable_eq.symm

private theorem exists_haveOperators_borel [i : MeasurableSpace (FlatTorus 3)]
    [BorelSpace (FlatTorus 3)] {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (direction isLocalFrameOn_torus (torusFrame 0))}
    {hT : SpectralFlow.SolvableOperator (freeOperator hn)} (hm : IsConverging m)
    (hp : IsConverging p) (h1 : ∀ a, ‖p a‖ = 1) :
    ∃ K ∈ convergingTerms hT, ∃ N ∈ convergingTerms hT,
      HaveOperators (cubePerturbation ν β) (fun a => cubePoint (m a) 0 (p a)) hn 0 K ∧
        HaveOperators (cubePerturbation ν β) (fun a => cubePoint (m a) 0 (p a)) hn 1 N := by
  obtain rfl := measurableSpace_eq i
  exact exists_haveOperators_cube hm hp h1

private theorem exists_haveOperators_update_borel [i : MeasurableSpace (FlatTorus 3)]
    [BorelSpace (FlatTorus 3)] {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (direction isLocalFrameOn_torus (torusFrame 0))}
    {hT : SpectralFlow.SolvableOperator (freeOperator hn)} (hm : IsConverging m)
    (hp : IsConverging p) (h1 : ∀ a, ‖p a‖ = 1) (k : Fin 3) :
    ∃ K ∈ convergingTerms hT, ∃ N ∈ convergingTerms hT, ∀ x : ℝ,
      HaveOperators (cubePerturbation ν β)
        (fun b => cubePoint (Function.update (m b) k x) 0 (p b)) hn 0
          fun b => K b + ((x + 1) / 2) • (N b - K b) := by
  obtain rfl := measurableSpace_eq i
  have h (x : ℝ) : (fun b => valueTerm isLocalFrameOn_torus (valueCoeff (p b)) +
      valueTerm isLocalFrameOn_torus (meanCoeff ν β (Function.update (m b) k x) (p b)) *
        meanTerm isLocalFrameOn_torus) ∈ convergingTerms hT := by
    have hmp : IsConverging fun b => (Function.update (m b) k x, p b) := by
      simpa using ((isConverging_update hm k x).map (.inl ℝ (Fin 3 → ℝ) ℍ[ℝ])).add
        (hp.map (.inr ℝ (Fin 3 → ℝ) ℍ[ℝ]))
    exact valueTerm_add_mem_convergingTerms (hT := hT) (contMDiff_torusFrame (d := 3) 0)
      (torusFrame_ne_zero (d := 3) 0) (isConverging_comp hp contDiff_valueCoeff)
        (isConverging_comp hmp (contDiff_meanCoeff (ν := ν) (β := β)))
  refine ⟨_, h (-1), _, h 1, fun x => ?_⟩
  convert haveOperators_cube (ν := ν) (β := β) (hn := hn)
    (m := fun b => Function.update (m b) k x) h1 using 2 with b
  rw [meanCoeff_update (m b) k x, map_add, map_smul, map_sub, add_mul, smul_mul_assoc, sub_mul]
  module

private theorem cubeOperator_eq_borel [i : MeasurableSpace (FlatTorus 3)]
    [BorelSpace (FlatTorus 3)] (ν : Fin 3 → ℝ) (β : ℝ) (m : ℝ → Fin 3 → ℝ) (p : ℝ → ℍ[ℝ]) :
    cubeOperator ν β m p = pathOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (fun t => cubePoint (m t) 0 (p t)) fun _ => 0 := by
  obtain rfl := measurableSpace_eq i
  rfl

section Slice

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction datum.isLocalFrameOn datum.field)}
  {hT : SpectralFlow.SolvableOperator (freeOperator hn)} (hm : IsConverging m)
  (hp : IsConverging p) (h1 : ∀ a, ‖p a‖ = 1)

include hm hp h1

/-- **The operators along a path** and the complex linear ones, for the measurable space of the
slice. -/
theorem exists_haveOperators_datum : ∃ K ∈ convergingTerms hT, ∃ N ∈ convergingTerms hT,
    HaveOperators (Y := datum.Slice) (cubePerturbation ν β)
      (fun a => cubePoint (m a) 0 (p a)) hn 0 K ∧
    HaveOperators (Y := datum.Slice) (cubePerturbation ν β)
      (fun a => cubePoint (m a) 0 (p a)) hn 1 N := by
  obtain ⟨K, hK, N, hN, h, h'⟩ := @exists_haveOperators_borel ν β m p (borel (FlatTorus 3))
    (@BorelSpace.mk _ _ (borel _) rfl) hn hT hm hp h1
  exact ⟨K, hK, N, hN, h, h'⟩

/-- **The operators of a square**: the component `k` of the one-form is `x`, and the other data
move. -/
theorem exists_haveOperators_square (k : Fin 3) :
    ∃ K ∈ convergingTerms hT, ∃ N ∈ convergingTerms hT, ∀ x : ℝ,
      HaveOperators (Y := datum.Slice) (cubePerturbation ν β)
        (fun b => cubePoint (Function.update (m b) k x) 0 (p b)) hn 0
          fun b => K b + ((x + 1) / 2) • (N b - K b) := by
  obtain ⟨K, hK, N, hN, h⟩ := @exists_haveOperators_update_borel ν β m p (borel (FlatTorus 3))
    (@BorelSpace.mk _ _ (borel _) rfl) hn hT hm hp h1 k
  exact ⟨K, hK, N, hN, h⟩

end Slice

/-- **The equation** for the measurable space of the slice. -/
theorem cubeOperator_eq (ν : Fin 3 → ℝ) (β : ℝ) (m : ℝ → Fin 3 → ℝ) (p : ℝ → ℍ[ℝ]) :
    cubeOperator ν β m p = pathOperator datum.isLocalFrameOn datum.field (cubePerturbation ν β)
      (fun t => cubePoint (m t) 0 (p t)) fun _ => 0 :=
  @cubeOperator_eq_borel (borel (FlatTorus 3)) (@BorelSpace.mk _ _ (borel _) rfl) ν β m p

end FurtherTheory.TorusCube
