/-
Families over orbifolds become regular by perturbations on ends which begin at other times.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Faces.Complete
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.ShiftedEnds

/-!
# Regular families and ends which begin at other times

A family of equations which looks complete for the parameters near infinity becomes regular by small
perturbations over a compact set of parameters.  These may live on ends that begin at other times.

## Main results

* `FurtherProofs.Orbifold.Family.IsAdapted.of_isShift`: adapted families.
* `FurtherProofs.Orbifold.Family.IsCompleteAlong.exists_isRegularTo_withTerms`: regular families.
-/

open Filter Set
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W W' : F.Ends N ε} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {P : Family F Λ}

/-- **Adapted families** do not depend on the times at which the ends begin. -/
theorem Family.IsAdapted.of_isShift (hP : P.IsAdapted W) (h : W.IsShift W') : P.IsAdapted W' := by
  obtain ⟨R, hR⟩ := hP
  obtain ⟨R', hR'⟩ := h.exists_map_eq R
  refine ⟨R', fun k A hA t y ht => ?_⟩
  obtain ⟨t', ht', h1⟩ := hR' k t ht
  have h2 : (W'.toEnd k).slice A t = (W.toEnd k).slice A t' :=
    funext fun y => congrArg (fun z => WithLp.toLp 2 fun i : Fin 3 => A z i.succ) (h1 y)
  refine (congrArg _ (h1 y)).trans ((hR k A hA t' y ht').trans ?_)
  rw [h2]
  rfl

variable [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ Λ] {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [SecondCountableTopology X]

/-- **A family which looks complete near infinity becomes regular** by perturbations over a compact
set of parameters, which may live on ends that begin at other times. -/
theorem Family.IsCompleteAlong.exists_isRegularTo_withTerms
    (h : P.IsCompleteAlong W (cocompact Λ)) (hP : P.IsAdapted W) (hW : W.IsShift W')
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hN : ∀ k, (N k).term.IsRegular) [∀ k, Finite (N k).CriticalClass] {D : PerturbationSpace F X}
    (hD : P.IsUniversallyRegular D W' univ) :
    ∃ (b : Unit → Λ → ℝ) (hb : ∀ i, ContDiff ℝ ∞ (b i)) (w : Unit → X),
      HasCompactSupport (b ()) ∧ ∀ x, ((P.withTerms D w hb).problem fun _ _ => ()).IsRegularTo
        {z | z.2 ∈ W.withLimits x} 1 := by
  obtain ⟨K, hK, h2⟩ := hasBasis_cocompact.eventually_iff.1 h.eventually_isRegularTo
  obtain ⟨c, hc⟩ := hK.isBounded.subset_ball 0
  have hU : IsOpen (Metric.ball (0 : Λ) c) := Metric.isOpen_ball
  obtain ⟨b, hb, w, K', hK', hK'U, hb0, h3⟩ := P.exists_isRegularTo_withTerms (hP.of_isShift hW) hM
    hN hU ((isCompact_closedBall 0 c).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall) hK.isClosed.isOpen_compl
    (fun l hl hl' => (hU.frontier_eq ▸ hl).2 (hc hl')) (D := D) (fun b hb z hz _ =>
      hD b hb z hz trivial) le_rfl fun x z hz =>
        h2 hz.2.2 x z ⟨hz.1, hW.withLimits_eq x ▸ hz.2.1, rfl⟩
  refine ⟨b, hb, ((0 : ℕ) + 1 : ℝ)⁻¹ • w, .intro hK' fun l hl => hb0 l hl, fun x z hz => ?_⟩
  by_cases hzU : z.1 ∈ Metric.ball 0 c
  · exact h3 0 x z ⟨hz.1, (hW.withLimits_eq x).symm ▸ hz.2, subset_closure hzU⟩
  have h4 : ((P.withTerms D (((0 : ℕ) + 1 : ℝ)⁻¹ • w) hb).problem fun _ _ => ()).AgreesNear
      (P.problem fun _ _ => ()) z.1 := by
    filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds fun hz' => hzU (hK'U hz')] with l hl
    refine ⟨rfl, funext fun A => (P.addTerms_term _ _ _ _ l A).trans ?_, rfl⟩
    exact (congrArg (P.term l A + ·) ((Fintype.sum_unique _).trans (by
      rw [hb0 l hl, zero_smul]))).trans (add_zero _)
  exact fun L hL hF hd => h2 (fun hz' => hzU (hc hz')) x z ⟨h4.isSolution hz.1, hz.2, rfl⟩ L
    (h4.isLinearization hL) hF hd

end FurtherProofs.Orbifold
