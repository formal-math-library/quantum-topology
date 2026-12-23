/-
Zeros of the equation with time as solutions of a path of equations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Energy
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.BasePoint
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.FirstOrder

/-!
# Solutions in the slice

A zero of the equation with time near a solution `z` is a solution, if it is the jet of a bounded
smooth form.

## Main definition

* `FurtherProofs.PropertyP.SolutionSpace.linearisation`: the linearised equation at a solution.

## Main result

* `FurtherProofs.PropertyP.SolutionSpace.exists_of_equation_eq_zero`: zeros are solutions.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {A A₀ : Fin 4 → M → ℍ[ℝ]}

/-- The equation with gauge fixing is continuous for smooth forms. -/
theorem continuous_sliceEquation [BoundarylessManifold I M] (P : Perturbation (I := I) e q)
    {w : M → FormSpace} (hA : IsConnection I q A) (hw : IsConnection I q (components w)) :
    Continuous (sliceEquation he P A w) := by
  have h1 : ∀ i, Continuous (frameDeriv e i (components w i)) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous (hw i).1
      (by simp)
  have h2 : Continuous (covDivergence he A (components w)) := by
    refine continuous_finsetSum _ fun i _ => ((h1 i).add
      ((continuous_frameDivergence he i).smul (hw i).1.continuous)).add ?_
    exact ((hA i).1.continuous.mul (hw i).1.continuous).sub
      ((hw i).1.continuous.mul (hA i).1.continuous)
  have h3 := fun i j => (contMDiff_curvature he (fun i => ((hA.add hw) i).1) i j).continuous
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi (Fin.cases h2 fun i =>
    ((h3 _ _).add (h3 _ _)).add (P.contMDiff i (hA.add hw)).continuous))

namespace SolutionSpace

variable {κ Λ : Type*} [Fintype κ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {P : Λ → Perturbation (I := I) e q} {Q : κ → Perturbation (I := I) e q} {c : κ → Λ → ℝ}
  (hP : IsPerturbationPath P Q c)
  (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)
  (z : SolutionSpace he P A₀)

omit [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] in
include hA₀ in
theorem exists_norm_form_le : ∃ K, ∀ i x, ‖z.form i x‖ ≤ K := by
  obtain ⟨K, hK⟩ := hA₀
  obtain ⟨D, hD⟩ := z.isNear.exists_norm_le
  refine ⟨D + K, fun i x => ?_⟩
  have h := norm_add_le (z.form i x - A₀ i x) (A₀ i x)
  rw [sub_add_cancel] at h
  exact h.trans (add_le_add ((PiLp.norm_apply_le (toForm (z.form - A₀) x) i).trans (hD x)) (hK i x))

omit [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] in
include hN hA₀ in
theorem memLp_deformationPotential :
    MemLp (deformationPotential he z.form) ∞ (frameVolume e) := by
  obtain ⟨N, hN⟩ := hN
  obtain ⟨K, hK⟩ := z.exists_norm_form_le hA₀
  exact memLp_top_deformationPotential (fun i => (z.isSolution.isConnection i).1.continuous) hN hK

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] {C : ℝ≥0}
  (ht : IsTwist e q) (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

/-- **The linearised equation** at a solution, with the time as a variable. -/
def linearisation : Λ × TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  pathDeriv hP ht z.isSolution.isConnection hC hd (z.memLp_deformationPotential hN hA₀) z.time

/-- The equation with time near a solution. -/
def equation (x : Λ × TwistedJets (twistForm q) imaginaryForms he) :
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  pathMap hP ht z.isSolution.isConnection hC hd (z.memLp_deformationPotential hN hA₀) z.time x

/-- **Zeros of the equation with time are solutions.** -/
theorem exists_of_equation_eq_zero {s : Λ} {J : TwistedJets (twistForm q) imaginaryForms he}
    {w : M → FormSpace} (hw : IsSmoothJet J w) (hb : ∃ K, ∀ x, ‖w x‖ ≤ K)
    (h : z.equation hP hN hA₀ ht hC hd (s, J) = 0) :
    ∃ y : SolutionSpace he P A₀, y.time = z.time + s ∧ y.form = z.form + components w := by
  have := isOpenPosMeasure_frameVolume he
  have hA := z.isSolution.isConnection
  have h1 : sliceEquation he (P (z.time + s)) z.form w = 0 := by
    refine ((continuous_sliceEquation _ hA hw.isConnection).ae_eq_iff_eq (frameVolume e)
      continuous_zero).1 ?_
    refine (coeFn_pathMap hP ht hA hC hd (z.memLp_deformationPotential hN hA₀)
      z.isSolution.selfDualCurvature_add s hw).symm.trans ?_
    have h2 : (pathMap hP ht hA hC hd (z.memLp_deformationPotential hN hA₀) z.time (s, J)).1 = 0 :=
      congrArg Subtype.val h
    rw [h2]
    exact Lp.coeFn_zero _ _ _
  obtain ⟨N, hN⟩ := hN
  obtain ⟨K, hK⟩ := z.exists_norm_form_le hA₀
  have h3 : toForm (z.form + components w - z.form) = w := by
    rw [add_sub_cancel_left]
    rfl
  refine ⟨⟨z.time + s, z.form + components w, ⟨hA.add hw.isConnection, fun i x => ?_,
    hw.integrable_energyDensity_add hA z.isSolution.integrable hN hK hC⟩,
    IsNear.trans ⟨?_, ?_⟩ z.isNear⟩, rfl, rfl⟩
  · exact congrArg (fun a : FormSpace => a i.succ) (congrFun h1 x)
  · rw [h3]
    refine (ContinuousLinearMap.fst ℝ FormSpace _).comp_memLp' (Lp.memLp J.1.1) |>.ae_eq ?_
    filter_upwards [hw.ae_eq] with x hx
    exact congrArg Prod.fst hx
  · rw [h3]
    exact hb

end SolutionSpace

end FurtherProofs.PropertyP
