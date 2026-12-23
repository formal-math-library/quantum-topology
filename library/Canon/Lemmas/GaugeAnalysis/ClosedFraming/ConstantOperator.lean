/-
The operators along a constant line are bijective on the orientation sections.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ConstantEnd
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PathOperatorTerm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.OrientationDecay
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ConstantKernel

/-!
# The operators along a constant line

An equation with constant term of order zero whose end has a gap around a small positive weight
has a solution for every orientation section: with that weight the right hand side is bounded on
the whole line, the Green operator of the shifted end gives a solution, and the gap carries it
into the orientation sections.  With the absence of kernels this makes the linearised operator
and the complex linear operator along a constant line bijective there, at every connection.

## Main results

* `FarTopology.InstantonClosed.exists_solution_orientation_of_endGap`: solvability for one
  constant end.
* `FarTopology.InstantonClosed.existsUnique_linearizedOperator_const`: the linearised operator.
* `FarTopology.InstantonClosed.existsUnique_complexOperator_const`: the complex linear operator.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

section Abstract

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {i A : S →ₗ[ℝ] H}

/-- **A weak solution with a small weight.**  For one constant end with a gap `γ` around `γ`, a
right hand side bounded after a weight `exp (g t)`, `0 < g ≤ γ`, has a solution bounded after the
same weight. -/
theorem exists_isWeak_weightedBounded {Bc : H →L[ℝ] H} {γ g : ℝ}
    (hgap : IsEndGap i A (Bc - γ • ContinuousLinearMap.id ℝ H) γ) (hg : 0 < g) (hgγ : g ≤ γ)
    {f : ℝ → H} (hf : f ∈ weightedBounded (weightExponent g g)) :
    ∃ x ∈ weightedBounded (weightExponent g g), IsWeak i A (fun _ => Bc) f x := by
  obtain ⟨hfc, ⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩ := mem_weightedBounded_weightExponent_iff.1 hf
  obtain ⟨G, hG⟩ := hgap.exists_end (γ - g) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hexp : ∀ {v : H} {C t : ℝ}, ‖v‖ ≤ C * Real.exp (-g * t) →
      ‖Real.exp (g * t) • v‖ ≤ |C| := fun h => by simpa using norm_exp_smul_le (g := g) h
  set F : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => Real.exp (g * t) • f t) ((continuous_const.mul continuous_id).rexp.smul hfc)
    (max |C₁| |C₂|) fun t => (le_total t 0).elim
      (fun ht => (hexp (hC₁ t ht)).trans (le_max_left _ _))
      fun ht => (hexp (hC₂ t ht)).trans (le_max_right _ _)
  set x : ℝ → H := fun t => Real.exp (-(g * t)) • G F t with hx
  have hd : ∀ t : ℝ, HasDerivAt (fun y => g * y) g t := fun t => by
    simpa using (hasDerivAt_id t).const_mul g
  have hnorm : ∀ t, ‖x t‖ ≤ ‖G F‖ * Real.exp (-g * t) := fun t => by
    rw [hx, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((G F).norm_coe_le_norm t) (Real.exp_pos _).le
  refine ⟨x, mem_weightedBounded_weightExponent_iff.2
    ⟨(continuous_const.mul continuous_id).neg.rexp.smul (G F).continuous,
      ⟨_, fun t _ => hnorm t⟩, ⟨_, fun t _ => hnorm t⟩⟩, IsWeak.of_expSmul hd ?_⟩
  have h := hG.isWeak F
  rw [sub_add, ← sub_smul, sub_sub_cancel] at h
  simpa [hx, F, smul_smul, ← Real.exp_add] using h

end Abstract

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **Solvability for one constant end.**  An operator `d/dt - T + K`, `T` the extended Hessian
and `K` constant of order zero, whose end has a gap `γ` around `γ`, reaches every orientation
section from one. -/
theorem exists_solution_orientation_of_endGap [ConnectedSpace M] {A : Form M}
    (hA : IsConnection A) {K : ℝ → End ℝ (PairFields e)}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {γ : ℝ}
    {D : PairPath M → PairPath M} (hK : IsZeroOrderPath hA K B)
    (hD : ∀ (u : smoothPaths M) t, D u t = timeDeriv (u : PairPath M) t +
      toPair (K t (smoothField e u t) - extendedHessianEnd hA (smoothField e u t)))
    (hBc : ∀ t, B t = Bc)
    (hgap : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA))
      (Bc - γ • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γ)
    {f : PairPath M} (hf : f ∈ orientationSections e) :
    ∃ u ∈ orientationSections e, D u = f := by
  have hγ : 0 < γ := hgap.pos
  obtain ⟨r, hr, hfr⟩ := mem_orientationSections_iff.1 hf
  set fs : smoothPaths M := ⟨f, orientationSubmodule_le_smoothPaths
    (show f ∈ orientationSubmodule e by rwa [← SetLike.mem_coe, coe_orientationSubmodule])⟩
  set f' : ℝ → Completion (PairFields e) := fun t =>
    (smoothField e fs t : Completion (PairFields e))
  -- a weight inside the gap and below the rate of the right hand side
  obtain ⟨g, hg0, hgr, hgγ⟩ : ∃ g, 0 < g ∧ g ≤ r ∧ g ≤ γ :=
    ⟨min r γ, lt_min hr hγ, min_le_left _ _, min_le_right _ _⟩
  have hfw : ∀ η, 0 < η → f' ∈ weightedBounded (weightExponent η r) := fun η hη =>
    coe_smoothField_mem_weightedBounded hA (u := fs) (hfr η hη)
  have hfg : f' ∈ weightedBounded (weightExponent g g) :=
    coe_smoothField_mem_weightedBounded hA (u := fs)
      (isBddPairPath_exp_smul_of_le le_rfl hgr (hfr g hg0))
  obtain ⟨x, hxg, hw⟩ := exists_isWeak_weightedBounded hgap hg0 hgγ hfg
  replace hw : IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B f' x := by
    rwa [show ⇑B = fun _ => Bc from funext hBc]
  have hxc : Continuous x := hxg.1
  obtain ⟨r', hr', hxr⟩ := exists_orientation_decay (Bp := Bc) (Bm := Bc) (K := 0) one_pos
    B.continuous hw (fun t _ => by simp [hBc]) (fun t _ => by simp [hBc]) hgap hgap
    (d := g) ⟨le_rfl, by linarith⟩ ⟨hg0, by linarith⟩ (b := g)
    (abs_lt.2 ⟨by linarith, by linarith⟩) hxg hr hfw
  set q := min r r'
  have hq : 0 < q := lt_min hr hr'
  have hsol : ∀ η, 0 < η → ∃ u : smoothPaths M,
      IsBddPairPath e (fun t => Real.exp (weightExponent η q t) • (u : PairPath M) t) ∧
        D u = f ∧ ∀ t, (smoothField e u t : Completion (PairFields e)) = x t := fun η hη => by
    have hxq : x ∈ weightedBounded (weightExponent η q) := by
      obtain ⟨-, hneg, ⟨C, hC⟩⟩ := mem_weightedBounded_weightExponent_iff.1 (hxr η hη)
      refine mem_weightedBounded_weightExponent_iff.2
        ⟨hxc, hneg, ⟨|C|, fun t ht => (hC t ht).trans ?_⟩⟩
      exact mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (by nlinarith [min_le_right r r']))
        (Real.exp_pos _).le (abs_nonneg C)
    exact hK.exists_weightedSolution hA hD (f := fs)
      (isBddPairPath_exp_smul_of_le le_rfl (min_le_left r r') (hfr η hη)) hxq hw
  obtain ⟨u, -, hDu, hux⟩ := hsol 1 one_pos
  refine ⟨u, mem_orientationSections_iff.2 ⟨q, hq, fun η hη => ?_⟩, hDu⟩
  obtain ⟨v, hv, -, hvx⟩ := hsol η hη
  rwa [show (u : PairPath M) = v from funext fun t => by
    rw [← toPair_smoothField (e := e) u, ← toPair_smoothField (e := e) v,
      Completion.coe_injective _ ((hux t).trans (hvx t).symm)]]

variable {P : PerturbationFamily e} {π : P.Element} {α : Form M}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- Uniqueness from the absence of a kernel. -/
theorem existsUnique_of_solution {D : PairPath M → PairPath M}
    (hlin : IsLinearMap ℝ fun u : orientationSubmodule e => D u)
    (h0 : ∀ u ∈ orientationSections e, D u = 0 → u = 0) {w : PairPath M}
    (h : ∃ u ∈ orientationSections e, D u = w) :
    ∃! u, u ∈ orientationSections e ∧ D u = w := by
  obtain ⟨u, hu, hDu⟩ := h
  refine ⟨u, ⟨hu, hDu⟩, fun v ⟨hv, hDv⟩ => sub_eq_zero.1 ?_⟩
  rw [← coe_orientationSubmodule, SetLike.mem_coe] at hu hv
  refine h0 _ (by rw [← coe_orientationSubmodule]; exact sub_mem hv hu) ?_
  have := hlin.map_sub ⟨v, hv⟩ ⟨u, hu⟩
  simpa [hDu, hDv] using this

/-- **The linearised operator along a constant line is bijective on the orientation sections.** -/
theorem existsUnique_linearizedOperator_const [ConnectedSpace M] (hα : IsConnection α) :
    ∀ w ∈ orientationSections e, ∃! u, u ∈ orientationSections e ∧
      linearizedOperator P π (fun _ => α) u = w := by
  intro w hw
  refine existsUnique_of_solution
    (isLinearMap_linearizedOperator (fun _ => hα) orientationSubmodule_le_smoothPaths)
    (fun u hu h => eq_zero_of_linearizedOperator_orientation hα hu h) ?_
  have hdiff : ∃ B, IsZeroOrderPath hα
      (fun _ : ℝ => hessianEnd P π hα - hessianEnd P π hα) B := by
    have hG := isJetBounded_gradientDerivEnd P π hα
    simpa using (hG.sub hG).exists_isZeroOrderPath hα
  obtain ⟨B, hBK, heq⟩ := exists_isZeroOrderPath_linearized P π (As := fun _ => α) (fun _ => hα)
    hdiff
  obtain ⟨γ₀, hγ₀, hgap⟩ := exists_isEndGap_constant P π hα
  refine exists_solution_orientation_of_endGap hα hBK heq
    (fun t => ContinuousLinearMap.coeFn_injective (eq_of_forall_coe (by fun_prop) (by fun_prop)
      fun v => by simp [hBK.apply_coe, hessianEnd, Completion.coe_neg]))
    (hgap γ₀ ⟨hγ₀, le_rfl⟩).1 hw

/-- **The complex linear operator along a constant line is bijective on the orientation
sections.** -/
theorem existsUnique_complexOperator_const [ConnectedSpace M] (hα : IsConnection α) :
    ∀ w ∈ orientationSections e, ∃! u, u ∈ orientationSections e ∧
      pathOperator (fun _ => hessian P π α) (fun _ => 1) u = w := by
  intro w hw
  refine existsUnique_of_solution
    (isLinearMap_pathOperator (fun _ => hα) _ orientationSubmodule_le_smoothPaths)
    (fun u hu h => eq_zero_of_complexOperator_orientation hα hu h) ?_
  have hdiff : ∃ B, IsZeroOrderPath hα
      (fun _ : ℝ => hessianEnd P π hα - hessianEnd P π hα) B := by
    have hG := isJetBounded_gradientDerivEnd P π hα
    simpa using (hG.sub hG).exists_isZeroOrderPath hα
  obtain ⟨B, hBK⟩ := exists_isZeroOrderPath_deformed P π (As := fun _ => α) (fun _ => hα)
    hdiff (s := fun _ => 1)
    (isBddSmooth_of_eventually_const (p := 1) (q := 1) contDiff_const (fun _ _ => rfl)
      fun _ _ => rfl)
  have heq := pathOperator_eq_deformedTerm P π hα (A := fun _ => α) (fun _ => hα) fun _ => (1 : ℝ)
  obtain ⟨Bc, I, -, hBc, hgap⟩ := exists_isEndGap_complexEnd P π hα hα
  obtain ⟨γ, hγ, hle⟩ := exists_gap_eigenvalues
    (solvableOperator_complexPart_hessianEnd P π hα).toRegularOperator
  refine exists_solution_orientation_of_endGap hα hBK heq
    (fun t => ContinuousLinearMap.coeFn_injective (eq_of_forall_coe (by fun_prop) (by fun_prop)
      fun v => ?_)) (hgap γ γ hγ fun ν v h h0 => by
      rw [show -ν - γ = -(ν + γ) by ring, abs_neg]
      exact (hle ν v h h0).2) hw
  rw [hBK.apply_coe, hBc]
  simp only [deformedTerm, one_smul, LinearMap.add_apply, LinearMap.sub_apply]
  congr 1
  abel

end FarTopology.InstantonClosed

end
