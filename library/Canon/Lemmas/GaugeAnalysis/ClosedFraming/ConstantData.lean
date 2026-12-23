/-
The constant interpolating data from an admissible choice to itself.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ConstantKernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyEnds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyInverse

/-!
# The constant interpolating data

From a choice of metric and perturbation to itself there are the constant data, with the frame
constant and no extra coefficients.  Their equation is the flow equation of the perturbation, so
they are regular for an admissible one.  Their solutions of index zero are the constant lines at
the representatives: a rigid trajectory is constant, and at a constant line the linearised
operator is injective on decaying sections.  So their continuation map is the identity as soon
as each constant line counts `1`.

## Main results

* `FarTopology.InstantonClosed.exists_constantData`: the constant data exist.
* `FarTopology.InstantonClosed.isRegular_constantData`: they are regular if admissible.
* `FarTopology.InstantonClosed.eq_zero_of_linearizedOperator_const`: injectivity at a constant
  line.
* `FarTopology.InstantonClosed.fst_indexZeroSolutions_constantData`: the solutions of index zero.
* `FarTopology.InstantonClosed.continuationMap_constantData`: the continuation map is the identity.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  {e : OrientedFrame o}

variable (P : PerturbationFamily e) (π : P.Element)

/-- **The constant data** from a choice of metric and perturbation to itself exist. -/
theorem exists_constantData :
    ∃ H : Homotopy P π P π, (∀ t, H.frame t = e) ∧ ∀ t, H.coeff t = 0 :=
  ⟨{frame := fun _ => e
    coeff := fun _ _ => 0
    frame_left := fun _ _ => rfl
    frame_right := fun _ _ => rfl
    smooth_frame := fun a b => (contMDiff_transition e e a b).comp contMDiff_snd
    smooth_coeff := fun _ => contDiff_const
    coeff_support := fun _ _ => rfl
    coeff_bound := fun k => ⟨0, fun t => by simp [summable_zero]⟩}, fun _ => rfl, fun _ => rfl⟩

/-- The constant path at a critical point is a trajectory. -/
theorem isFlowLine_const {α : Form M} (hα : α ∈ criticalSet P π) :
    IsFlowLine P π α α fun _ => α := by
  have hd : ∀ (w : List (Fin 3)) (x : M), e.iteratedDeriv w (0 : M → ℍ[ℝ]) x = 0 := fun w => by
    induction w with
    | nil => intro x; rfl
    | cons c w ih =>
      intro x
      change e.deriv c (e.iteratedDeriv w 0) x = 0
      rw [funext (g := fun _ => (0 : ℍ[ℝ])) ih]
      exact Manifold.frameDeriv_fun_const e.toFun c (0 : ℍ[ℝ]) x
  have ht : ∀ j : ℕ, timeDeriv^[j] (fun _ : ℝ => (0 : Pair M)) = fun _ => 0 := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      funext t
      simp [timeDeriv, Prod.ext_iff, funext_iff]
  have hs : ∀ S : Set ℝ, IsExpSmall e S fun _ => ((0 : M → ℍ[ℝ]), α - α) := fun S =>
    ⟨1, one_pos, fun j w => ⟨0, fun t _ x => by
      rw [sub_self, show ((0 : M → ℍ[ℝ]), (0 : Form M)) = (0 : Pair M) from rfl, ht j]
      simp [hd w x]⟩⟩
  exact ⟨fun _ => hα.1, fun a => (hα.1 a).1.comp contMDiff_snd,
    fun t a x => by simp [congrFun (congrFun hα.2 a) x], hs _, hs _⟩

variable {P π} {H : Homotopy P π P π}

/-- The frame of constant data does not move. -/
theorem frameVelocity_constantData (hf : ∀ t, H.frame t = e) (t : ℝ) :
    H.frameVelocity t = fun _ => 0 := by
  funext x
  have h : (Matrix.of fun a b => deriv (fun s => H.matrix s x a b) t) =
      (0 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext a b
    simp [Homotopy.matrix, hf]
  rw [Homotopy.frameVelocity, h, zero_mul]

/-- The gradient of constant data is that of the perturbation. -/
theorem gradient_constantData (hf : ∀ t, H.frame t = e) (hc : ∀ t, H.coeff t = 0) (t : ℝ)
    (A : Form M) : H.gradient t A = P.gradient π A := by
  funext a x
  simp [Homotopy.gradient, Homotopy.baseGradient, Homotopy.matrix, hf, hc, transition_self_eq_one,
    matForm_one, ← add_smul]

/-- **The equation of constant data is the flow equation of the perturbation.** -/
theorem isFlowLine_constantData_iff (hf : ∀ t, H.frame t = e) (hc : ∀ t, H.coeff t = 0)
    (α β : Form M) (A : ℝ → Form M) : H.IsFlowLine α β A ↔ IsFlowLine P π α β A := by
  simp only [Homotopy.IsFlowLine, IsFlowLine, frameVelocity_constantData hf, matForm_zero,
    gradient_constantData hf hc, hf, zero_add, vectorField]

/-- The linearised operator of constant data is that of the perturbation. -/
theorem linearizedOperator_constantData (hf : ∀ t, H.frame t = e) (hc : ∀ t, H.coeff t = 0)
    (A : ℝ → Form M) (u : PairPath M) :
    H.linearizedOperator A u = linearizedOperator P π A u := by
  funext t
  simp only [Homotopy.linearizedOperator, linearizedOperator, Homotopy.operatorAt, hessian,
    frameVelocity_constantData hf, matForm_zero, gradient_constantData hf hc, hf, add_zero,
    Matrix.trace_zero, zero_smul]
  rfl

/-- **Constant data of an admissible perturbation are regular.** -/
theorem isRegular_constantData (hπ : IsAdmissible P π) (hf : ∀ t, H.frame t = e)
    (hc : ∀ t, H.coeff t = 0) : H.IsRegular := fun α hα β hβ A hA w hw => by
  obtain ⟨u, hu, huw⟩ :=
    hπ.2.2 α hα β hβ A ((isFlowLine_constantData_iff hf hc α β A).1 hA) w hw
  exact ⟨u, hu, fun t => by rw [linearizedOperator_constantData hf hc, huw t]⟩

variable [T2Space M] [CompactSpace M]

/-- **At a constant line no decaying section is in the kernel of the linearised operator.** -/
theorem eq_zero_of_linearizedOperator_const {α : Form M} (hα : IsConnection α) {u : PairPath M}
    (hu : u ∈ sections e) (h : linearizedOperator P π (fun _ => α) u = 0) : u = 0 := by
  obtain ⟨h1, h2, hre, δ, hδ, hdec⟩ := hu
  refine eq_zero_of_linearizedOperator_orientation hα
    ⟨h1, h2, hre, ⟨δ, hδ, fun j w => ?_⟩, fun η hη j w => ?_⟩ h
  · obtain ⟨C, hC⟩ := hdec j w
    exact ⟨C, fun t _ x => hC t (mem_univ t) x⟩
  · obtain ⟨C, hC⟩ := hdec j w
    refine ⟨|C|, fun t _ x => ?_⟩
    have hle : C * Real.exp (-δ * |t|) ≤ |C| * Real.exp (η * |t|) :=
      mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (by nlinarith [abs_nonneg t]))
        (Real.exp_pos _).le (abs_nonneg C)
    exact ⟨((hC t (mem_univ t) x).1).trans hle, fun a => ((hC t (mem_univ t) x).2 a).trans hle⟩

/-- **The solutions of index zero of constant data** are the constant lines at the
representatives. -/
theorem fst_indexZeroSolutions_constantData (hf : ∀ t, H.frame t = e) (hc : ∀ t, H.coeff t = 0)
    (d : OrientationData P π) (a b : IrreducibleCriticalClass P π) :
    Prod.fst '' H.indexZeroSolutions d d a b = {A | a = b ∧ A = fun _ => d.rep a} := by
  ext A
  constructor
  · rintro ⟨⟨A, g⟩, ⟨hg, hA, hker⟩, rfl⟩
    exact rigid_flowLine_subset d hg ((isFlowLine_constantData_iff hf hc _ _ A).1 hA)
      fun u hu h0 => hker u hu (by rw [linearizedOperator_constantData hf hc, h0])
  · rintro ⟨rfl, rfl⟩
    obtain ⟨B, hB, -⟩ := (d.representative a).2
    have hcrit : d.rep a ∈ criticalSet P π := by
      rw [OrientationData.rep, ← hB]
      exact B.2.1
    have h1 : gaugeTransform e (1 : M → ℍ[ℝ]) (d.rep a) = d.rep a := by
      funext i x
      simp [gaugeTransform, Pi.one_def, OrientedFrame.deriv, Manifold.frameDeriv_fun_const]
    refine ⟨(fun _ => d.rep a, 1), ⟨one_mem_gaugeGroup, ?_, fun u hu h0 => ?_⟩, rfl⟩
    · rw [h1, isFlowLine_constantData_iff hf hc]
      exact isFlowLine_const P π hcrit
    · exact eq_zero_of_linearizedOperator_const hcrit.1 hu
        (by rw [← linearizedOperator_constantData hf hc]; exact h0)

/-- **The continuation map of constant data is the identity**, when the constant line at each
representative has the one sign `1`. -/
theorem continuationMap_constantData [Finite (IrreducibleCriticalClass P π)]
    (hf : ∀ t, H.frame t = e) (hc : ∀ t, H.coeff t = 0) (d : OrientationData P π)
    (hsign : ∀ a σ, H.IsSolutionSign d d a a (fun _ => d.rep a) σ ↔ σ = 1) :
    H.continuationMap d d = LinearMap.id := by
  classical
  rw [id_eq_matrixMap, Homotopy.continuationMap]
  congr 1
  funext a b
  rw [fst_indexZeroSolutions_constantData hf hc]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, signedSum_eq_finsum (s := fun _ => (1 : ℤ)) (fun A hA => ?_)]
    · simp
    · obtain ⟨-, rfl⟩ := hA
      exact ⟨(hsign a 1).2 rfl, fun σ hσ => (hsign a σ).1 hσ⟩
  · rw [if_neg hab, show {A : ℝ → Form M | a = b ∧ A = fun _ => d.rep a} = ∅ by simp [hab]]
    simp [signedSum]

end FarTopology.InstantonClosed

end
