/-
The diagonal trajectory has index one.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.RegularOnto
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.Constants

/-!
# The diagonal trajectory has index one

The decaying solutions of the linearised equation along the diagonal trajectory are the multiples
of its velocity and the adjoint equation has none.  The ends are non-degenerate, so the linearised
operator is onto the decaying sections.

## Main results

* `GaugeAnalysis.TorusTrajectory.exists_eq_smul_velocity`: the kernel.
* `GaugeAnalysis.TorusTrajectory.exists_linearizedOperator_diagPath_eq`: surjectivity.
* `GaugeAnalysis.TorusTrajectory.hasIndexOne_diagPath`: index one.
* `GaugeAnalysis.TorusTrajectory.isRegular_diagPath`: regularity.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace BoundedContinuousFunction
open MeasureTheory Set Filter
open Manifold (FlatTorus)
open InstantonFloer.Closed
open FarTopology.InstantonClosed FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace GaugeAnalysis.TorusTrajectory

/-- The flat torus is connected. -/
instance connectedSpace_flatTorus : ConnectedSpace (FlatTorus 3) :=
  inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))

/-- The derivatives in time of a decaying section tend to zero in square mean. -/
theorem tendsto_norm_of_mem_sections {u : PairPath (FlatTorus 3)} (hu : u ∈ sections torusModel)
    {v : ℝ → PairFields torusModel} {j : ℕ} (hv : ∀ t, toPair (v t) = timeDeriv^[j] u t)
    {l : Filter ℝ} (hl : l = atBot ∨ l = atTop) : Tendsto (fun t => ‖v t‖) l (𝓝 0) := by
  obtain ⟨δ, hδ, hbd⟩ := hu.2.2.2
  obtain ⟨C, hC⟩ := hbd j []
  obtain ⟨K, -, hK⟩ := exists_norm_le_of_bound torusModel
  refine squeeze_zero (fun t => norm_nonneg _)
    (fun t => hK (v t) (C * Real.exp (-δ * |t|)) fun x => by
      rw [hv]
      exact hC t trivial x) ?_
  have habs : Tendsto (fun t : ℝ => |t|) l atTop := by
    rcases hl with rfl | rfl
    exacts [tendsto_abs_atBot_atTop, tendsto_abs_atTop_atTop]
  simpa using ((((Real.tendsto_exp_atBot.comp (habs.const_mul_atTop_of_neg
    (by linarith : -δ < 0))).const_mul C).abs).const_mul K)

variable {P : PerturbationFamily torusModel} {π : P.Element}

/-- A decaying solution along the diagonal vanishes, where for the linearised equation its trace
part does at the time zero. -/
theorem eq_zero_of_section (h : IsAxisPerturbation P π) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {u : smoothPaths (FlatTorus 3)} (hu : (u : PairPath (FlatTorus 3)) ∈ sections torusModel)
    (hd : ∀ t, timeDeriv (u : PairPath (FlatTorus 3)) t =
      σ • hessian P π (diagPath t) ((u : PairPath (FlatTorus 3)) t))
    (h0 : σ = 1 → ⟪constField traceVec, smoothField torusModel u 0⟫ = 0) :
    ∀ t, smoothField torusModel u t = 0 := by
  set w := smoothField torusModel u
  set H := fun t => hessianEnd P π (isConnection_diagForm (diagProfile t)) (w t)
  have he : (fun t => toPair (w t)) = (u : PairPath (FlatTorus 3)) :=
    funext fun t => toPair_smoothField (e := torusModel) u t
  have hw : IsSmoothPairPath fun t => toPair (w t) := by
    rw [he]
    exact u.2.1
  have hd' : ∀ t, timeDeriv (fun t => toPair (w t)) t = toPair (σ • H t) := fun t => by
    rw [he, hd, map_smul, toPair_hessianEnd, congrFun he t]
    rfl
  have hlim : ∀ l : Filter ℝ, l = atBot ∨ l = atTop → Tendsto (fun t => ‖w t‖) l (𝓝 0) :=
    fun l hl => tendsto_norm_of_mem_sections hu (j := 0) (congrFun he) hl
  refine eq_zero_of_isMeanZero_path h hσ
    (fun t => ⟨(diagProfile_mem t).1.le, (diagProfile_mem t).2.le⟩) hw hd'
    (fun t => isMeanZero_of_decaying h hσ hw hd' hlim h0 t) fun l hl => ⟨hlim l hl, ?_⟩
  refine (tendsto_norm_of_mem_sections hu (j := 1) (v := fun t => σ • H t) (fun t => by
    rw [← hd' t, he]; rfl) hl).congr fun t => ?_
  rcases hσ with rfl | rfl <;> simp [H]

/-- The velocity solves the linearised equation. -/
theorem linearizedOperator_velocity_diagPath (h : IsAxisPerturbation P π) :
    linearizedOperator P π diagPath (velocity diagPath) = 0 :=
  linearizedOperator_velocity (isFlowLine_diagPath h)

/-- **The kernel is the line of the velocity.** -/
theorem exists_eq_smul_velocity (h : IsAxisPerturbation P π) {u : PairPath (FlatTorus 3)}
    (hu : u ∈ sections torusModel) (h0 : linearizedOperator P π diagPath u = 0) :
    ∃ c : ℝ, u = c • velocity diagPath := by
  have hv := velocity_diagPath_mem
  let V : smoothPaths (FlatTorus 3) := ⟨velocity diagPath, ⟨hv.1, hv.2.1⟩, hv.2.2.1⟩
  let U : smoothPaths (FlatTorus 3) := ⟨u, ⟨hu.1, hu.2.1⟩, hu.2.2.1⟩
  set m : smoothPaths (FlatTorus 3) → ℝ := fun W =>
    ⟪constField traceVec, smoothField torusModel W 0⟫
  have hV0 : m V ≠ 0 := fun hm => velocity_diagPath_ne_zero <| funext fun t => by
    have h1 := congrFun (linearizedOperator_velocity_diagPath h)
    have h2 := eq_zero_of_section h (σ := 1) (Or.inl rfl) (u := V) hv
      (fun t => by rw [one_smul]; exact sub_eq_zero.1 (h1 t)) (fun _ => hm) t
    show (V : PairPath (FlatTorus 3)) t = 0
    rw [← toPair_smoothField (e := torusModel) V t, h2, map_zero]
  refine ⟨m U / m V, ?_⟩
  have hW : ((U - (m U / m V) • V : smoothPaths (FlatTorus 3)) : PairPath (FlatTorus 3)) ∈
      sections torusModel := by
    rw [← coe_sectionsSubmodule, SetLike.mem_coe]
    exact Submodule.sub_mem _ ((Set.ext_iff.1 coe_sectionsSubmodule u).2 hu)
      (Submodule.smul_mem _ _ ((Set.ext_iff.1 coe_sectionsSubmodule _).2 hv))
  have hz := eq_zero_of_section h (σ := 1) (Or.inl rfl) hW (fun t => ?_) fun _ => ?_
  · funext t
    refine sub_eq_zero.1 ?_
    have := congrArg toPair (hz t)
    rw [toPair_smoothField, map_zero] at this
    exact this
  · rw [one_smul]
    have e1 := timeDeriv_add (v := (((-(m U / m V)) • V : smoothPaths (FlatTorus 3)) :
      PairPath (FlatTorus 3))) U.2.1 ((-(m U / m V)) • V).2.1
    have e2 : timeDeriv (((-(m U / m V)) • V : smoothPaths (FlatTorus 3)) :
        PairPath (FlatTorus 3)) t = (-(m U / m V)) • timeDeriv (velocity diagPath) t :=
      Prod.ext (funext fun x =>
          deriv_const_smul_field (-(m U / m V)) fun s => (velocity diagPath s).1 x)
        (funext fun a => funext fun x =>
          deriv_const_smul_field (-(m U / m V)) fun s => (velocity diagPath s).2 a x)
    have hsplit : ((U - (m U / m V) • V : smoothPaths (FlatTorus 3)) : PairPath (FlatTorus 3)) =
        (U : PairPath (FlatTorus 3)) + (((-(m U / m V)) • V : smoothPaths (FlatTorus 3)) :
          PairPath (FlatTorus 3)) := by
      simp [sub_eq_add_neg, neg_smul]
    rw [hsplit, e1, Pi.add_apply, e2, Pi.add_apply]
    have hu' : timeDeriv u t = hessian P π (diagPath t) (u t) := sub_eq_zero.1 (congrFun h0 t)
    have hv' : timeDeriv (velocity diagPath) t = hessian P π (diagPath t) (velocity diagPath t) :=
      sub_eq_zero.1 (congrFun (linearizedOperator_velocity_diagPath h) t)
    show timeDeriv u t + _ = hessian P π (diagPath t) (u t + (-(m U / m V)) • velocity diagPath t)
    have hA := isConnection_diagForm (diagProfile t)
    rw [show u t = toPair (smoothField torusModel U t) from (toPair_smoothField (e := torusModel) U t).symm,
      show velocity diagPath t = toPair (smoothField torusModel V t) from
        (toPair_smoothField (e := torusModel) V t).symm, ← map_smul, ← map_add,
      show diagPath t = diagForm (diagProfile t) from rfl,
      ← toPair_hessianEnd P π hA, map_add, map_smul, map_add, map_smul, toPair_hessianEnd,
      toPair_hessianEnd, toPair_smoothField, toPair_smoothField, hu', hv']
    rfl
  · simp only [m, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, inner_sub_right,
      real_inner_smul_right]
    exact sub_eq_zero.2 (div_mul_cancel₀ _ hV0).symm

/-- **The linearised operator is onto the decaying sections.** -/
theorem exists_linearizedOperator_diagPath_eq (h : IsAxisPerturbation P π) :
    ∀ w ∈ sections torusModel, ∃ u ∈ sections torusModel,
      linearizedOperator P π diagPath u = w := by
  have hf := isFlowLine_diagPath h
  have hα := isConnection_diagForm (1 / 16)
  have hβ := isConnection_diagForm (1 / 8)
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_velocityTerm P π hα hf.1
    (isBddPairPath_sub_of_isFlowLine hf hα hβ hα) (p := fun _ => 0) (q := 0)
    (fun j => isBddSmooth_const (0 : ℝ) j) (fun j => isBddSmooth_const (0 : ℝ) j)
  have hrate : ∃ κ > 0, ∃ C, 0 ≤ C ∧
      (∀ t : ℝ, 0 ≤ t → |(fun _ => (0 : ℝ)) t - 0| ≤ C * Real.exp (-κ * t)) ∧
      ∀ t : ℝ, t ≤ 0 → |(fun _ => (0 : ℝ)) t - 0| ≤ C * Real.exp (κ * t) :=
    ⟨1, one_pos, 0, le_rfl, fun t _ => by simp, fun t _ => by simp⟩
  have hdamp : ∃ p' : ℝ → ℝ, ∀ t, HasDerivAt (fun _ : ℝ => (0 : ℝ)) (p' t) t ∧ p' t ≤ 0 :=
    ⟨0, fun t => ⟨hasDerivAt_const t 0, le_rfl⟩⟩
  have hinj : ∀ {s : ℝ}, (s = 1 / 16 ∨ s = 1 / 8) →
      Function.Injective (shiftedHessianEnd P π (isConnection_diagForm s) 0 0) := fun hs => by
    simpa [shiftedHessianEnd] using injective_hessianEnd_diag h hs
  have hαn := isNondegenerate_diagForm h (s := 1 / 16) (.inl rfl)
  have hβn := isNondegenerate_diagForm h (s := 1 / 8) (.inr rfl)
  refine exists_section_velocity hf hα hβ hB hrate hαn hβn (hinj (.inl rfl)) (hinj (.inr rfl))
    (fun u t => ?_) fun f => exists_isWeak_of_adjoint_eq_zero hf hα hβ hB hrate hαn hβn hdamp
      (hinj (.inl rfl)) (hinj (.inr rfl)) (fun c hc hc1 hcd hcv _ => ?_) f
  · refine Eq.trans ?_ (toPair_velocityTerm_smoothField hf hα u t).symm
    rw [zero_smul]
    exact (sub_zero _).symm
  · refine eq_zero_of_section h (Or.inr rfl) hc (fun t => ?_) (fun h1 => by norm_num at h1)
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · rw [show ((-1 : ℝ) • hessian P π (diagPath t) ((c : PairPath (FlatTorus 3)) t)).1 x =
        (-1 : ℝ) • (covAdjoint torusModel (diagPath t) ((c : PairPath (FlatTorus 3)) t).2 x + 0)
        from rfl, hcd t]
      simp [timeDeriv, hc1]
    · rw [show (timeDeriv (c : PairPath (FlatTorus 3)) t).2 a x =
        formVelocity (fun s => ((c : PairPath (FlatTorus 3)) s).2) t a x from rfl, hcv]
      have h0 : covDeriv torusModel (diagPath t) (0 : FlatTorus 3 → ℍ[ℝ]) a x = 0 := by
        simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
          Ring.lie_def]
        exact add_zero _
      simp [hessian, extendedHessian, hc1, h0]

/-- **The trajectory has index one.** -/
theorem hasIndexOne_diagPath (h : IsAxisPerturbation P π) : HasIndexOne P π diagPath := by
  refine ⟨0, fun _ => velocity diagPath, Fin.elim0,
    (linearIndependent_unique_iff (v := fun _ : Fin 1 => velocity diagPath)).2
      velocity_diagPath_ne_zero,
    fun _ => ⟨velocity_diagPath_mem, linearizedOperator_velocity_diagPath h⟩, fun u hu hu0 => ?_,
    fun j => j.elim0, fun w hw => ?_⟩
  · obtain ⟨c, rfl⟩ := exists_eq_smul_velocity h hu hu0
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)
  · obtain ⟨u, hu, hLu⟩ := exists_linearizedOperator_diagPath_eq h w hw
    exact ⟨Fin.elim0, ⟨u, hu, by simpa using hLu⟩, fun c _ => funext fun j => j.elim0⟩

/-- **The trajectory is regular.** -/
theorem isRegular_diagPath (h : IsAxisPerturbation P π) : IsRegular P π diagPath := fun w hw =>
  let ⟨u, hu, hLu⟩ := exists_linearizedOperator_diagPath_eq h w hw
  ⟨u, hu, fun t => congrArg Prod.snd (congrFun hLu t)⟩

end GaugeAnalysis.TorusTrajectory

end
