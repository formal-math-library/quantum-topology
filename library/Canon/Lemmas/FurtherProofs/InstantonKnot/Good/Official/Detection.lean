/-
Cylinder functions off a knot which detect the obstructions along trajectories.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.OffKnot
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Combination
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.GaugeObstruction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.InstantonTrajectory
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Invariance
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.ObstructionDecay
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.Obstruction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Trajectory
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TrajectoryEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.CountableTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Regular

/-!
# Detection of obstructions

An obstruction of the linearised equation at an instanton is a path of one-forms which solves the
adjoint equation and decays exponentially.  It is seen by a cylinder function whose loops avoid a
given knot and which vanishes near given critical connections.  So these functions make the
linearised equation onto.

## Main results

* `FurtherProofs.InstantonKnot.Official.isRegularWith_of_isTrajectory`: trajectories.
* `FurtherProofs.InstantonKnot.Official.isRegularWith_of_allAvoid`: instantons.
-/

open scoped Manifold ContDiff Topology Quaternion NNReal RealInnerProductSpace
open Set Manifold MeasureTheory InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open InstantonFloer.Closed (OrientedFrame)
open InstantonFloer.Admissible (IsTransverseCurve)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {θ : M → ℂ} {w K : Set M}
  {o : Manifold.Orientation (𝓡 3) M}
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A} {g : BifoldMetric A}
  {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)} {B : FrameOneForm A}
  {hB : P.IsConnection B} {π : InstantonWeb.Perturbation A univ w}
  {L : SpinLift P (univ \ (∅ ∪ w))} {S : SliceTerm (quaternionBundle (I := 𝓡 3) g ho hA hB)}
  {X Y : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

omit [ConnectedSpace M] in
/-- A trajectory with energy is never at a critical connection. -/
private theorem notMem_criticalSet (hS : IsTermOf g ho hA π L hB S) (h : S.IsTrajectory X Y a)
    (h0 : ∫ t, (quaternionBundle (I := 𝓡 3) g ho hA hB).sliceEnergy (pathForm a) t ≠ 0) (t : ℝ) :
    B + ofForm (I := 𝓡 3) g ho hA P (a t) ∉ criticalForms g π L := by
  intro hc
  have h1 : (fun s => B + ofForm (I := 𝓡 3) g ho hA P (a s)) =
      fun _ => B + ofForm (I := 𝓡 3) g ho hA P (a t) :=
    (isGradientPath_of_isFlowLine (isFlowLine_of_isTrajectory g ho hA hB hS h)).eq_of_eq ho
      (t₀ := t) (⟨fun _ => hc.1, fun i μ => ((hc.1.1 i μ).comp contDiff_snd.contDiffOn fun q hq =>
        hq.2), fun s i μ x hx => by
          rw [deriv_const, zero_add]
          exact congrFun (hc.2 i x hx) μ⟩ : IsGradientPath g π L _) rfl
  refine h0 (integral_eq_zero_of_ae (.of_forall fun s => ?_))
  have h2 := h.isFlowLine.isConnectionPath.isConnection s
  have h3 : S.IsCritical (a s) := by
    have h4 := (isCritical_toForm_iff g ho hA hB hS hc.1).2 hc
    rwa [← congrFun h1 s, add_sub_cancel_left, toForm_ofForm g ho hA P h2.2] at h4
  refine (h.isFlowLine.isSolutionOn.sliceEnergy_eq (mem_univ s)).trans
    (integral_eq_zero_of_ae (.of_forall fun y => ?_))
  have h4 : timeSlice (pathForm a) s = a s := rfl
  beta_reduce
  rw [h4, (S.isCritical_iff.1 h3).2 y, norm_zero, sq, mul_zero]
  rfl

/-- **Detection along trajectories**, by cylinder functions which vanish near a compact set of
connections in other classes. -/
theorem isRegularWith_of_isTrajectory (e : OrientedFrame o)
    (hK : IsTransverseCurve (𝓡 3) θ (w ∪ K)) (hπ : AllAvoid π K) (hS : IsTermOf g ho hA π L hB S)
    (hr : S.IsRegular) (h : S.IsTrajectory X Y a)
    (h0 : ∫ t, (quaternionBundle (I := 𝓡 3) g ho hA hB).sliceEnergy (pathForm a) t ≠ 0)
    {Γ : Set (FrameOneForm A)} (hΓ : IsCompactUpToIso g L Γ) (hΓ' : ∀ γ ∈ Γ, P.IsConnection γ)
    (hΓa : ∀ t, ∀ γ ∈ Γ, ∀ τ, P.IsBundleIso P τ → L.IsCompatible L (univ \ (∅ ∪ w)) τ →
      ¬ InstantonWeb.Carries τ (B + ofForm (I := 𝓡 3) g ho hA P (a t)) γ) :
    S.IsRegularWith {R | R.IsSmoothTerm ∧ ∃ D, Avoids D K ∧ VanishesNear g L Γ D ∧
      IsTermOf g ho hA [(1, D)] L hB R} (pathForm a) := by
  intro ψ hψ hR
  by_contra hψ0
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hc := SliceTerm.isConnection_of_isObstruction hψ
  have ha := h.isFlowLine.isConnectionPath
  obtain ⟨δ, hδ, hd⟩ := (h.hasNondegenerateEnds hE hr).exists_orderSize_obstruction_le ha hψ
  have h1 := h.isFlowLine.isSolutionOn.apply_zero_eq_zero (h.exists_norm_le hE) hψ
  have hC := isFlowLine_of_isTrajectory g ho hA hB hS h
  have hCa (t : ℝ) : toForm (I := 𝓡 3) g ho hA (B + ofForm (I := 𝓡 3) g ho hA P (a t) - B) =
      a t := by
    rw [add_sub_cancel_left, toForm_ofForm g ho hA P (ha.isConnection t).2]
  have heq (t : ℝ) (i : A.Index) (x : Coord 3) (hx : x ∈ A.domain i) :=
    equation_of_isObstruction hS hC.1 hC.2.1 (by simpa only [hCa] using hψ) h1 t hx
  have hψt (t : ℝ) : toForm (I := 𝓡 3) g ho hA (ofForm (I := 𝓡 3) g ho hA P (timeSlice ψ t)) =
      timeSlice ψ t := toForm_ofForm g ho hA P fun y j => hc.2 (t, y) j.succ
  have hv0 : (fun t => ofForm (I := 𝓡 3) g ho hA P (timeSlice ψ t)) ≠ 0 := fun h2 =>
    hψ0 <| funext fun p => PiLp.ext <| Fin.cases (h1 p) fun i => by
      have h3 := hψt p.1
      rw [congrFun h2 p.1, Pi.zero_apply, ← sub_self (0 : FrameOneForm A), toForm_sub,
        sub_self] at h3
      exact (congrArg (fun b : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => b i) (congrFun h3 p.2)).symm
  have hcrit {Z : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hZ : S.IsCritical Z) :
      B + ofForm (I := 𝓡 3) g ho hA P Z ∈ criticalForms g π L := by
    rwa [← isCritical_toForm_iff g ho hA hB hS
      (isConnection_add hB (isOneForm_ofForm g ho hA hB hZ.1.1)), add_sub_cancel_left,
      toForm_ofForm g ho hA P hZ.1.2]
  have hX := (h.exists_orderSize_left_le hE).1
  obtain ⟨D, hDK, hD, hDΓ⟩ := exists_avoids_integral_deriv_eval_ne_zero e g ho hA hK hπ hC
    (hcrit hX) (hcrit (h.exists_orderSize_right_le hE).1) (notMem_criticalSet hS h h0)
    (hasNoParallel_of_isFlowLine ho hC (hasNoParallel_of_isTest g ho hA hB (hcrit hX).1
      fun φ hφ h2 => hr.eq_zero_of_covForm hX hφ (by
        rwa [add_sub_cancel_left, toForm_ofForm g ho hA P hX.1.2] at h2)))
    (mem_cylinderSections_timeSlice hc hδ hd) (fun t i x hx => (heq t i x hx).1)
    (fun t i μ x hx => (heq t i x hx).2 μ) hv0 hΓ hΓ' hΓa
  obtain ⟨R, ⟨hRs, -⟩, hRD⟩ := exists_isSmoothTerm (I := 𝓡 3) g ho hA [(1, D)] L hB
  have h2 := hR R ⟨hRs, D, hDK, hDΓ, hRD⟩
  obtain ⟨κ, hκ⟩ := hd 0
  rw [R.integral_inner_line ha.isConnection_pathForm hc hδ (K := κ) fun p => ?_] at h2
  · refine hD (Eq.trans (integral_congr_ae (.of_forall fun t => ?_))
      ((integral_const_mul (4 : ℝ) _).trans ((congrArg (4 * ·) h2).trans (mul_zero 4))))
    have h3 := (hasDerivAt_eval_line (I := 𝓡 3) g ho hA [(1, D)] L hB (hC.1 t)
      (isOneForm_ofForm g ho hA hB (hc.isConnectionPath_timeSlice.isConnection t).1)).deriv
    simp only [eval_singleton] at h3
    refine h3.trans ?_
    rw [← hRD _ (hC.1 t), hCa, hψt]
    rfl
  · have h3 := hκ p
    rw [MetricBundle.orderSize_zero, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul κ.coe_nonneg, ← ofReal_norm,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    exact h3

/-- **Detection.**  At an instanton with energy the linearised equation is onto together with the
cylinder functions whose loops avoid a given knot and which vanish near given critical
connections. -/
theorem isRegularWith_of_allAvoid (e : OrientedFrame o) (hK : IsTransverseCurve (𝓡 3) θ (w ∪ K))
    (hπ : AllAvoid π K) (hS : IsTermOf g ho hA π L hB S) (hr : S.IsRegular)
    {Γ : Finset (FrameOneForm A)} (hΓ : ∀ γ ∈ Γ, γ ∈ criticalForms g π L)
    {A' : ℝ × M → FurtherProofs.PropertyP.FormSpace} (hA' : S.IsInstanton A')
    (h0 : ∫ t, (quaternionBundle (I := 𝓡 3) g ho hA hB).sliceEnergy A' t ≠ 0) :
    S.IsRegularWith {R | R.IsSmoothTerm ∧ ∃ D : CylinderDatum A univ w, Avoids D K ∧
      VanishesNear g L Γ D ∧ IsTermOf g ho hA [(1, D)] L hB R} A' := by
  obtain ⟨X, Y, a, ha, u, hu, h1⟩ := hA'.exists_isTrajectory finrank_euclideanSpace_fin hr
  rw [← SliceTerm.isRegularWith_gaugeTransform_iff hA'.isConnection hu, h1]
  have h2 : ∫ t, (quaternionBundle (I := 𝓡 3) g ho hA hB).sliceEnergy (pathForm a) t ≠ 0 := by
    simpa only [← h1, hA'.sliceEnergy_gaugeTransform hu (mem_univ _)] using h0
  exact isRegularWith_of_isTrajectory e hK hπ hS hr ha h2
    (isCompactUpToIso_of_finite Γ.finite_toSet) (fun γ hγ => (hΓ γ hγ).1) fun t γ hγ τ hτ hL hc =>
      notMem_criticalSet hS ha h2 t ((isGradientPath_of_isFlowLine
        (isFlowLine_of_isTrajectory g ho hA hB hS ha)).mem_criticalSet hτ hL (hΓ γ hγ) hc)

end FurtherProofs.InstantonKnot.Official
