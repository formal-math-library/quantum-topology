/-
Cylinder functions over a part of an orbifold make all instantons regular.
-/
import Canon.Lemmas.InstantonFloer.ConstantFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.CylinderTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Direction
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.ObstructionPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Trajectories
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.CylinderTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Good.InstantonTrajectory
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Invariance

/-!
# Cylinder functions which detect all obstructions

Cylinder functions over a part of a closed orbifold which vanish near the critical connections
detect the obstructions of the linearised equation along each trajectory.  Countably many of these
functions are enough for all instantons of all perturbations with the same critical connections.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.exists_isDirection`: trajectories.
* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.exists_isRegularWith_range`: all instantons.
-/

open scoped Manifold Quaternion RealInnerProductSpace
open Set MeasureTheory TopologicalSpace
open InstantonFloer.Closed (CylinderData OrientedFrame Form)
open FurtherProofs.InstantonKnot (pathForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [IsNearlyDouble (𝓡 3) X]
  [T2Space X] [CompactSpace X] [SecondCountableTopology X] [ConnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame (𝓡 3) X 3} {U : Opens (RegularPart (𝓡 3) X)}
  {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {F : QuaternionBundle T} {A₀ : Form U}
  {S : SliceTerm F}

omit [IsNearlyDouble (𝓡 3) X] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
  [ConnectedSpace X] in
/-- The derivative of a cylinder function at a connection. -/
theorem SliceTerm.deriv_eval_eq {R : SliceTerm F} {D : CylinderData U}
    (h : ∀ b, F.IsConnection b → R.function b = D.eval e (A₀ + onPart U b))
    {a w : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnection a) (hw : F.IsConnection w) :
    deriv (fun s : ℝ => D.eval e (A₀ + onPart U a + s • onPart U w)) 0 =
      ∫ x, ⟪R.toFun a x, w x⟫ ∂T.volume := by
  rw [← R.deriv_function_line ha hw]
  exact congrArg (deriv · 0) (funext fun s => ((h _ ((ha.line hw).isConnection s)).trans
    (congrArg (D.eval e) (add_assoc _ _ _).symm)).symm)

/-- **Obstructions along trajectories** are detected by cylinder functions which vanish near the
critical connections. -/
theorem QuaternionBundle.IsPart.exists_isDirection (h : F.IsPart e A₀) (hS : S.IsRegular)
    {α β : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : S.IsTrajectory α β a) {ψ : ℝ × X → FormSpace} (hψ : S.line.IsObstruction (pathForm a) ψ)
    (hψ0 : ψ ≠ 0) : ∃ (D : CylinderData U) (R : SliceTerm F), S.IsDirection R ∧
      (∀ b, F.IsConnection b → R.function b = D.eval e (A₀ + onPart U b)) ∧
        ∫ p, ⟪ψ p, R.line.toFun (pathForm a) p⟫ ∂T.cylinder.volume ≠ 0 := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hac := ha.isFlowLine.isConnectionPath
  have hw := (SliceTerm.isConnection_of_isObstruction hψ).isConnectionPath_timeSlice
  have hd := ha.hasDerivAt_obstruction hE hψ
  obtain ⟨hw0, hne, C, δ, hδ, hv, hb⟩ := ha.exists_velocity_obstruction_le hE hS hψ hψ0
  obtain ⟨Γ, hΓ, hΓS, hΓc⟩ := hS.exists_finite_isCritical
  obtain ⟨hα, -⟩ := ha.exists_orderSize_left_le hE
  obtain ⟨hβ, -⟩ := ha.exists_orderSize_right_le hE
  obtain ⟨D, hD, hDΓ⟩ := h.exists_integral_deriv_eval_ne_zero ha.isFlowLine hne hα hβ
    ha.tendsto_atBot ha.tendsto_atTop hδ hv
    (fun f hf hf' => hS.eq_zero_of_covForm hα ⟨hf, .of_compactSpace f, hf'⟩) hw hb
    (fun t => (hd t).1) (fun t => (hd t).2) hw0 hΓ hΓS
  obtain ⟨R, ⟨hR, -⟩, hRD⟩ := h.exists_sliceTerm D
  refine ⟨D, R, SliceTerm.isDirection_of_function_eq_zero hΓ hΓc hR fun γ hγ => ?_, hRD, ?_⟩
  · obtain ⟨ε, hε, h2⟩ := hDΓ γ hγ
    exact ⟨ε, hε, fun b hb hbγ => (hRD b hb).trans (h2 b hb hbγ)⟩
  rw [ha.integral_inner_obstruction hE hS hψ]
  refine ne_of_eq_of_ne (integral_congr_ae (.of_forall fun t =>
    congrArg (deriv · 0) (funext fun s => ?_))) hD
  exact (hRD _ (((hac.isConnection t).line (hw.isConnection t)).isConnection s)).trans
    (congrArg (D.eval e) (add_assoc _ _ _).symm)

/-- **A sequence of cylinder functions** which vanish near the critical connections makes the
linearised equation onto at the instantons of all perturbations with these critical connections. -/
theorem QuaternionBundle.IsPart.exists_isRegularWith_range (h : F.IsPart e A₀) (hS : S.IsRegular) :
    ∃ (D : ℕ → CylinderData U) (R : ℕ → SliceTerm F),
      (∀ i, S.IsDirection (R i) ∧
        ∀ a, F.IsConnection a → (R i).function a = (D i).eval e (A₀ + onPart U a)) ∧
      ∀ S' : SliceTerm F, S'.IsSmoothTerm → S'.IsRegular → (∀ Y, S'.IsCritical Y ↔ S.IsCritical Y) →
        ∀ A, S'.IsInstanton A → S'.IsRegularWith (range R) A := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  let 𝓢 : Set (SliceTerm F) := {R | S.IsDirection R ∧ ∃ D : CylinderData U,
    ∀ a, F.IsConnection a → R.function a = D.eval e (A₀ + onPart U a)}
  let C : Set ((ℝ × X → FormSpace) × (ℝ × X → FormSpace)) := {z | z.2 ≠ 0 ∧
    ∃ (S' : SliceTerm F) (α β : _) (a : _), S'.IsRegular ∧
      (∀ Y, S'.IsCritical Y ↔ S.IsCritical Y) ∧ S'.IsTrajectory α β a ∧ z.1 = pathForm a ∧
        S'.line.IsObstruction z.1 z.2}
  have hC : ∀ z ∈ C, F.cylinder.IsConnection z.1 ∧ F.cylinder.IsConnection z.2 ∧
      Integrable (fun p => ‖z.2 p‖) T.cylinder.volume ∧
        ∃ R ∈ 𝓢, ∫ p, ⟪z.2 p, R.line.toFun z.1 p⟫ ∂T.cylinder.volume ≠ 0 := by
    rintro ⟨A, ψ⟩ ⟨hψ0, S', α, β, a, hS', hc, ha, rfl, hψ⟩
    obtain ⟨D, R, hR, hRD, hne⟩ := h.exists_isDirection hS' ha hψ hψ0
    refine ⟨ha.isFlowLine.isConnectionPath.isConnection_pathForm,
      SliceTerm.isConnection_of_isObstruction hψ, ?_, R, ⟨?_, D, hRD⟩, hne⟩
    · obtain ⟨δ, hδ, κ, hκ⟩ := ha.exists_norm_obstruction_le hE hS' hψ
      rw [MetricFrame.volume_cylinder]
      refine (((InstantonKnot.integrable_exp_neg_mul_abs hδ).const_mul κ).comp_fst T.volume).mono'
        ?_ (.of_forall fun p => (norm_norm _).trans_le (hκ p))
      exact hψ.isSmooth.continuous_norm.aestronglyMeasurable
    · exact ⟨hR.1, by simpa only [hc] using hR.2, by simpa only [hc] using hR.3⟩
  obtain ⟨𝓣, h𝓣, hc, hC⟩ := SliceTerm.exists_countable_line hC
  obtain ⟨R₀, hR₀⟩ : 𝓢.Nonempty := by
    obtain ⟨Γ, hΓ, -, hΓc⟩ := hS.exists_finite_isCritical
    obtain ⟨R, ⟨hR, -⟩, hRD⟩ := h.exists_sliceTerm (InstantonFloer.Closed.loopFreeData 0)
    refine ⟨R, SliceTerm.isDirection_of_function_eq_zero hΓ hΓc hR fun γ _ =>
      ⟨1, one_pos, fun b hb _ => (hRD b hb).trans ?_⟩, _, hRD⟩
    simp [CylinderData.eval, InstantonFloer.Closed.loopFreeData]
  obtain ⟨R, hR⟩ := (hc.insert R₀).exists_eq_range (insert_nonempty _ _)
  have hR' (i : ℕ) : R i ∈ 𝓢 := (insert_subset hR₀ h𝓣) (hR ▸ mem_range_self i)
  choose hR1 D hD using hR'
  refine ⟨D, R, fun i => ⟨hR1 i, hD i⟩, fun S' _ hS' hcr A hA => ?_⟩
  obtain ⟨α, β, a, ha, u, hu, h1⟩ := hA.exists_isTrajectory hE hS'
  rw [← SliceTerm.isRegularWith_gaugeTransform_iff hA.isConnection hu, h1]
  intro ψ hψ hψR
  by_contra hψ0
  obtain ⟨Q, hQ, hne⟩ := hC (pathForm a, ψ) ⟨hψ0, S', α, β, a, hS', hcr, ha, rfl, hψ⟩
  exact hne (hψR Q (hR ▸ mem_insert_of_mem R₀ hQ))

end FurtherProofs.Orbifold
