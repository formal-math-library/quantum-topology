/-
Cylinder functions over a trivialised part of an orbifold make all instantons regular.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Instantons
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideTrajectories
import Canon.Lemmas.FurtherProofs.Orbifold.Good.DirectionCongr
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Terms

/-!
# Cylinder functions in a trivialisation make instantons regular

Let the critical connections of a perturbed Chern-Simons function over an orbifold be
non-degenerate.  Non-negative cylinder functions over a trivialised part which vanish near them
detect the obstructions along the trajectories.  So countably many of them make all instantons
regular.

## Main definition

* `SliceTerm.IsNonnegDirection S R`: the function of `R` is non-negative and vanishes near the
  critical connections of `S`.

## Main results

* `QuaternionBundle.Trivialization.IsWide.exists_isDirection`: one obstruction.
* `QuaternionBundle.Trivialization.IsWide.exists_isRegularWith_range`: all instantons.
-/

open scoped Manifold ContDiff Topology Quaternion NNReal RealInnerProductSpace
open Set Filter Manifold MeasureTheory TopologicalSpace
open InstantonFloer.Closed (CylinderData OrientedFrame Form)
open FurtherProofs.InstantonKnot (pathForm pathVelocity timeSlice)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [IsNearlyDouble (𝓡 3) X]
  [T2Space X] [CompactSpace X] [SecondCountableTopology X] [ConnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame (𝓡 3) X 3} {U : Opens (RegularPart (𝓡 3) X)}
  {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {F : QuaternionBundle T}
  {V : F.Trivialization e} {S : SliceTerm F}

/-- The term `R` vanishes near the critical connections of `S`.  Its function is non-negative, and
zero at these connections. -/
structure SliceTerm.IsNonnegDirection (S R : SliceTerm F) : Prop extends S.IsDirection R where
  function_nonneg {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} : F.IsConnection a → 0 ≤ R.function a
  function_eq_zero {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} : S.IsCritical a → R.function a = 0

omit [IsNearlyDouble (𝓡 3) X] in
/-- **Obstructions along trajectories** are detected by non-negative cylinder functions which vanish
near the critical connections. -/
theorem QuaternionBundle.Trivialization.IsWide.exists_isDirection (h : V.IsWide) (hS : S.IsRegular)
    {α β : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : S.IsTrajectory α β a) {ψ : ℝ × X → FormSpace} (hψ : S.line.IsObstruction (pathForm a) ψ)
    (hψ0 : ψ ≠ 0) : ∃ (D : CylinderData U) (R : SliceTerm F), S.IsNonnegDirection R ∧
      (∀ b, F.IsConnection b → R.function b = D.eval e (V.connection b)) ∧
        ∫ p, ⟪ψ p, R.line.toFun (pathForm a) p⟫ ∂T.cylinder.volume ≠ 0 := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hc := SliceTerm.isConnection_of_isObstruction hψ
  have hac := ha.isFlowLine.isConnectionPath
  have hw := hc.isConnectionPath_timeSlice
  obtain ⟨δ, hδ, κ, hκ⟩ := ha.exists_norm_obstruction_le hE hS hψ
  have h1 := ha.isFlowLine.isSolutionOn.apply_zero_eq_zero (ha.exists_norm_le hE) hψ
  have hne : ∃ t, a t ≠ a 0 := by
    by_contra! hne
    obtain ⟨b, rfl⟩ : ∃ b, a = fun _ => b := ⟨a 0, funext hne⟩
    exact hψ0 (SliceTerm.eq_zero_of_isObstruction_const (hac.isConnection 0) hψ hδ hκ)
  obtain ⟨Γ, hΓ, hΓS, hΓc⟩ := hS.exists_finite_isCritical
  obtain ⟨hα, -⟩ := ha.exists_orderSize_left_le hE
  obtain ⟨hβ, -⟩ := ha.exists_orderSize_right_le hE
  obtain ⟨ε, hε, C, hC⟩ := ha.exists_velocity_le
  have hH (t : ℝ) (x : X) := congrArg Subtype.val (DFunLike.congr_fun
    (SliceTerm.hessian_path_of_isObstruction hac hψ hc t) x)
  have hw0 : timeSlice ψ ≠ 0 := fun h0 => hψ0 <| funext fun p => PiLp.ext <| Fin.cases (h1 p)
    fun i => congrArg (fun w : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => w p.1 p.2 i) h0
  have hexp {c c' d d' : ℝ} (hc : c ≤ c') (hd : d' ≤ d) (hc0 : 0 ≤ c') (t : ℝ) :
      c * Real.exp (-d * |t|) ≤ c' * Real.exp (-d' * |t|) := by
    refine mul_le_mul hc (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hc0
    nlinarith [abs_nonneg t]
  have hv (t : ℝ) (x : X) :
      ‖pathVelocity a t x‖ ≤ max C κ * Real.exp (-min ε δ * |t|) :=
    (hC t x).trans (hexp (le_max_left _ _) (min_le_left _ _) (κ.2.trans (le_max_right _ _)) t)
  have hb (t : ℝ) (x : X) :
      ‖timeSlice ψ t x‖ ≤ max C κ * Real.exp (-min ε δ * |t|) := by
    refine le_trans ?_ ((hκ (t, x)).trans (hexp (le_max_right _ _) (min_le_right _ _)
      (κ.2.trans (le_max_right _ _)) t))
    exact InstantonKnot.norm_tailForm_le (ψ (t, x))
  have hpair (t : ℝ) (x : X) : HasDerivAt (fun s => (hc.pair (s, x)).1)
      (S.hessian (hac.isConnection t) (hc.isSmooth_pair.path t) x).1 t :=
    ((InstantonKnot.pairsIn InstantonKnot.imaginary
      (InstantonKnot.valuesIn 3 InstantonKnot.imaginary)).subtypeL.hasFDerivAt.comp_hasDerivAt t
        (MetricBundle.hasDerivAt_cylinder (hc.isSmooth_pair.isDiffAt (t, x)))).congr_deriv
          (hH t x).symm
  have hdiv (t : ℝ) : F.covDivergence (a t) (timeSlice ψ t) = 0 := funext fun x => by
    have h2 := (WithLp.fstL 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt t
      (hpair t x)
    have h3 : (WithLp.fstL 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) ∘ fun s => (hc.pair (s, x)).1) =
      fun _ => 0 := funext fun s => h1 (s, x)
    rw [h3] at h2
    have h4 : F.covDivergence (a t) (timeSlice ψ t) x + 0 = 0 :=
      (congrArg (· + 0) (QuaternionBundle.hessian_fst (hac.isConnection t).1
        (hc.isSmooth_pair.path t) x).symm).trans (h2.unique (hasDerivAt_const t (0 : ℍ[ℝ])))
    rwa [add_zero] at h4
  have heq (t : ℝ) (x : X) : HasDerivAt (fun s => timeSlice ψ s x) (WithLp.toLp 2 fun i =>
      F.covExtDeriv (a t) (timeSlice ψ t) (i + 1) (i + 2) x +
        S.deriv (a t) (timeSlice ψ t) x i) t := by
    refine ((WithLp.sndL 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt t
      (hpair t x)).congr_deriv (PiLp.ext fun i => ?_)
    refine (congrArg (· + S.deriv (a t) (timeSlice ψ t) x i) (QuaternionBundle.hessian_snd
      (hac.isConnection t).1 (hc.isSmooth_pair.path t) x i)).trans ?_
    have h2 : (fun y => (hc.isSmooth_pair.path t y).1.fst) = 0 := funext fun y => h1 (t, y)
    have h3 : F.covForm (a t) (fun y => (hc.isSmooth_pair.path t y).1.fst) x i = 0 := by
      rw [h2, QuaternionBundle.covForm_eq_zero_of_notMem_tsupport _ (by simp)]
      rfl
    rw [h3, sub_zero]
    rfl
  obtain ⟨D, hD0, hD, hDΓ⟩ := h.exists_integral_deriv_eval_ne_zero ha.isFlowLine hne hα hβ
    ha.tendsto_atBot ha.tendsto_atTop (lt_min hε hδ) hv
    (fun f hf hf' => hS.eq_zero_of_covForm hα ⟨hf, .of_compactSpace f, hf'⟩) hw hb hdiv heq hw0
    hΓ hΓS
  obtain ⟨R, ⟨hR, -⟩, hRD⟩ := V.exists_sliceTerm D
  refine ⟨D, R, ⟨SliceTerm.isDirection_of_function_eq_zero hΓ hΓc hR fun γ hγ => ?_,
    fun hb => (hD0 _ hb).trans_eq (hRD _ hb).symm, fun {b} hb => ?_⟩, hRD, ?_⟩
  · obtain ⟨ε, hε, h2⟩ := hDΓ γ hγ
    exact ⟨ε, hε, fun b hb hbγ => (hRD b hb).trans (h2 b hb hbγ)⟩
  · obtain ⟨_, hγ, u, hu, rfl⟩ := hΓc b hb
    obtain ⟨ε, hε, h2⟩ := hDΓ _ hγ
    rw [← R.function_gaugeTransform hb.1 hu, hRD _ (hb.1.gaugeTransform hu)]
    exact h2 _ (hb.1.gaugeTransform hu) fun x => by simpa using hε.le
  rw [R.integral_inner_line hac.isConnection_pathForm hc hδ hκ]
  refine ne_of_eq_of_ne (integral_congr_ae (.of_forall fun t => ?_)) hD
  have h2 := R.hasDerivAt_function 0 ((hac.isConnection t).line (hw.isConnection t))
  have h3 (y : X) : deriv (fun s : ℝ => (a t + s • timeSlice ψ t) y) 0 = timeSlice ψ t y :=
    (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).deriv.trans (one_smul ℝ _)
  have h4 (s : ℝ) : R.function (a t + s • timeSlice ψ t) =
      D.eval e (V.connection (a t) + s • V.form (timeSlice ψ t)) :=
    (hRD _ (((hac.isConnection t).line (hw.isConnection t)).isConnection s)).trans
      (congrArg (D.eval e) (V.connection_add_smul _ _ _))
  simp only [h3, h4, zero_smul, add_zero] at h2
  exact h2.deriv.symm

/-- **A sequence of non-negative cylinder functions** which vanish near the critical connections
makes the linearised equation onto at the instantons of all perturbations with these critical
connections. -/
theorem QuaternionBundle.Trivialization.IsWide.exists_isRegularWith_range (h : V.IsWide)
    (hS : S.IsRegular) :
    ∃ (D : ℕ → CylinderData U) (R : ℕ → SliceTerm F),
      (∀ i, S.IsNonnegDirection (R i) ∧
        ∀ a, F.IsConnection a → (R i).function a = (D i).eval e (V.connection a)) ∧
      ∀ S' : SliceTerm F, S'.IsSmoothTerm → S'.IsRegular → (∀ Y, S'.IsCritical Y ↔ S.IsCritical Y) →
        ∀ A, S'.IsInstanton A → S'.IsRegularWith (range R) A := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  let 𝓢 : Set (SliceTerm F) := {R | S.IsNonnegDirection R ∧ ∃ D : CylinderData U,
    ∀ a, F.IsConnection a → R.function a = D.eval e (V.connection a)}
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
    · exact ⟨hR.toIsDirection.congr fun Y => (hc Y).symm, hR.function_nonneg,
        fun ha => hR.function_eq_zero ((hc _).2 ha)⟩
  obtain ⟨𝓣, h𝓣, hc, hC⟩ := SliceTerm.exists_countable_line hC
  obtain ⟨R₀, hR₀⟩ : 𝓢.Nonempty := by
    obtain ⟨Γ, hΓ, -, hΓc⟩ := hS.exists_finite_isCritical
    obtain ⟨R, ⟨hR, -⟩, hRD⟩ := V.exists_sliceTerm (InstantonFloer.Closed.loopFreeData 0)
    have h0 (b) (hb : F.IsConnection b) : R.function b = 0 := by
      simp [hRD b hb, CylinderData.eval, InstantonFloer.Closed.loopFreeData]
    exact ⟨R, ⟨SliceTerm.isDirection_of_function_eq_zero hΓ hΓc hR fun γ _ =>
      ⟨1, one_pos, fun b hb _ => h0 b hb⟩, fun hb => (h0 _ hb).ge, fun hb => h0 _ hb.1⟩, _, hRD⟩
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
