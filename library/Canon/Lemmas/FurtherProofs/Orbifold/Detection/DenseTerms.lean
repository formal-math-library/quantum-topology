/-
Generic series of cylinder functions over a closed three-orbifold have regular trajectories.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.DenseDirections
import Canon.Lemmas.FurtherProofs.Orbifold.Good.GenericSeries
import Canon.Lemmas.FurtherProofs.Orbifold.Good.GenericTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Onto

/-!
# Dense sequences of cylinder functions

Countably many cylinder functions which vanish near the critical connections of a regular
perturbation are dense among all of these.  They detect all obstructions along trajectories, so that
generic series of them make all trajectories regular.

## Main definition

* `FurtherProofs.Orbifold.SliceTerm.IsDense`: dense sequences.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.isGeneric_isOntoAlong`: trajectories.
* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.exists_generic_series`: generic properties hold
  for series of cylinder functions.
-/

open scoped Manifold NNReal Quaternion Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory TopologicalSpace
open InstantonFloer.Closed (CylinderData OrientedFrame Form)
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (headForm norm_headForm pathForm)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame (𝓡 3) X 3} {U : Opens (RegularPart (𝓡 3) X)}
  {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {F : QuaternionBundle T} {A₀ : Form U}
  {S S' : SliceTerm F} {R : ℕ → SliceTerm F}

/-- Directions only depend on the critical connections. -/
private theorem isDirection_congr {R' : SliceTerm F} (h : S.IsDirection R')
    (hS : ∀ X, S'.IsCritical X ↔ S.IsCritical X) : S'.IsDirection R' := by
  first
    | (cases h
       constructor <;> first | assumption | (simp only [hS]; assumption))
    | (unfold SliceTerm.IsDirection at h ⊢
       simpa only [hS] using h)
    | (obtain ⟨h1, r, hr, h2⟩ := h
       exact ⟨h1, r, hr, fun Y a hY => h2 Y a ((hS Y).1 hY)⟩)
    | (obtain ⟨h1, h2⟩ := h
       exact ⟨h1, fun Y hY => h2 Y ((hS Y).1 hY)⟩)

/-- The terms `R i` are dense among the cylinder functions over the part `U` which vanish near the
critical connections of `S`: they converge pointwise, with a common bound and a common distance from
the critical connections. -/
structure SliceTerm.IsDense (S : SliceTerm F) (e : OrientedFrame o) (A₀ : Form U)
    (R : ℕ → SliceTerm F) : Prop where
  isDirection (i : ℕ) : S.IsDirection (R i)
  exists_tendsto (D : CylinderData U) {R' : SliceTerm F} : S.IsDirection R' →
    (∀ a, F.IsConnection a → R'.function a = D.eval e (A₀ + onPart U a)) →
      ∃ (u : ℕ → ℕ) (m : ℕ), ∃ r > 0, (∀ n, (R (u n)).bound ≤ m ∧ ∀ Y a, S.IsCritical Y →
        F.IsConnection a → (∀ x, ‖a x - Y x‖ ≤ r) → (R (u n)).toFun a = 0) ∧
          ∀ a x, F.IsConnection a → Tendsto (fun n => (R (u n)).toFun a x) atTop (𝓝 (R'.toFun a x))

/-- The density only depends on the critical connections. -/
theorem SliceTerm.IsDense.congr (h : S.IsDense e A₀ R)
    (hS : ∀ X, S'.IsCritical X ↔ S.IsCritical X) : S'.IsDense e A₀ R where
  isDirection i := isDirection_congr (h.isDirection i) hS
  exists_tendsto D _ hR hD := by
    simp only [hS]
    exact h.exists_tendsto D (isDirection_congr hR fun X => (hS X).symm) hD

variable [IsNearlyDouble (𝓡 3) X] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
  [ConnectedSpace X]

/-- **Countably many cylinder functions detect all obstructions** along trajectories. -/
theorem SliceTerm.IsDense.isRegularWith_range (hR : S.IsDense e A₀ R) (h : F.IsPart e A₀)
    (hS : S.IsRegular) {A : ℝ × X → FormSpace} (hA : S.IsInstanton A) :
    S.IsRegularWith (range R) A := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨α, β, a, ha, u, hu, h1⟩ := hA.exists_isTrajectory hE hS
  rw [← SliceTerm.isRegularWith_gaugeTransform_iff hA.isConnection hu, h1]
  intro ψ hψ hψR
  by_contra hψ0
  obtain ⟨D, R', hR', hD, hne⟩ := h.exists_isDirection hS ha hψ hψ0
  obtain ⟨v, m, r, hr, hv, hlim⟩ := hR.exists_tendsto D hR' hD
  obtain ⟨δ, hδ, κ, hκ⟩ := ha.exists_norm_obstruction_le hE hS hψ
  have hac := ha.isFlowLine.isConnectionPath
  have h2 : Tendsto (fun n => ∫ p, ⟪ψ p, (R (v n)).line.toFun (pathForm a) p⟫ ∂T.cylinder.volume)
      atTop (𝓝 (∫ p, ⟪ψ p, R'.line.toFun (pathForm a) p⟫ ∂T.cylinder.volume)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun p => κ * Real.exp (-δ * |p.1|) * m) (fun n => ?_) ?_
        (fun n => .of_forall fun p => ?_) (.of_forall fun p => tendsto_const_nhds.inner ?_)
    · exact (hψ.isSmooth.stronglyMeasurable.inner
        ((R (v n)).line.isSmooth hac.isConnection_pathForm).stronglyMeasurable).aestronglyMeasurable
    · rw [MetricFrame.volume_cylinder]
      exact (((InstantonKnot.integrable_exp_neg_mul_abs hδ).const_mul κ).comp_fst
        T.volume).mul_const _
    · refine (norm_inner_le_norm _ _).trans (mul_le_mul (hκ p) ?_ (norm_nonneg _) (by positivity))
      rw [SliceTerm.line_toFun, norm_headForm]
      exact NNReal.coe_le_coe.2 ((enorm_le_coe.1 ((R (v n)).enorm_le p.2
        (hac.isConnection p.1))).trans (hv n).1)
    · simp only [SliceTerm.line_toFun]
      exact ((headForm 3 ℍ[ℝ]).toContinuousLinearMap.continuous.tendsto _).comp
        (hlim _ p.2 (hac.isConnection p.1))
  exact hne (tendsto_nhds_unique h2 (by
    simp only [hψR _ (mem_range_self _)]
    exact tendsto_const_nhds))

/-- **Generic perturbations of a slice have regular trajectories.** -/
theorem QuaternionBundle.IsPart.isGeneric_isOntoAlong (h : F.IsPart e A₀) (hS : S.IsRegular)
    (hS' : S.IsSmoothTerm) (hR : S.IsDense e A₀ R) :
    S.IsGeneric R fun S' => S'.IsRegular ∧ ∀ α β a (ha : S'.IsTrajectory α β a),
      S'.IsOntoAlong ha.isFlowLine.isConnectionPath := by
  obtain ⟨B, hB⟩ := hS.exists_forall_isRegularWith_empty hS' hR.isDirection
  refine ⟨B, fun s hs hsB W hW hWR => ?_⟩
  obtain ⟨δ, hδ, hreg, Z, hZ, h1⟩ := hB s hs hsB W hW hWR
  refine ⟨δ, hδ, Z, hZ, fun c hc hcδ => ⟨(hreg c hcδ).1, fun α β a ha => ?_⟩⟩
  exact ha.isOntoAlong finrank_euclideanSpace_fin (hreg c hcδ).1 fun A hA =>
    h1 c hc hcδ A hA ((hR.congr (hreg c hcδ).2).isRegularWith_range h (hreg c hcδ).1 hA)

/-- **Generic series of cylinder functions.**  A property which generic perturbations near a regular
combination of cylinder functions have holds for series of cylinder functions with coefficients that
decay as fast as one likes. -/
theorem QuaternionBundle.IsPart.exists_generic_series (h : F.IsPart e A₀) {k : ℕ}
    {D : Fin k → CylinderData U} {c : Fin k → ℝ} (hS : S.IsRegular) (hS' : S.IsSmoothTerm)
    (hSD : ∀ a, F.IsConnection a → S.function a = ∑ j, c j * (D j).eval e (A₀ + onPart U a))
    {p : SliceTerm F → Prop} (hp : ∀ R, S.IsDense e A₀ R → S.IsGeneric R p) :
    ∃ D : ℕ → CylinderData U, ∀ B : ℕ → ℝ≥0, ∃ (c : ℕ → ℝ) (P : SliceTerm F),
      (Summable fun i => ‖c i‖₊ * B i) ∧ P.IsSmoothTerm ∧
      (∀ a, F.IsConnection a →
        HasSum (fun i => c i * (D i).eval e (A₀ + onPart U a)) (P.function a)) ∧ p P := by
  obtain ⟨D', R, hR, hd⟩ := h.exists_seq_tendsto hS
  let app {α : Type} (f : Fin k → α) (g : ℕ → α) (i : ℕ) : α :=
    if hi : i < k then f ⟨i, hi⟩ else g (i - k)
  have h2 {α : Type} (f : Fin k → α) (g : ℕ → α) (i : ℕ) : app f g (i + k) = g i := by
    simp [app]
  have h3 {α : Type} (f : Fin k → α) (g : ℕ → α) (i : Fin k) : app f g i = f i := by
    simp [app]
  refine ⟨app D D', fun B => ?_⟩
  obtain ⟨c', W, hc, hW, hWR, hr⟩ := (hp R ⟨fun i => (hR i).1, fun D _ => hd D _⟩).exists
    (fun i => (hR i).1.isSmoothTerm) fun i => B (i + k)
  refine ⟨app c c', S + W, (NNReal.summable_nat_add_iff k).1 (by simpa only [h2]),
    SliceTerm.isSmoothTerm_ofField (hS'.add hW), fun a ha => ?_, hr⟩
  have h4 := (hasSum_nat_add_iff (f := fun i => app c c' i *
    (app D D' i).eval e (A₀ + onPart U a)) k).1 (by
      simpa only [h2, ← (hR _).2 a ha] using hWR.hasSum_function ha)
  rw [Finset.sum_range] at h4
  simp only [h3] at h4
  rwa [SliceTerm.add_function, hSD a ha, add_comm (∑ j, _)]

end FurtherProofs.Orbifold
