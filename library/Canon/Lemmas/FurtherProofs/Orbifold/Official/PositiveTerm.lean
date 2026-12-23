/-
The empty perturbation over a marked bifold with a positive curvature term.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Good
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Good.PositiveTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Trajectory
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TrajectoryOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OntoAlong
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Regular

/-!
# Marked bifolds with a positive curvature term

Let the curvature term of the cylinder over a closed three-dimensional bifold be positive on
self-dual forms, as for quotients of the round sphere.  If the flat marked connections have no
parallel sections, then they are non-degenerate, and all trajectories of the Chern-Simons function
are regular.  So the empty perturbation is good.

## Main result

* `FurtherProofs.Orbifold.Official.isGoodUpTo_of_hasPositiveTerm`: the empty perturbation is good.
-/

open scoped Manifold ContDiff Quaternion NNReal RealInnerProductSpace
open Set MeasureTheory Module InstantonWeb GaugeAnalysis
open FurtherProofs.InstantonKnot (ImaginaryForm pathForm toForm)

noncomputable section

namespace FurtherProofs.Orbifold

section Trajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N] [T2Space N]
  [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **The linearised equation along a trajectory** is onto for a positive curvature term. -/
theorem SliceTerm.IsTrajectory.surjective_sliceDeriv [ConnectedSpace N] {c : ℝ}
    (h : (0 : SliceTerm F).IsTrajectory X Y a) (hT : T.cylinder.cover.HasPositiveTerm c)
    (hc : 0 ≤ c) (hE : finrank ℝ E = 3) (hS : (0 : SliceTerm F).IsRegular)
    (ha : F.cylinder.IsConnection (pathForm a)) (hb : ∃ K, ∀ p, ‖pathForm a p‖ ≤ K) {C : ℝ≥0}
    (hC : F.cylinder.imaginaryForms.IsEmbedded C) :
    Function.Surjective ((0 : SliceTerm F).line.sliceDeriv ha hb hC 0) := by
  have := (h.isFredholm_sliceDeriv hE hS ha hb hC).isClosed_range.isComplete.completeSpace_coe
  refine LinearMap.range_eq_top.1 (Submodule.orthogonal_eq_bot_iff.1
    ((Submodule.eq_bot_iff _).2 fun p hp => ?_))
  obtain ⟨ψ, hψ, hpψ⟩ := SliceTerm.exists_isObstruction ha hb hC (p := p) fun J => by
    rw [real_inner_comm]
    exact hp _ ⟨J, rfl⟩
  have hA : (0 : SliceTerm F).IsSolutionOn univ (pathForm a) := h.isFlowLine.isSolutionOn
  obtain rfl := hA.eq_zero_of_isObstruction hT hc hψ
  refine Lp.ext ?_
  filter_upwards [hpψ, Lp.coeFn_zero (ImaginaryForm 4) 2 T.cylinder.volume] with x h3 h4
  rw [h4]
  exact toForm.injective (h3.trans (map_zero toForm).symm)

end Trajectory

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  [SecondCountableTopology M] {K : Set M} {A : BifoldAtlas 3 I M K} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {U w : Set M}
  {L : SpinLift P (U \ (K ∪ w))} {B : FrameOneForm A}

omit [IsManifold I ∞ M] [CompactSpace M] in
private theorem toForm_zero : toForm g hA (0 : FrameOneForm A) = 0 := by
  simpa using toForm_add g hA (0 : FrameOneForm A) 0

section Measurable

variable [MeasurableSpace M] [BorelSpace M]

omit [IsManifold I ∞ M] [CompactSpace M] in
/-- The empty perturbation has no gradient. -/
theorem isTermOf_nil (L : SpinLift P (U \ (K ∪ w))) (hB : P.IsConnection B) :
    IsTermOf g ho hA ([] : InstantonWeb.Perturbation A U w) L hB 0 := fun B' _ => by
  rw [FlatModel.gradient_nil_eq, toForm_zero]
  rfl

/-- If all critical connections of a bundle are non-degenerate, then the slice term is regular. -/
theorem isRegular_of_forall_isNondegenerate {π : InstantonWeb.Perturbation A U w}
    (hB : P.IsConnection B) {S : SliceTerm (quaternionBundle g ho hA hB)}
    (hS : IsTermOf g ho hA π L hB S)
    (hn : ∀ B' ∈ criticalForms g π L, IsNondegenerate g π L B') : S.IsRegular := by
  intro X hX u hu
  have h1 := isConnection_add_ofForm g ho hA hB hX.1
  have h2 := toForm_add_ofForm_sub g ho hA hB hX.1
  have h3 := (isNondegenerate_iff g ho hA hB hS h1).1
    (hn _ ((isCritical_toForm_iff g ho hA hB hS h1).1 (h2.symm ▸ hX))) u
  have h4 {b : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : b = X)
      (hs : (quaternionBundle g ho hA hB).forms.IsSmooth b)
      (h : (∀ p, ((quaternionBundle g ho hA hB).hessian hs u p).1 +
        WithLp.toLp 2 (0, S.deriv b (fun y => (u y).1.snd) p) = 0) → u = 0) : u = 0 := by
    subst hb
    exact h fun p => congrArg Subtype.val (DFunLike.congr_fun hu p)
  exact h4 h2 _ h3

end Measurable

/-- **Flat connections without parallel sections are non-degenerate** for a positive curvature
term. -/
theorem isNondegenerate_of_hasPositiveTerm {c : ℝ}
    (hT : (metricFrame g ho hA).cylinder.cover.HasPositiveTerm c) (hc : 0 < c)
    (hB : B ∈ criticalForms g ([] : InstantonWeb.Perturbation A U w) L)
    (hirr : ∀ γ, P.IsZeroForm γ → (∀ i, ∀ x ∈ A.domain i, covDeriv B γ i x = 0) → γ = 0) :
    IsNondegenerate g ([] : InstantonWeb.Perturbation A U w) L B := by
  borelize M
  have : SecondCountableTopology (Bifold A) := ‹SecondCountableTopology M›
  have hS := isTermOf_nil g ho hA L hB.1
  have h0 : toForm g hA (B - B) = 0 := by rw [sub_self, toForm_zero]
  have hX := (isCritical_toForm_iff g ho hA hB.1 hS hB.1).2 hB
  rw [h0] at hX
  refine (isNondegenerate_iff g ho hA hB.1 hS hB.1).2 fun v hv => ?_
  have key {b : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : b = 0)
      (hs : (quaternionBundle g ho hA hB.1).forms.IsSmooth b)
      (h : ∀ p, ((quaternionBundle g ho hA hB.1).hessian hs v p).1 + WithLp.toLp 2
        (0, (0 : SliceTerm (quaternionBundle g ho hA hB.1)).deriv b (fun y => (v y).1.snd) p) = 0) :
      v = 0 := by
    subst hb
    refine QuaternionBundle.eq_zero_of_hessian_eq_zero hT hc hs
      (fun i x => (add_zero _).symm.trans (hX.2 i x)) (fun f hf hre hg => ?_)
      (DFunLike.ext _ _ fun p => Subtype.ext ((add_zero _).symm.trans (h p)))
    have h1 : P.IsZeroForm (ofSection P f) := isZeroForm_ofSection g ho hA hB.1 hf
    have h2 := covForm_toSection g ho hA hB.1 hB.1 h1
    rw [h0, toSection_ofSection P hre] at h2
    have h3 : (quaternionBundle g ho hA hB.1).covForm 0 f = 0 := Eq.trans (funext fun p =>
      PiLp.ext fun i => by
        simp [QuaternionBundle.covForm_apply, Ring.lie_def, MetricBundle.gradient_apply]) hg
    have h4 := ofForm_toForm g hA (isOneForm_covDeriv hB.1 h1)
    rw [toForm_indicator, ← h2, h3, ← toForm_zero g hA, ofForm_toForm g hA isOneForm_zero] at h4
    rw [← toSection_ofSection P hre, hirr _ h1 fun i x hx =>
      (indicator_of_mem hx _).symm.trans (congrFun (congrFun h4 i) x).symm]
    simpa using toSection_add (0 : FrameZeroForm A) 0
  exact key h0 _ hv

/-- **Trajectories are regular** for a positive curvature term. -/
theorem isRegular_of_hasPositiveTerm [ConnectedSpace M] {c : ℝ}
    (hT : (metricFrame g ho hA).cylinder.cover.HasPositiveTerm c) (hc : 0 ≤ c)
    (hn : ∀ B' ∈ criticalForms g ([] : InstantonWeb.Perturbation A U w) L,
      IsNondegenerate g ([] : InstantonWeb.Perturbation A U w) L B')
    {α β : FrameOneForm A} {C : ℝ → FrameOneForm A} (hα : P.IsConnection α) (hβ : P.IsConnection β)
    (h : InstantonWeb.IsFlowLine g ([] : InstantonWeb.Perturbation A U w) L α β C) :
    InstantonWeb.IsRegular g ([] : InstantonWeb.Perturbation A U w) L C := by
  borelize M
  have : ConnectedSpace (Bifold A) := ‹ConnectedSpace M›
  have : SecondCountableTopology (Bifold A) := ‹SecondCountableTopology M›
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hS := isTermOf_nil g ho hA L hα
  have hS' := isRegular_of_forall_isNondegenerate g ho hA hα hS hn
  have ht := isTrajectory_of_isFlowLine g ho hA hα hS hα hβ h
  have ha := ht.isFlowLine.isConnectionPath.isConnection_pathForm
  have hb := ht.exists_norm_le hE
  obtain ⟨D, hD⟩ := (metricFrame g ho hA).exists_isSobolevPiece_cylinder
  have hC := (quaternionBundle g ho hA hα).cylinder.imaginaryForms.isEmbedded hD
  have hr := realises_of_isTrajectory g ho hA hα hS ht hS' ha hb hC
  have h1 : (fun t => α + ofForm g hA P (Official.toForm g hA (C t - α))) = C := funext fun t => by
    rw [ofForm_toForm g hA (isOneForm_sub (h.1 t) hα), add_sub_cancel]
  rw [h1] at hr
  exact (isRegular_iff_surjective hr (ht.isFredholm_sliceDeriv hE hS' ha hb hC)).2
    (ht.surjective_sliceDeriv hT hc hE hS' ha hb hC)

/-- **The empty perturbation is good** for a positive curvature term, if the flat marked connections
have no parallel sections. -/
theorem isGoodUpTo_of_hasPositiveTerm [ConnectedSpace M] {c : ℝ}
    (hT : (metricFrame g ho hA).cylinder.cover.HasPositiveTerm c) (hc : 0 < c)
    (hirr : ∀ m : MarkedConnection A U w,
      m.form ∈ criticalForms g ([] : InstantonWeb.Perturbation A U w) m.spin → ∀ γ,
        m.bundle.IsZeroForm γ → (∀ i, ∀ x ∈ A.domain i, covDeriv m.form γ i x = 0) → γ = 0)
    (k : ℤ) : IsGoodUpTo g ([] : InstantonWeb.Perturbation A U w) k := by
  refine (Supplements.isGoodUpTo_iff_isGoodOver ho hA).2 fun m hm => ?_
  have hn (B) (hB : B ∈ criticalForms g ([] : InstantonWeb.Perturbation A U w) m.spin) :
      IsNondegenerate g ([] : InstantonWeb.Perturbation A U w) m.spin B :=
    isNondegenerate_of_hasPositiveTerm g ho hA hT hc hB
      (hirr ⟨m.bundle, B, hB.1, m.spin, m.isMarking⟩ hB)
  exact ⟨hn _ hm, fun β hβ C h _ _ _ =>
    isRegular_of_hasPositiveTerm g ho hA hT hc.le hn hm.1 hβ.1 h⟩

end Official

end FurtherProofs.Orbifold
