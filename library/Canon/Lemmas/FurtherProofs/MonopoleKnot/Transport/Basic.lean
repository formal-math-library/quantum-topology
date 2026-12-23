/-
Spin-c structures which are isomorphic for different metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Transfer
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.LinearPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Change
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.NearMetrics
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.GlobalIso
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.RegaugeEquation

/-!
# Monopoles of isomorphic spin-c structures

A spin-c structure over a Riemannian four-manifold is isomorphic to another one, along a
diffeomorphism, once the metric of the second manifold is changed on a compact set.  Then the pairs
of a one-form and a spinor over the first manifold correspond to those over the second one, with the
Seiberg-Witten equations for the changed metric.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.Transport S' S`: such isomorphisms.
* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.carry`: the pair which corresponds to `u`.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.equation_carry`: the Seiberg-Witten equations.
* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.fixing_carry`,
  `FurtherProofs.MonopoleKnot.SpincBundle.Transport.isGaugeEquivalent_carry_iff`: gauge fixing and
  gauge equivalence.
* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.exists_jets`,
  `FurtherProofs.MonopoleKnot.SpincBundle.Transport.exists_values`: spaces of sections.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology NNReal ENNReal
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {T' : MetricFrame I' N 4}

/-- The spin-c structure `S'` is isomorphic to `S` for another metric, along a diffeomorphism.  The
metric of `S` changes on a compact set only. -/
structure SpincBundle.Transport (S' : SpincBundle T') (S : SpincBundle T) where
  /-- The other metric. -/
  metric : T.Stretch
  /-- The set on which the metric changes. -/
  core : Set M
  isCompact_core : IsCompact core
  metric_eq_one {y : M} : y ∉ core → metric.toFun y = 1
  /-- The rotations of the frames for the other metric to those which are carried along. -/
  rotation : SpinTurn M
  /-- The diffeomorphism. -/
  map : OpenPartialHomeomorph N M
  /-- The isomorphism. -/
  phase : N → Circle
  /-- The difference of the connections. -/
  form : N → PiLp 2 fun _ : Fin 4 => ℝ
  isGlobalIso : S'.IsGlobalIso ((S.stretch metric).regauge rotation) map phase form
  exists_norm_form_le : ∃ D : ℝ, ∀ x, ‖form x‖ ≤ D

namespace SpincBundle.Transport

variable {S' : SpincBundle T'} {S : SpincBundle T} (F : S'.Transport S)

/-- The correspondence of the points. -/
def equiv : N ≃ M where
  toFun := F.map
  invFun := F.map.symm
  left_inv x := F.map.left_inv (F.isGlobalIso.mem_source x)
  right_inv y := F.map.right_inv (F.isGlobalIso.target_eq ▸ mem_univ y)

/-- The variations of pairs which correspond to each other. -/
def linear (x : N) : PairSpace ≃L[ℝ] PairSpace :=
  (stretchEquiv F.metric (F.map x)).trans ((F.rotation.pair (F.map x)).toContinuousLinearEquiv.trans
    (turnIsometry (F.phase x)).toContinuousLinearEquiv)

/-- The values of the equations which correspond to each other. -/
def value (x : N) : PairSpace ≃L[ℝ] PairSpace :=
  (F.rotation.target (F.map x)).toContinuousLinearEquiv.trans
    (turnIsometry (F.phase x)).toContinuousLinearEquiv

/-- **The pair over the first manifold** which corresponds to `u`. -/
def carry (u : M → PairSpace) : N → PairSpace :=
  Problem.carry F.equiv F.linear (fun x => -toLp 2 (F.form x, 0)) u

theorem linear_apply (u : M → PairSpace) (x : N) : F.linear x (u (F.map x)) =
    turnPair (F.phase x) (F.rotation.pair (F.map x) (stretchPair F.metric u (F.map x))) :=
  congrArg (fun p => turnPair (F.phase x) (F.rotation.pair (F.map x) p))
    (stretchEquiv_apply F.metric u (F.map x))

theorem carry_apply (u : M → PairSpace) (x : N) : F.carry u x = turnPair (F.phase x)
    (F.rotation.pair (F.map x) (stretchPair F.metric u (F.map x))) - toLp 2 (F.form x, 0) :=
  (congrArg (· + -toLp 2 (F.form x, 0)) (F.linear_apply u x)).trans (sub_eq_add_neg _ _).symm

theorem isSmooth_form : S'.pairs.IsSmooth fun x => toLp 2 (F.form x, 0) :=
  MetricBundle.isSmooth_prod.2 ⟨F.isGlobalIso.isSmooth_form, MetricBundle.isSmooth_zero⟩

/-- **Smooth variations** correspond to each other. -/
theorem isSmooth_linear_iff {w : M → PairSpace} :
    S'.pairs.IsSmooth (fun x => F.linear x (w (F.map x))) ↔ S.pairs.IsSmooth w := by
  simp only [linear_apply]
  have h1 := F.isGlobalIso.isSmooth_pairs_iff
    (w := fun y => F.rotation.pair y (stretchPair F.metric w y))
  have h2 := (S.stretch F.metric).isSmooth_pairs_regauge F.rotation (u := stretchPair F.metric w)
  refine h1.trans (h2.trans ?_)
  exact MetricBundle.isSmooth_prod.trans ((and_congr_left' ((MetricBundle.trivial T
    ℝ).isSmooth_components F.metric)).trans MetricBundle.isSmooth_prod.symm)

/-- **Smooth pairs** correspond to each other. -/
theorem isSmooth_carry_iff {u : M → PairSpace} :
    S'.pairs.IsSmooth (F.carry u) ↔ S.pairs.IsSmooth u := by
  rw [← F.isSmooth_linear_iff]
  have h1 : F.carry u = fun x => F.linear x (u (F.map x)) - toLp 2 (F.form x, 0) :=
    funext fun x => (F.carry_apply u x).trans (congrArg (· - _) (F.linear_apply u x).symm)
  refine ⟨fun h => ?_, fun h => h1 ▸ h.sub F.isSmooth_form⟩
  have h2 := h.add F.isSmooth_form
  rw [h1] at h2
  exact (congrArg S'.pairs.IsSmooth (funext fun x => sub_add_cancel _ _)).mp h2

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I' N]

omit [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I' N] in
/-- Variations which correspond to each other have comparable sizes. -/
theorem exists_norm_linear_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ x p, ‖F.linear x p‖ ≤ C * ‖p‖ ∧
    ‖p‖ ≤ C * ‖F.linear x p‖ := by
  have h := S.isChange_stretch F.isCompact_core fun _ => F.metric_eq_one
  obtain ⟨C, hC⟩ := h.exists_isJetField
  obtain ⟨D, hD⟩ := h.exists_isJetField_symm
  refine ⟨max C D, by positivity, fun x p => ?_⟩
  have h1 : ‖F.linear x p‖ = ‖matrixMap (F.metric.toFun (F.map x)) p‖ :=
    ((turnIsometry (F.phase x)).norm_map _).trans (((F.rotation.pair (F.map x)).norm_map _).trans
      (congrArg norm ((stretchEquiv_apply F.metric (fun _ => p) (F.map x)).trans
        (matrixMap_apply F.metric (fun _ => p) (F.map x)).symm)))
  rw [h1]
  constructor
  · exact ((matrixMap _).le_of_opNorm_le (hC.norm_le _) p).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg p))
  · conv_lhs => rw [← h.left_inv (F.map x) p]
    exact ((matrixMap _).le_of_opNorm_le (hD.norm_le _) _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

omit [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I' N] in
/-- **Bounded smooth pairs** correspond to each other. -/
theorem isField_carry_iff {u : M → PairSpace} :
    S'.theory.IsField (F.carry u) ↔ S.theory.IsField u := by
  obtain ⟨C, hC, h⟩ := F.exists_norm_linear_le
  obtain ⟨D, hD⟩ := F.exists_norm_form_le
  have hθ (x : N) : ‖(toLp 2 (F.form x, 0) : PairSpace)‖ ≤ D :=
    (norm_toLp_fst 2 _ _ _).trans_le (hD x)
  have h1 (x : N) : F.carry u x + toLp 2 (F.form x, 0) = F.linear x (u (F.map x)) := by
    rw [carry_apply, sub_add_cancel, linear_apply]
  refine and_congr F.isSmooth_carry_iff ⟨fun ⟨B, hB⟩ => ⟨C * (B + D), fun y => ?_⟩,
    fun ⟨B, hB⟩ => ⟨C * B + D, fun x => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := F.equiv.surjective y
    refine (h x _).2.trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact (congrArg norm (h1 x)).ge.trans (norm_add_le_of_le (hB x) (hθ x))
  · rw [eq_sub_of_add_eq (h1 x)]
    exact norm_sub_le_of_le ((h x _).1.trans (mul_le_mul_of_nonneg_left (hB _) hC)) (hθ x)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] [SigmaCompactSpace M] [T2Space M] in
/-- **The Seiberg-Witten equations** for corresponding pairs. -/
theorem equation_carry {u : M → PairSpace} (hu : S.pairs.IsSmooth u) (x : N) :
    S'.theory.equation 1 (F.carry u) x = F.value x (S.theory.equation F.metric u (F.map x)) := by
  have h1 := isSmooth_stretchPair F.metric hu
  have h2 := ((S.stretch F.metric).isSmooth_pairs_regauge F.rotation).2 h1
  rw [S'.theory_equation_eq (F.isSmooth_carry_iff.2 hu) (.of_forall fun _ => rfl),
    funext (F.carry_apply u), F.isGlobalIso.equation_eq (h2.isSmoothAt _),
    (S.stretch F.metric).equation_regauge F.rotation (h1.isDiffAt _)]
  rfl

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I' N] in
/-- **The gauge fixing** for corresponding pairs. -/
theorem fixing_carry {u w : M → PairSpace} (hw : S.pairs.IsSmooth w) (x : N) :
    S'.theory.fixing 1 (F.carry u) (fun x => F.linear x (w (F.map x))) x =
      F.value x (S.theory.fixing F.metric u w (F.map x)) := by
  have h1 := isSmooth_stretchPair F.metric hw
  have h2 := ((S.stretch F.metric).isSmooth_pairs_regauge F.rotation).2 h1
  have h3 := F.isGlobalIso.fixing_eq (x := x) (h2.isDiffAt _)
    (u := fun y => F.rotation.pair y (stretchPair F.metric u y))
  have h4 := (S.stretch F.metric).fixing_regauge F.rotation (u := stretchPair F.metric u)
    (h1.isDiffAt (F.map x))
  rw [SpincBundle.theory_fixing_eq (F.isSmooth_linear_iff.2 hw) (.of_forall fun _ => rfl),
    funext (F.carry_apply u), funext (F.linear_apply w)]
  refine h3.trans (h4.trans (ofLp_injective 2 (Prod.ext rfl ?_)))
  have h5 : ((F.rotation.target (F.map x)) (fixing (T.stretch F.metric) (stretchPair F.metric u)
      (stretchPair F.metric w) (F.map x))).snd = 0 := mul_zero _
  exact h5.trans ((congrArg (MonopoleKnot.phase (F.phase x)) h5).trans (map_zero _)).symm

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I M] [BoundarylessManifold I' N] in
/-- **Gauge equivalence** of corresponding pairs. -/
theorem isGaugeEquivalent_carry_iff {u v : M → PairSpace} :
    IsGaugeEquivalent T' (F.carry u) (F.carry v) ↔ IsGaugeEquivalent T u v := by
  have h1 := F.isGlobalIso.isGaugeEquivalent_iff
    (u := fun y => F.rotation.pair y (stretchPair F.metric u y))
    (v := fun y => F.rotation.pair y (stretchPair F.metric v y))
  rw [funext (F.carry_apply u), funext (F.carry_apply v)]
  refine h1.trans (exists_congr fun g => and_congr_right fun _ => and_congr_right fun _ => ?_)
  rw [SpincBundle.gauge_regauge, ← stretchPair_gauge]
  refine ⟨fun h => funext fun y => (stretchEquiv F.metric y).injective ?_, fun h => by rw [h]⟩
  exact (stretchEquiv_apply _ _ _).trans (((F.rotation.pair y).injective (congrFun h y)).trans
    (stretchEquiv_apply _ _ _).symm)

variable [SigmaCompactSpace N] [T2Space N]

/-- **Pairs of class `L²_1`** correspond to each other. -/
theorem exists_jets : ∃ Φ : S.pairs.jets ≃L[ℝ] S'.pairs.jets,
    ∀ (J : S.pairs.jets) (w : M → PairSpace),
      S'.pairs.IsJet (Φ J).1 (fun x => F.linear x (w (F.map x))) ↔ S.pairs.IsJet J.1 w := by
  have h := S.isChange_stretch F.isCompact_core fun _ => F.metric_eq_one
  obtain ⟨C, hC⟩ := h.exists_isJetField
  obtain ⟨D, hD⟩ := h.exists_isJetField_symm
  obtain ⟨Φ, -, -, h1, h2, -⟩ := hC.exists_jetEquiv hD h.left_inv h.right_inv
  obtain ⟨Ψ, hΨ⟩ := (S.stretch F.metric).exists_jetEquiv_regauge F.rotation
  obtain ⟨B, hB⟩ := F.exists_norm_form_le
  obtain ⟨Θ, hΘ⟩ := F.isGlobalIso.exists_jetEquiv hB
  refine ⟨Φ.trans (Ψ.trans Θ), fun J w => ?_⟩
  simp only [linear_apply]
  refine (hΘ (Ψ (Φ J)) fun y => F.rotation.pair y (stretchPair F.metric w y)).trans
    ((hΨ (Φ J) (stretchPair F.metric w)).trans ⟨fun hJ => ?_, fun hJ => ?_⟩)
  · have h3 := h2 _ _ hJ
    rw [Φ.symm_apply_apply] at h3
    refine (congrArg (S.pairs.IsJet J.1) (funext fun y => ?_)).mp h3
    rw [← matrixMap_apply]
    exact h.left_inv y (w y)
  · exact (congrArg ((S.stretch F.metric).pairs.IsJet (Φ J).1)
      (funext fun y => matrixMap_apply F.metric w y)).mp (h1 J w hJ)

omit [T2Space N] in
/-- **Square integrable values** correspond to each other. -/
theorem exists_values : ∃ Φ : Lp PairSpace 2 T.volume ≃L[ℝ] Lp PairSpace 2 T'.volume,
    ∀ f, ∀ᵐ x ∂T'.volume, Φ f x = F.value x (f (F.map x)) := by
  have h := S.isChange_stretch F.isCompact_core fun _ => F.metric_eq_one
  obtain ⟨C, hC⟩ := h.exists_isJetField
  obtain ⟨D, hD⟩ := h.exists_isJetField_symm
  obtain ⟨a, ha⟩ := PropertyP.exists_lpEquiv (W := PairSpace) hC.volume_le hC.one_le hD.volume_le
    hD.one_le
  obtain ⟨b, hb⟩ := (S.stretch F.metric).exists_lpEquiv_regauge F.rotation
  obtain ⟨e, he⟩ := F.isGlobalIso.exists_lpEquiv
  refine ⟨a.trans (b.trans e), fun f => ?_⟩
  have h1 : ∀ᵐ y ∂((T.stretch F.metric).regauge F.rotation.matrix F.rotation.mem
      F.rotation.measurable_matrix).volume, b (a f) y = F.rotation.target y (f y) := by
    have h1 := (Measure.absolutelyContinuous_of_eq ((T.stretch F.metric).volume_regauge
      F.rotation.mem F.rotation.measurable_matrix)).ae_le
    filter_upwards [h1 (hb (a f)), h1 (ha f)] with y h2 h3
    exact h2.trans (congrArg _ h3)
  filter_upwards [he (b (a f)), F.isGlobalIso.toIsIdentification.ae_comp h1] with x h2 h3
  exact h2.trans (congrArg _ (h3 (F.isGlobalIso.mem_source x)))

omit [T2Space N] in
/-- Null sets correspond to each other. -/
theorem ae_iff (p : M → Prop) : (∀ᵐ x ∂T'.volume, p (F.map x)) ↔ ∀ᵐ y ∂T.volume, p y := by
  have h := S.isChange_stretch F.isCompact_core fun _ => F.metric_eq_one
  obtain ⟨C, hC⟩ := h.exists_isJetField
  obtain ⟨D, hD⟩ := h.exists_isJetField_symm
  have h1 : (∀ᵐ x ∂T'.volume, p (F.map x)) ↔ ∀ᵐ y ∂(T.stretch F.metric).volume, p y := by
    rw [← (T.stretch F.metric).volume_regauge F.rotation.mem F.rotation.measurable_matrix]
    refine ⟨fun h2 => ?_, fun h2 => ?_⟩
    · filter_upwards [F.isGlobalIso.toIsIdentification.symm.ae_comp h2] with y h3
      have hy : y ∈ F.map.target := F.isGlobalIso.target_eq ▸ mem_univ y
      exact F.map.right_inv hy ▸ h3 hy
    · filter_upwards [F.isGlobalIso.toIsIdentification.ae_comp h2] with x h3
      exact h3 (F.isGlobalIso.mem_source x)
  exact h1.trans ⟨fun h2 => hD.absolutelyContinuous.ae_le h2,
    fun h2 => hC.absolutelyContinuous.ae_le h2⟩

end SpincBundle.Transport

end FurtherProofs.MonopoleKnot
