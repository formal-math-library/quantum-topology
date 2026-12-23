/-
Borders which are positive on the solutions along a trajectory have the sign of its equation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.SlidingSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.TrajectorySections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingNormal
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PositiveBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TrajectoryLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TrajectoryOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WeightedLabels

/-!
# Positive borders along trajectories

The sign of a trajectory in the instanton complex is that of a transport from a border of the
linearised equation which is positive on the solutions.  With a small exponential weight this border
has a sign over the cylinder.  It is the sign of the linearised equation with further equations
which are positive on the solutions.

## Main result

* `FurtherProofs.InstantonKnot.FloerSlice.eventually_hasSign_of_det_pos`: the sign.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction Quaternion RealInnerProductSpace
open Set Filter Manifold MeasureTheory UniformSpace InstantonWeb GaugeAnalysis Module
open InstantonFloer.Admissible (FramePairPath pathOperator testForms weightedSections)
open MonopoleFloer (IsPositiveOn)
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)

noncomputable section

namespace FurtherProofs.InstantonKnot

set_option maxSynthPendingDepth 3

section Moving

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V V' W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}

/-- **Operators with slice terms** move along with their limits. -/
theorem MetricBundle.isMoving_lineOperator {Z : Type*} [TopologicalSpace Z]
    {b : Z → ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hb : Continuous b)
    {β₀ β₁ : Z → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (h₀ : ∀ z z', Tendsto (fun t => (b z' - b z) (Ψ.sign * t)) atBot (𝓝 (β₀ z' - β₀ z)))
    (h₁ : ∀ z z', Tendsto (fun t => (b z' - b z) (Ψ.sign * t)) atTop (𝓝 (β₁ z' - β₁ z)))
    (h : ∀ z, IsOperatorClass (F.lineOperators F' γ L L' (β₀ z) (β₁ z))) :
    IsMoving (fun z => F.lineOperator F' γ L L' (b z))
      fun z => F.lineOperators F' γ L L' (β₀ z) (β₁ z) := by
  refine ⟨?_, h, ?_⟩
  · exact continuous_const.add ((continuous_const.clm_comp
      ((F.sliceTerm.continuous.comp hb).clm_comp continuous_const)).clm_comp continuous_const)
  · rintro z _ ⟨a, ha₀, ha₁, rfl⟩ z'
    refine ⟨a + (b z' - b z), ?_, ?_, ?_⟩
    · have h4 := ha₀.add (h₀ z z')
      rwa [add_sub_cancel] at h4
    · have h4 := ha₁.add (h₁ z z')
      rwa [add_sub_cancel] at h4
    · simp only [lineOperator, diracOperator, map_add, map_sub, ContinuousLinearMap.comp_add,
        ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
      abel

end Moving

/-- The same class moves along with other operators, too. -/
private theorem OrientsMoving.of_isMoving {Z E F : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace E] [CompleteSpace F] {D D' : Z → E →L[ℝ] F} {𝒟 : Z → Set (E →L[ℝ] F)}
    {σ : Z → BorderFunction E F} (h : OrientsMoving D 𝒟 σ) (h' : IsMoving D' 𝒟) :
    OrientsMoving D' 𝒟 σ :=
  h.of_carried h' (a := .refl ℝ E) (b := .refl ℝ F) fun _ _ hT => hT

/-- The term `c` after the weight `exp (δ t)`. -/
private def weighted {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] (c : ℝ →ᵇ S →L[ℝ] S)
    (δ : ℝ) : ℝ →ᵇ S →L[ℝ] S := c - .const ℝ (δ • .id ℝ _)

private theorem continuous_weighted {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (c : ℝ →ᵇ S →L[ℝ] S) : Continuous (weighted c) := by
  have h : Continuous (BoundedContinuousFunction.const ℝ : (S →L[ℝ] S) → ℝ →ᵇ S →L[ℝ] S) :=
    (LipschitzWith.mk_one fun _ _ => (BoundedContinuousFunction.dist_le dist_nonneg).2 fun _ =>
      le_rfl).continuous
  exact continuous_const.sub (h.comp (continuous_id.smul continuous_const))

private theorem weighted_diagonal {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (K : C(EReal × EReal, S →L[ℝ] S)) (δ t : ℝ) :
    weighted (diagonal K ⊤ 0) δ t = K (⊤, t) - δ • .id ℝ S :=
  congrArg (fun z : EReal × EReal => K z - δ • .id ℝ S)
    (Prod.ext (EReal.coe_add_top t) (add_zero (t : EReal)))

/-- Terms after different weights have a constant difference. -/
private theorem tendsto_weighted_sub {S ι : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {l : Filter ι} (c : ℝ →ᵇ S →L[ℝ] S) (δ δ' : ℝ) (β : S →L[ℝ] S) (τ : ι → ℝ) :
    Tendsto (fun i => (weighted c δ' - weighted c δ) (τ i)) l
      (𝓝 ((β - δ' • .id ℝ S) - (β - δ • .id ℝ S))) := by
  refine tendsto_const_nhds.congr fun i => ?_
  exact (sub_sub_sub_cancel_left _ _ _).trans (sub_sub_sub_cancel_left _ _ _).symm

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I} {v : N.UnitForm}

/-- The signs of the operators with given limits when the weight moves. -/
private theorem orientsMoving_line {ε : ℝ} (hε : ε * ε = 1) {X Y : {B // N.term.IsCritical B}}
    {Z : Set ℝ} {σ : Z → BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
    (hσ : ∃ D, OrientsMoving D (fun δ : Z => N.lines ε (Label.weightedTerm (v := v) δ (.inl X))
      (Label.weightedTerm (v := v) δ (.inl Y))) σ) (c : ℝ →ᵇ N.ZeroTerm) :
    OrientsMoving (fun δ : Z => N.line (weighted c δ))
      (fun δ : Z => N.lines ε (Label.weightedTerm (v := v) δ (.inl X))
        (Label.weightedTerm (v := v) δ (.inl Y))) σ :=
  hσ.elim fun _ hσ => hσ.of_isMoving (MetricBundle.isMoving_lineOperator
    (Ψ := N.frame.cylinderEnd ε hε) ((continuous_weighted c).comp continuous_subtype_val)
      (fun δ δ' => tendsto_weighted_sub c δ δ' _ _) (fun δ δ' => tendsto_weighted_sub c δ δ' _ _)
        hσ.isOperatorClass)

/-- Operators on forms as operators on pairs. -/
private theorem comp_line_comp (b : ℝ →ᵇ N.ZeroTerm) :
    (toPairs N.frame).toContinuousLinearMap ∘L N.line b ∘L
      N.bundle.toPairJets.symm.toContinuousLinearMap =
        N.bundle.imaginaryPairs.evolution pairSymbol b :=
  ContinuousLinearMap.ext fun J => (toPairs_line b (N.bundle.toPairJets.symm J)).trans
    (congrArg _ (N.bundle.toPairJets.apply_symm_apply J))

end SliceDatum

namespace SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I} {v : N.UnitForm}
  {X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (h : N.term.IsTrajectory X Y a)
  {hA : SolvableOperator (-N.bundle.hessian N.bundle.isConnection_zero.1)}
  {K : C(EReal × EReal, N.ZeroTerm)}
  (hK : IsSlidingTerm hA (h.switchedHessian (-v.sections) switchTime) K)

include hK

/-- The terms of the Hessians along a trajectory after a weight. -/
private theorem isDeformedTerm_weighted (δ t : ℝ) :
    IsDeformedTerm v (N.term.hessian (h.isConnection_withEnds t)) 0 δ
      (weighted (diagonal K ⊤ 0) δ t) :=
  fun u => (DFunLike.congr_fun (weighted_diagonal K δ t) _).trans
    (isDeformedTerm_of_isSlidingTerm h hK δ ⊤ t u)

/-- The linearised equation along a trajectory after a weight. -/
private theorem evolution_eq_top {δ : ℝ} {c : ℝ →ᵇ N.ZeroTerm} (hc : ∀ t : ℝ,
    IsDeformedTerm v (N.term.hessian (h.isConnection_withEnds t)) 0 δ (c t)) :
    N.bundle.imaginaryPairs.evolution pairSymbol c = slidingOperator pairSymbol K δ ⊤ 0 :=
  evolution_eq h hK (fun t => congrArg switchTime (EReal.coe_add_top t))
    (fun t => congrArg (withEnds X Y a) (add_zero (t : EReal))) hc

end SliceDatum

namespace FloerSlice

open SliceDatum

variable {N : FloerSlice}
  {hA : SolvableOperator (-N.datum.bundle.hessian N.datum.bundle.isConnection_zero.1)}
  (hΦ : IsSlowSpace hA (Official.sectionPath N.data.metric N.data.isOriented
    (fun i => (N.data.isPositive i).1) N.reference.isConnection) 0)
  {X Y : {B // N.datum.term.IsCritical B}}
  {a : ℝ → N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : N.datum.term.IsTrajectory X Y a)

/-- **The border which is positive on the solutions** has the sign of the linearised equation for
small weights. -/
theorem eventually_hasSign_of_det_pos {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {ς : Icc 0 δ₀ → Label N.unitForm → Label N.unitForm →
      BorderFunction N.datum.bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 N.datum.frame.cylinder.volume)}
    (hς : ∃ D, OrientsMoving D (fun δ : Icc 0 δ₀ => N.datum.lines (-1)
      (Label.weightedTerm (v := N.unitForm) δ (.inl Y))
      (Label.weightedTerm (v := N.unitForm) δ (.inl X))) fun δ => ς δ (.inl Y) (.inl X)) {k : ℕ}
    {b : Fin k → ℝ × N.datum.Slice → ImaginaryForm 4}
    {J : Fin k → N.datum.bundle.cylinder.imaginaryForms.jets}
    (hJ : ∀ j, N.datum.bundle.cylinder.imaginaryForms.IsJet (J j).1 (b j))
    {S : N.datum.bundle.cylinder.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.datum.frame.cylinder.volume × (Fin k → ℝ)}
    (hS : corner S = ((N.datum.family Unit).problem fun _ _ => ()).fieldOperator ((), pathForm a))
    (hS' : S.IsInvertible) (hSJ : ∀ j, (S (J j, 0)).1 = 0)
    (hdet : 0 < (Matrix.of fun i j => (S (J j, 0)).2 i).det)
    {f : Border (FramePairPath N.data.atlas) (FramePairPath N.data.atlas)} (hfm : f.m = 0)
    (hf : f.IsFraming (pathOperator N.orientation.field N.data.perturbation N.reference.spin
      (fun t => N.connection (a t)) fun _ => 0) (weightedSections N.reference.bundle)
        (weightedSections N.reference.bundle) (testForms N.data.atlas))
    (hfb : ∃ h : f.n = k, 0 < (Matrix.of fun i j =>
      f.Q (N.pairPath fun p => toForm (b j p)) (Fin.cast h.symm i)).det) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) (hδ' : δ ∈ Icc 0 δ₀) {c : ℝ →ᵇ N.datum.ZeroTerm},
      (∀ t : ℝ, IsDeformedTerm N.unitForm (N.datum.term.hessian (h.isConnection_withEnds t)) 0 δ
        (c t)) →
        (hΦ.fasterSpaces hδ).HasSign (N.datum.bundle.imaginaryPairs.evolution pairSymbol c)
          ((ς ⟨δ, hδ'⟩ (.inl Y) (.inl X)).carried N.datum.bundle.toPairJets (toPairs N.datum.frame))
            f (ς ⟨0, left_mem_Icc.2 hδ₀.le⟩ (.inl Y) (.inl X) S) := by
  have : Nonempty N.datum.Slice := inferInstanceAs (Nonempty N.Space)
  have hT := isDirac_neg (QuaternionBundle.exists_isDirac_hessian
    N.datum.bundle.isConnection_zero.1).choose_spec.choose_spec
  have hβ : IsParallelSymbol N.datum.bundle.imaginaryPairs N.datum.bundle.imaginaryPairs
      pairSymbol := N.datum.bundle.isParallelSymbol_imaginaryPairs
  refine (exists_isSlidingTerm h hT).elim fun K hK => ?_
  have h0 := isDeformedTerm_weighted h hK.1
  have h1 := orientsMoving_line (by norm_num) hς (diagonal K ⊤ 0)
  have h2 : corner S = N.datum.line (weighted (diagonal K ⊤ 0) 0) :=
    hS.trans (operator_eq_line h (by simp) (h0 0))
  have h3 : N.datum.line (weighted (diagonal K ⊤ 0) 0) ∈ N.datum.lines (-1)
      (Label.weightedTerm (v := N.unitForm) 0 (.inl Y))
      (Label.weightedTerm (v := N.unitForm) 0 (.inl X)) :=
    line_mem_lines h (p := ⊤) (h0 0) (isDeformedTerm_limitTerm Y.2.1 0)
      (isDeformedTerm_limitTerm X.2.1 0)
  have h4 (j : Fin k) := exists_weightedSection h (hJ j)
    ((congrArg (· (J j)) hS).symm.trans (hSJ j))
  have h6 := Official.switchedOperator_top_zero N.orientation.field N.data.perturbation
    N.reference.spin fun q => N.connection (withEnds X.1 Y.1 a q)
  have h7 : IsPositiveOn f fun j => ((h4 j).choose : FramePairPath N.data.atlas) := by
    simp only [(h4 _).choose_spec.1]
    exact hfb
  have h5 := hK.1.eventually_hasSign_of_isPositiveOn hK.2 (hasSmoothCore_of_isDirac hT) hΦ
    (isPathOperator_switchedOperator h hT) hβ inner_pairSymbol
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1))
    (congrArg _ (QuaternionBundle.hessian_eq_operator _).symm) hδ₀ h1
    (fun δ => (comp_line_comp _).trans (evolution_eq_top h hK.1 (h0 δ))) h2
    (Set.mem_of_eq_of_mem h2 h3) hS' hSJ hdet (fun j => (h4 j).choose_spec.2.2)
    (fun j => (congrFun h6 _).trans (h4 j).choose_spec.2.1)
    (h6.symm ▸ hf) hfm h7
  refine h5.mono fun δ h8 hδ hδ' c hc => ?_
  rw [evolution_eq_top h hK.1 hc]
  exact h8 hδ hδ'

end FloerSlice

end FurtherProofs.InstantonKnot
