/-
The linearised monopole equations near a solution.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Within
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slices.Derivative

/-!
# The linearised problem near a solution

The linearised problems of a family of monopole equations at pairs which are near a solution in the
norm of `L²_2` are near that at the solution, as operators on the sections of class `L²_1`.  They
are determined by the pairs with compact support.

## Main definition

* `FurtherProofs.MonopoleKnot.IsTestLinearization P z L`: the operator `L` is the linearised
  problem on the pairs with compact support.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsCentre.exists_isTestLinearization`
-/

open scoped Manifold ContDiff NNReal Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open PropertyP (IsSobolevPiece)

/-- The derivative in the directions of the first factor. -/
private theorem exists_continuous_deriv_fst {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X × Y → Z} (hf : ContDiff ℝ 1 f) : ∃ N : X × Y → X →L[ℝ] Z, Continuous N ∧
      ∀ x y v, HasDerivAt (fun s : ℝ => f (x + s • v, y)) (N (x, y) v) 0 := by
  refine ⟨fun z => fderiv ℝ f z ∘L .inl ℝ X Y,
    (hf.continuous_fderiv one_ne_zero).clm_comp continuous_const, fun x y v => ?_⟩
  have h1 : HasDerivAt (fun s : ℝ => (x + s • v, y)) (v, 0) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x).prodMk
      (hasDerivAt_const (0 : ℝ) y)
  exact (hf.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)

/-- Operators on a product which depend continuously on a point. -/
private theorem exists_continuousOn_operator {Q X Y Z W : Type*} [TopologicalSpace Q]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W] {s : Set Q}
    {N : Q → X →L[ℝ] Z} (hN : ContinuousOn N s) {D : Q → Y →L[ℝ] Z} (hD : ContinuousOn D s)
    {K : Q → X × Y →L[ℝ] W} (hK : ContinuousOn K s) : ∃ A : Q → X × Y →L[ℝ] Z × W,
      ContinuousOn A s ∧ ∀ q, (∀ x, (A q (x, 0)).1 = N q x) ∧ (∀ y, (A q (0, y)).1 = D q y) ∧
        ∀ z, (A q z).2 = K q z :=
  ⟨fun q => .inl ℝ Z W ∘L (N q ∘L .fst ℝ X Y + D q ∘L .snd ℝ X Y) + .inr ℝ Z W ∘L K q,
    (continuousOn_const.clm_comp ((hN.clm_comp continuousOn_const).add
      (hD.clm_comp continuousOn_const))).add (continuousOn_const.clm_comp hK), fun q => by simp⟩

/-- Continuity at the origin of a product. -/
private theorem exists_norm_sub_le {X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] {A : X × Y → Z} {p : Y → Prop} (hA : ContinuousOn A {z | p z.2})
    (h0 : p 0) {a : Z} (ha : A (0, 0) = a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y, ‖x‖ ≤ δ → ‖y‖ ≤ δ → p y → ‖A (x, y) - a‖ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (hA (0, 0) h0) ε hε
  refine ⟨δ / 2, half_pos hδ, fun x y hx hy hp => ?_⟩
  rw [← dist_eq_norm, ← ha]
  refine (h hp (max_lt ?_ ?_)).le
  · exact (dist_zero_right x).trans_lt (hx.trans_lt (half_lt_self hδ))
  · exact (dist_zero_right y).trans_lt (hy.trans_lt (half_lt_self hδ))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- In the directions of the parameters and in those of the pairs with compact support the operator
`L` is the linearised problem at `z`, with gauge fixing. -/
structure IsTestLinearization (P : Problem S.theory Λ Φ) (z : Λ × (M → PairSpace))
    (L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ) : Prop where
  parameter (l : Λ) : ∀ᵐ x ∂T.volume, HasDerivAt
    (fun s : ℝ => P.sliceEquation z (s • (l, (0 : M → PairSpace))) x) ((L (l, 0)).1 x) 0
  pair {J : S.pairs.jets} {w : M → PairSpace} : HasCompactSupport w → S.pairs.IsJet J.1 w →
    ∀ᵐ x ∂T.volume, HasDerivAt
      (fun s : ℝ => P.sliceEquation z (s • ((0 : Λ), w)) x) ((L (0, J)).1 x) 0
  condition (l : Λ) {J : S.pairs.jets} {w : M → PairSpace} : S.pairs.IsJet J.1 w →
    HasDerivAt (fun s : ℝ => P.condition (z.1 + s • l) (z.2 + s • w)) (L (l, J)).2 0

/-- **The linearised problem** is determined by the pairs with compact support. -/
theorem IsTestLinearization.eq [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    {P : Problem S.theory Λ Φ} {z : Λ × (M → PairSpace)}
    {L L' : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ} (h : IsTestLinearization P z L)
    (h' : P.IsLinearization z L') : L = L' := by
  have h1 (l : Λ) : L (l, 0) = L' (l, 0) := by
    obtain ⟨h1, h2⟩ := h' l 0 0 .zero
    refine Prod.ext (Lp.ext ?_) ((h.condition l .zero).unique h2)
    filter_upwards [h.parameter l, h1] with x h3 h4
    exact h3.unique h4
  have h2 (J : S.pairs.jets) : L (0, J) = L' (0, J) := by
    refine MetricBundle.jets_induction (P := fun J => L (0, J) = L' (0, J))
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w hw hJ => ?_) J
    obtain ⟨h1, h2⟩ := h' 0 J w hJ
    refine Prod.ext (Lp.ext ?_) ((h.condition 0 hJ).unique h2)
    filter_upwards [h.pair hw hJ, h1] with x h3 h4
    exact h3.unique h4
  refine ContinuousLinearMap.ext fun ⟨l, J⟩ => ?_
  have h3 : (l, J) = (l, 0) + (0, J) := Prod.ext (add_zero l).symm (zero_add J).symm
  rw [h3]
  exact (map_add L _ _).trans ((congrArg₂ (· + ·) (h1 l) (h2 J)).trans (map_add L' _ _).symm)

namespace SpincBundle.Family

variable {P : S.Family Λ} {u v : M → PairSpace} {c : Λ → (M → PairSpace) → Φ} {l₀ : Λ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
/-- The equations with gauge fixing in the direction of the parameters. -/
private theorem sliceEquation_parameter (P : S.Family Λ) (c : Λ → (M → PairSpace) → Φ)
    (z : Λ × (M → PairSpace)) (l : Λ) (s : ℝ) (x : M) :
    (P.problem c).sliceEquation z (s • (l, (0 : M → PairSpace))) x =
      (P.problem c).equation (z.1 + s • l, z.2) x := by
  have h1 : S.theory.fixing (P.metric z.1) z.2 (s • (0 : M → PairSpace)) x = 0 := by
    have h2 := theory_fixing_smul (S := S) (P.metric z.1) z.2 MetricBundle.isSmooth_zero 0 x
    rwa [zero_smul, zero_smul, ← smul_zero s] at h2
  refine (congrArg _ h1).trans ((add_zero _).trans ?_)
  refine congrArg (fun y => (P.problem c).equation (z.1 + s • l, y) x) ?_
  exact (congrArg (z.2 + ·) (smul_zero s)).trans (add_zero z.2)

variable [BoundarylessManifold I M]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
/-- At each point the equations are differentiable in the parameter. -/
private theorem differentiable_equation (P : S.Family Λ) (c : Λ → (M → PairSpace) → Φ)
    (hv : S.pairs.IsSmooth v) (x : M) :
    Differentiable ℝ fun l => (P.problem c).equation (l, v) x := by
  have h1 := (isSmoothFamily_theory_equation P.isSmoothFamily_metric hv).add
    (show S.targets.IsSmoothFamily univ P.form from P.contMDiffOn_form)
  have h2 : Differentiable ℝ fun l => S.theory.equation (P.metric l) v x + P.form l x :=
    (contDiffOn_univ.1 (h1.contDiffOn x)).differentiable (by simp)
  have h3 : Differentiable ℝ fun l => ∑ m, P.coefficient m l •
      (P.neckTerm m).term (P.neckTerm m).weight v x := .fun_sum fun m _ =>
    ((P.contDiff_coefficient m).differentiable (by simp)).smul_const _
  refine (congrArg (Differentiable ℝ) (funext fun l => ?_)).mp (h2.add h3)
  exact add_assoc _ _ _

variable [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ Λ] {B : ℝ≥0}

omit [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
/-- The equations near a solution, with the gauge fixing for a fixed metric. -/
private theorem IsCentre.exists_contDiff (hB : IsSobolevPiece I T.frame univ B)
    (hu : P.IsCentre u) (h0 : (P.problem c).equation (l₀, u) = 0) :
    ∃ Ψ : Λ × S.pairs.secondJets → Lp PairSpace 2 T.volume, ContDiff ℝ 1 Ψ ∧
      ∀ l (J : S.pairs.secondJets) w, S.pairs.IsSecondJet J.1 w → Ψ (l, J) =ᵐ[T.volume] fun x =>
        (P.problem c).equation (l₀ + l, u + w) x + fixing T u w x := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Λ × S.pairs.secondJets → S.targets.jets,
      (P.problem c).IsSecondEquation S.targets (l₀, u) Ψ :=
    hu.exists_isSecondEquation hB (K := 0) (by
      rw [h0, map_zero]
      exact Lp.coeFn_zero _ _ _)
  have h1 : ContDiff ℝ ∞ Ψ := hΨ.contDiff
  obtain ⟨m, f, -, hf, hmf⟩ := S.exists_metricPart hB (G := fun l => P.metric (l₀ + l))
    (P.isSmoothFamily_metric.comp (contDiff_const.add contDiff_id)) P.isCompact_core
    (fun l x hx => P.metric_eq_one _ hx) hu.isSmooth
  refine ⟨fun y => S.targets.jetValue (Ψ y) - S.targets.jetValue (f y),
    ((S.targets.jetValue.contDiff.comp h1).sub (S.targets.jetValue.contDiff.comp hf)).of_le
      (by simp), fun l J w hJ => ?_⟩
  filter_upwards [hΨ.coeFn_apply l hJ, (hmf l J w hJ).2,
    Lp.coeFn_sub (S.targets.jetValue (Ψ (l, J))) (S.targets.jetValue (f (l, J)))] with x h3 h4 h5
  have h6 : ((l₀ + l, u) + (0, w) : Λ × (M → PairSpace)) = (l₀ + l, u + w) :=
    Prod.ext (add_zero _) rfl
  rw [h5, Pi.sub_apply, h4]
  refine (congrArg (· - _) h3).trans ((add_sub_assoc _ _ _).trans (congrArg₂ (· + ·)
    (congrArg (fun z => (P.problem c).equation z x) h6) ?_))
  exact sub_sub_cancel _ _

omit [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
/-- **The equations in the directions of the parameters** near a solution. -/
private theorem IsCentre.exists_continuous_parameter (hB : IsSobolevPiece I T.frame univ B)
    (hu : P.IsCentre u) (h0 : (P.problem c).equation (l₀, u) = 0) :
    ∃ N : Λ × S.pairs.secondJets → Λ →L[ℝ] Lp PairSpace 2 T.volume, Continuous N ∧
      ∀ l (J : S.pairs.secondJets) w, S.pairs.IsSecondJet J.1 w → ∀ l', ∀ᵐ x ∂T.volume,
        HasDerivAt (fun s : ℝ => (P.problem c).sliceEquation (l₀ + l, u + w)
          (s • (l', (0 : M → PairSpace))) x) (N (l, J) l' x) 0 := by
  obtain ⟨Ψ, h1, hΨ⟩ := hu.exists_contDiff hB h0
  obtain ⟨N, hN, h⟩ := exists_continuous_deriv_fst h1
  refine ⟨N, hN, fun l J w hJ l' => ?_⟩
  have h3 (x : M) : DifferentiableAt ℝ
      (fun s : ℝ => (P.problem c).equation (l₀ + (l + s • l'), u + w) x) 0 :=
    (differentiable_equation P c (hu.isSmooth.add hJ.fst.isSmooth) x).differentiableAt.comp (0 : ℝ)
      (by fun_prop)
  have h4 := ae_eq_of_hasDerivAt (h l J l') (.id ℝ PairSpace) (fun s => hΨ (l + s • l') J w hJ)
    (ae_of_all _ fun x => (h3 x).hasDerivAt.add_const _)
  filter_upwards [h4] with x hx
  simp only [sliceEquation_parameter, add_assoc]
  exact (h3 x).hasDerivAt.congr_deriv hx.symm

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ Λ] [BoundarylessManifold I M] in
/-- The derivative of a condition near a field. -/
private theorem exists_continuous_condition (hc : S.theory.IsCondition c)
    (hu : S.theory.IsField u) (l₀ : Λ) :
    ∃ K : Λ × S.pairs.secondJets → Λ × S.pairs.jets →L[ℝ] Φ, Continuous K ∧
      ∀ l (J : S.pairs.secondJets) w, S.pairs.IsSecondJet J.1 w → ∀ l' (J' : S.pairs.jets) w',
        S.pairs.IsJet J'.1 w' →
          HasDerivAt (fun s : ℝ => c (l₀ + l + s • l') (u + w + s • w')) (K (l, J) (l', J')) 0 := by
  obtain ⟨κ, hκ, h⟩ : ∃ κ : Λ × S.pairs.jets → Φ, ContDiff ℝ 2 κ ∧
      ∀ l (J : S.pairs.jets) w, S.pairs.IsJet J.1 w → c l (u + w) = κ (l, J) :=
    hc.exists_contDiff hu
  have h1 : Continuous fun y : Λ × S.pairs.secondJets => (l₀ + y.1, S.pairs.toJet y.2) :=
    (continuous_const.add continuous_fst).prodMk (S.pairs.toJet.continuous.comp continuous_snd)
  refine ⟨fun y => fderiv ℝ κ (l₀ + y.1, S.pairs.toJet y.2),
    (hκ.continuous_fderiv two_ne_zero).comp h1, fun l J w hJ l' J' w' hJ' => ?_⟩
  have h2 (s : ℝ) : c (l₀ + l + s • l') (u + w + s • w') =
      κ ((l₀ + l, S.pairs.toJet J) + s • (l', J')) := by
    rw [add_assoc u]
    exact h _ _ _ (hJ.fst.add (hJ'.smul s))
  exact HasDerivAt.congr_of_eventuallyEq
    ((hκ.differentiable two_ne_zero _).hasFDerivAt.hasLineDerivAt (l', J')) (.of_forall h2)

omit [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
/-- **The equations in the directions of the pairs** near a centre. -/
private theorem IsCentre.exists_continuousOn_pair (hB : IsSobolevPiece I T.frame univ B)
    (hu : P.IsCentre u) (h0 : S.theory.IsField u) (c : Λ → (M → PairSpace) → Φ) (l₀ : Λ) :
    ∃ D : Λ × S.pairs.secondJets → S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume,
      ContinuousOn D {y | ∃ w, S.pairs.IsSecondJet y.2.1 w} ∧
      ∀ l (J : S.pairs.secondJets) w, S.pairs.IsSecondJet J.1 w → ∀ (J' : S.pairs.jets) w',
        HasCompactSupport w' → S.pairs.IsJet J'.1 w' → ∀ᵐ x ∂T.volume,
          HasDerivAt (fun s : ℝ => (P.problem c).sliceEquation (l₀ + l, u + w)
            (s • ((0 : Λ), w')) x) (D (l, J) J' x) 0 := by
  obtain ⟨D, hD, h⟩ := exists_continuous_isEquationDeriv hB P.isSmoothFamily_metric
    P.isCompact_core (fun l x hx => P.metric_eq_one l hx) h0
  obtain ⟨G, hG, h'⟩ := hu.exists_continuousOn_termDeriv
  have h1 : Continuous fun y : Λ × S.pairs.secondJets => (l₀ + y.1, y.2) :=
    (continuous_const.add continuous_fst).prodMk continuous_snd
  refine ⟨fun y => D (l₀ + y.1, S.pairs.toJet y.2) + G (l₀ + y.1, y.2) ∘L S.pairs.jetValue,
    ((hD.comp ((continuous_const.add continuous_fst).prodMk (S.pairs.toJet.continuous.comp
      continuous_snd))).continuousOn).add ((hG.comp h1.continuousOn fun y hy => hy).clm_comp
        continuousOn_const), fun l J w hJ J' w' hw' hJ' => ?_⟩
  filter_upwards [h (l₀ + l) (S.pairs.toJet J) w hJ.fst J' w' hJ',
    (h' (l₀ + l) J w hJ).2 J' w' hw' hJ', Lp.coeFn_add (D (l₀ + l, S.pairs.toJet J) J')
      (G (l₀ + l, J) (S.pairs.jetValue J'))] with x h2 h3 h4
  refine (hasDerivAt_sliceEquation_zero (P := P.problem c) (z := (l₀ + l, u + w))
    (hu.isSmooth.add hJ.fst.isSmooth) hJ'.isSmooth h3).congr_deriv (Eq.trans ?_ h4.symm)
  rw [Pi.add_apply, h2]
  rfl

/-- The linearised problems near a solution are continuous in the parameter and the variation. -/
private theorem IsCentre.exists_continuousOn_isTestLinearization
    (hB : IsSobolevPiece I T.frame univ B) (hu : P.IsCentre u) (hc : S.theory.IsCondition c)
    (h0 : (P.problem c).IsSolution (l₀, u)) :
    ∃ A : Λ × S.pairs.secondJets → Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ,
      ContinuousOn A {y | ∃ w, S.pairs.IsSecondJet y.2.1 w} ∧
        ∀ l (J : S.pairs.secondJets) w, S.pairs.IsSecondJet J.1 w →
          IsTestLinearization (P.problem c) (l₀ + l, u + w) (A (l, J)) := by
  have h1 := hu.exists_continuous_parameter hB h0.equation_eq_zero
  have h2 := hu.exists_continuousOn_pair hB h0.isField c l₀
  have h3 := exists_continuous_condition hc h0.isField l₀
  obtain ⟨N, hN, hN'⟩ := h1
  obtain ⟨D, hD, hD'⟩ := h2
  obtain ⟨K, hK, hK'⟩ := h3
  have h4 := exists_continuousOn_operator hN.continuousOn hD hK.continuousOn
  obtain ⟨A, hA, h⟩ := h4
  refine ⟨A, hA, fun l J w hJ =>
    ⟨fun l' => ?_, fun {J' w'} hw' hJ' => ?_, fun l' {J' w'} hJ' => ?_⟩⟩
  · rw [(h _).1]
    exact hN' l J w hJ l'
  · rw [(h _).2.1]
    exact hD' l J w hJ J' w' hw' hJ'
  · rw [(h _).2.2]
    exact hK' l J w hJ l' J' w' hJ'

/-- **The linearised problems near a solution** are near that at the solution. -/
theorem IsCentre.exists_isTestLinearization (hB : IsSobolevPiece I T.frame univ B)
    (hu : P.IsCentre u) (hc : S.theory.IsCondition c) (h0 : (P.problem c).IsSolution (l₀, u))
    {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hL : (P.problem c).IsLinearization (l₀, u) L) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ l v, ‖l - l₀‖ ≤ δ → S.IsWithin δ v u →
      ∃ L', IsTestLinearization (P.problem c) (l, v) L' ∧ ‖L' - L‖ ≤ ε := by
  have h0 := hu.exists_continuousOn_isTestLinearization hB hc h0
  obtain ⟨A, hA, h⟩ := h0
  have h1 : A (0, 0) = L := by
    refine IsTestLinearization.eq ?_ hL
    have h2 := h 0 0 0 .zero
    rwa [add_zero, add_zero] at h2
  have h2 := exists_norm_sub_le (X := Λ) (Y := S.pairs.secondJets)
    (Z := Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ)
    (p := fun J => ∃ w, S.pairs.IsSecondJet J.1 w) hA ⟨0, .zero⟩ h1 hε
  obtain ⟨δ, hδ, h2⟩ := h2
  refine ⟨δ, hδ, fun l v hl ⟨J, hJ, hJδ⟩ => ⟨A (l - l₀, J), ?_, h2 _ _ hl hJδ ⟨_, hJ⟩⟩⟩
  have h3 := h (l - l₀) J _ hJ
  have h4 : u + (fun x => v x - u x) = v := funext fun x => add_sub_cancel _ _
  rwa [add_sub_cancel, h4] at h3

end SpincBundle.Family

end FurtherProofs.MonopoleKnot
