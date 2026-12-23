/-
Orientations over closed four-manifolds for all metrics and perturbations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.ClosedSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FieldSigns

/-!
# Orientations for all parameters

Over a closed four-manifold let a family of metrics and perturbations be given.  An orientation of
the linearised equations for one parameter is continued to all parameters.  If gauge transformations
keep the signs for this parameter, then they keep them for all parameters.

## Main results

* `FurtherProofs.InstantonKnot.Family.isFredholm_operator`: the linearised equations.
* `FurtherProofs.InstantonKnot.Family.Signs.IsInvariant.exists_sign_eq`: **orientations are
  continued**.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Filter Manifold MeasureTheory
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.PropertyP (FormSpace approximable mem_approximable_of_finiteDimensional)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- If an invertible operator with further unknowns and equations extends zero, then all operators
are limits of operators of finite rank. -/
private theorem mem_approximable_of_corner_eq_zero {X Y U W : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {S : X × U →L[ℝ] Y × W} (hS : corner S = 0) (hi : S.IsInvertible) (D : X →L[ℝ] Y) :
    D ∈ approximable X Y := by
  refine mem_approximable_of_finiteDimensional D (.inl ?_)
  refine FiniteDimensional.of_injective (LinearMap.snd ℝ Y W ∘ₗ S.toLinearMap ∘ₗ
    LinearMap.inl ℝ X U) fun x y hxy => ?_
  have h1 (x : X) : (S (x, 0)).1 = 0 := congrArg (fun L : X →L[ℝ] Y => L x) hS
  exact congrArg Prod.fst (hi.injective (Prod.ext ((h1 x).trans (h1 y).symm) hxy))

/-- Signs for moving classes orient each family of operators which lie in the classes. -/
private def orientationOf {X Y Z Z' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [TopologicalSpace Z] [TopologicalSpace Z'] {D : Z → X →L[ℝ] Y} {𝒟 : Z → Set (X →L[ℝ] Y)}
    {σ : Z → BorderFunction X Y} (h : OrientsMoving D 𝒟 σ) {K : Z' → X →L[ℝ] Y} {f : Z' → Z}
    (hf : Continuous f) (hK : ∀ z {p q : ℕ} (S : X × (Fin p → ℝ) →L[ℝ] Y × (Fin q → ℝ)),
      corner S = K z → S.IsInvertible → corner S ∈ 𝒟 (f z)) : Orientation K where
  sign z _ _ S := σ (f z) S
  sign_eq_one_or hS hi := mul_self_eq_one_iff.1 ((h.orients _).mul_self (hK _ _ hS hi) hi)
  sign_eq_mul_relSign hS hS' hi hi' :=
    (h.orients _).eq_mul_sign (hK _ _ hS hi) (hK _ _ hS' hi') hi hi'
  eventually_sign_eq {z p q S} hS hi := by
    obtain ⟨V, hV, h2⟩ := h.exists_nhds (f z)
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hi.eventually_nhds
    have h3 : ∀ᶠ S' in 𝓝 S, S' ∈ Metric.ball S r := Metric.ball_mem_nhds S hr
    filter_upwards [(hf.continuousAt.eventually hV).prod_inl_nhds S, h3.prod_inr_nhds z] with x hx
      hx' hc
    exact (h2 _ (mem_of_mem_nhds hV) _ hx (hK _ _ hS hi) (hK _ _ hc (hb _ hx')) fun R hR =>
      hb R ((convex_ball S r).segment_subset (Metric.mem_ball_self hr) hx' hR)).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}

namespace Family

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  (P : Family F Λ) (l : Λ) {A : M → FormSpace}

/-- **The linearised equations over a closed manifold** are Fredholm operators. -/
theorem isFredholm_operator (hA : F.theory.IsField A) : IsFredholm (P.operator l A) := by
  let G := P.metric l
  let e := (P.problem fun _ _ => ()).transferRebase P.isCompact_core fun _ => P.metric_eq_one l
  have h1 : (F.stretch G).theory.IsField (G.components A) :=
    (QuaternionBundle.isField_components P.isCompact_core fun _ => P.metric_eq_one l).2 hA
  obtain ⟨S, hS⟩ := (T.stretch G).exists_isSobolevPiece_of_isCompact isCompact_univ
  have hC := (F.stretch G).imaginaryForms.isEmbedded hS
  obtain ⟨Q, -, hQ, -⟩ := (P.rebase l).exists_perturbation l
  obtain ⟨L, hL, h2⟩ := (P.rebase l).exists_operator_eq l h1 hC
  have h3 : IsFredholm ((P.rebase l).operator l (G.components A)) := by
    have h4 := Perturbation.isFredholm_fieldOperator (P := Q) h1 hC
    rw [Perturbation.fieldOperator_eq_sliceDeriv h1 hC] at h4
    refine (ContinuousLinearMap.ext fun J => ?_ : _ = (P.rebase l).operator l _) ▸ h4
    exact ((h2 J).trans (linearization_apply_zero (P.rebase_metric_self l) hQ h1.1 hL h1.2 hC
      J)).symm
  have h4 (J : F.imaginaryForms.jets) : (P.rebase l).operator l (G.components A) (e.jets J) =
      e.values l (P.operator l A J) := by
    have h5 := e.fieldOperator_pairs (fun _ _ => rfl) hA (l := l) J
    rw [show e.isomorphism.pairs (l, A) = (l, G.components A) from
      Prod.ext rfl (Problem.transferRebase_field _ _ _ A)] at h5
    exact h5
  refine (ContinuousLinearMap.ext fun J => ?_ : _ = P.operator l A) ▸
    (FloerAnalysis.isFredholm_equiv_comp h3 e.jets (e.values l).symm).1
  exact (e.values l).symm_apply_eq.2 (h4 J)

variable {P l} {σ : Λ → BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}

/-- The linearised equation at any section is comparable with that at a connection. -/
private theorem corner_mem_comparable (hA : F.theory.IsField A) {z : Λ × (M → FormSpace)}
    {p q : ℕ} {S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)}
    (hS : corner S = (P.problem fun _ _ => ()).fieldOperator z) (hi : S.IsInvertible) :
    corner S ∈ comparable (P.operator z.1 A) := by
  obtain ⟨_, hC⟩ := T.exists_isSobolevPiece_of_isCompact isCompact_univ
  by_cases hz : F.theory.IsField z.2
  · rw [hS]
    exact P.operator_sub_mem z.1 hA hz ((hz.1.sub hA.1).1.memLp 4 (.of_compactSpace _))
      (F.imaginaryForms.isEmbedded hC)
  · rw [mem_comparable]
    exact sub_mem (mem_approximable_of_corner_eq_zero (hS.trans (if_neg hz)) hi _)
      (mem_approximable_of_corner_eq_zero (hS.trans (if_neg hz)) hi _)

/-- Signs for the operators which are comparable with the linearised equations at one connection
orient the linearised equations at all connections. -/
private def movingSigns (hA : F.theory.IsField A) (hσ : OrientsMoving (fun l => P.operator l A)
    (fun l => comparable (P.operator l A)) σ) : P.Signs univ :=
  orientationOf hσ (f := fun z => z.1.1) (LipschitzWith.continuous (K := 1) fun z w => by
    rw [ENNReal.coe_one, one_mul]
    exact le_max_left _ _) fun z _ _ _ hS hi => corner_mem_comparable hA (z := z.1) hS hi

/-- **The linearised equation at a gauge transform** of a connection. -/
private theorem operator_gaugeTransform (P : Family F Λ) (l : Λ) (hA : F.theory.IsField A)
    (g : F.boundedGaugeGroup) (J : F.imaginaryForms.jets) :
    P.operator l (F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A) (QuaternionBundle.conjugateJets g J) =
      QuaternionBundle.conjugateLp g.1 (P.operator l A J) := by
  obtain ⟨_, hC⟩ := T.exists_isSobolevPiece_of_isCompact isCompact_univ
  obtain ⟨L, hL, -⟩ := P.exists_operator_eq l hA (F.imaginaryForms.isEmbedded hC)
  have h1 := hL.gaugeTransform (P.isGaugeInvariant_problem
    (F.theory.isCondition_of_contDiff (f := fun _ : Λ => ()) contDiff_const)) hA g
  have h2 : P.operator l A = .fst ℝ _ Unit ∘L L ∘L .inr ℝ Λ _ := hL.fieldOperator_eq hA
  have h3 := h1.fieldOperator_eq (QuaternionBundle.isField_gaugeTransform g⁻¹ hA)
  rw [h2]
  refine (DFunLike.congr_fun h3 _).trans ?_
  exact congrArg (fun v => (Problem.conjugateValue Unit g.1 (L v)).1)
    ((Problem.conjugateVariation Λ g).symm_apply_apply (0, J))

/-- **Orientations are continued** to all parameters.  If gauge transformations keep the signs for
one parameter, they keep them for all parameters. -/
theorem Signs.IsInvariant.exists_sign_eq {Λ₀ : Type*} [NormedAddCommGroup Λ₀] [NormedSpace ℝ Λ₀]
    [FiniteDimensional ℝ Λ₀] {P₀ : Family F Λ₀} {o₀ : P₀.Signs univ} (ho₀ : o₀.IsInvariant)
    {l₀ : Λ₀} (h : ∀ A, F.theory.IsField A → P₀.operator l₀ A = P.operator l A) :
    ∃ o : P.Signs univ, o.IsInvariant ∧ ∀ {A} (_ : F.theory.IsField A) {p q : ℕ}
      {S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
        Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)}, corner S = P.operator l A →
      S.IsInvertible →
        o.sign (⟨(l, A), trivial⟩ : T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ univ}) S =
        o₀.sign (⟨(l₀, A), trivial⟩ : T.FieldSpace {z : Λ₀ × (M → FormSpace) | z.2 ∈ univ}) S := by
  have h0 : F.theory.IsField 0 := ⟨QuaternionBundle.isConnection_zero, 0, fun _ => norm_zero.le⟩
  obtain ⟨_, hC⟩ := T.exists_isSobolevPiece_of_isCompact isCompact_univ
  replace hC := F.imaginaryForms.isEmbedded hC
  have hm := isMoving_comparable (P.continuous_operator h0 hC) fun l => P.isFredholm_operator l h0
  obtain ⟨σ₀, hσ₀, h1⟩ := o₀.exists_orients (S' := {A | F.theory.IsField A}) l₀ (subset_univ _) hC
    (fun A hA B hB => ⟨⟨(hB.1.sub hA.1).1.memLp 2 (.of_compactSpace _), by
      obtain ⟨a, ha⟩ := hA.2
      obtain ⟨b, hb⟩ := hB.2
      exact ⟨b + a, fun x => (norm_sub_le _ _).trans (add_le_add (hb x) (ha x))⟩⟩,
      fun t => isField_line hA hB t⟩)
    (hm.isOperatorClass l) h0 h0 ((h 0 h0).symm ▸ self_mem_comparable _)
  obtain ⟨σ, hσ, h2⟩ := hm.exists_orientsMoving hσ₀
  have h3 {A} (hA : F.theory.IsField A) {p q : ℕ}
      {S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
        Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)} (hS : corner S = P.operator l A)
      (hi : S.IsInvertible) : σ l S =
        o₀.sign (⟨(l₀, A), trivial⟩ : T.FieldSpace {z : Λ₀ × (M → FormSpace) | z.2 ∈ univ}) S := by
    rw [← h1 hA hA S (hS.trans (h A hA).symm) hi,
      h2 S (corner_mem_comparable h0 (z := (l, A)) hS hi) hi, one_mul]
  refine ⟨movingSigns h0 hσ, fun g z z' hz hz' p q L hL hi => ?_, fun hA _ _ _ => h3 hA⟩
  let o (A : M → FormSpace) : Orientation fun m => P.operator m A :=
    orientationOf hσ continuous_id fun m _ _ S => corner_mem_comparable h0 (z := (m, A))
  have hg := QuaternionBundle.isField_gaugeTransform g⁻¹ hz
  have h4 : (o z.1.2).IsTurned (o (F.gaugeTransform (fun x => (g.1.1 x)⁻¹) z.1.2)) l l
      (QuaternionBundle.conjugateJets g) (QuaternionBundle.conjugateLp g.1).toContinuousLinearEquiv
      1 := by
    refine ⟨P.operator_gaugeTransform l hz g, fun {p q S} hS hi => ?_⟩
    refine (h3 hg (Orientation.corner_carried_eq (P.operator_gaugeTransform l hz g) hS)
      (isInvertible_carried hi)).trans (Eq.trans ?_ (one_mul _).symm)
    exact (ho₀ g ⟨(l₀, z.1.2), trivial⟩ ⟨(l₀, _), trivial⟩ hz rfl (hS.trans (h _ hz).symm)
      hi).trans (h3 hz hS hi).symm
  have h5 := h4.of_preconnectedSpace (P.continuous_operator hz hC) (P.continuous_operator hg hC)
    (fun m => P.isFredholm_operator m hz) (fun _ => continuous_const)
    (fun m => P.operator_gaugeTransform m hz g) z.1.1
  refine (congrArg (σ · _) (congrArg Prod.fst hz')).trans ?_
  exact (h5.sign_carried hL hi).trans (one_mul _)

end Family

end FurtherProofs.InstantonKnot
