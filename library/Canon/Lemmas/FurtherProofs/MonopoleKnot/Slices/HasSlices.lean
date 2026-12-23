/-
Slices for the monopoles of a family on a four-manifold with cylindrical ends.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.OfSecondEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.PhaseGap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.WithLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.BaseFields
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.Convergence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Family
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slices.BoundedZeros
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slices.Regular

/-!
# The monopoles of a family have slices

Let a family of metrics and perturbations on a four-manifold with cylindrical ends be regular on
the ends.  Its monopoles with given limits and a given dimension have slices: each of them has a
gauge transform which tends exponentially to its limits, and near this transform the equations with
gauge fixing are a smooth map on the variations of class `L²_2` whose small zeros are monopoles with
the same limits and of the same dimension.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsCentre.isBounded_gradient_snd`: the spinor of a
  centre.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularSlices.hasSecondSlices`: the slices.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The projection along a vector. -/
private theorem exists_projection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V →L[ℝ] ℝ) {e : V} (he : f e = 1) :
    ∃ A : V →L[ℝ] V, (∀ p, f p = 0 → A p = p) ∧ ∀ r : ℝ, A (r • e) = 0 :=
  ⟨.id ℝ V - f.smulRight e, fun p hp => by simp [hp], fun r => by simp [he]⟩

/-- The projection which forgets the gauge fixing. -/
private theorem exists_forget : ∃ A : PairSpace →L[ℝ] PairSpace,
    (∀ p : PairSpace, p.fst 0 = 0 → A p = p) ∧
      ∀ r : ℝ, A (toLp 2 (toLp 2 (Fin.cons r 0), 0)) = 0 := by
  let f : PairSpace →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 ∘L WithLp.fstL 2 ℝ _ _
  obtain ⟨A, h1, h2⟩ := exists_projection f (e := toLp 2 (toLp 2 (Fin.cons 1 0), 0)) rfl
  refine ⟨A, fun p hp => h1 p hp, fun r => (congrArg A ?_).trans (h2 r)⟩
  refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) (smul_zero r).symm)
  exact Fin.cases (mul_one r).symm (fun i => (mul_zero r).symm) i

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ} {c : Λ → (M → PairSpace) → Φ}

/-- Pairs which are bounded with their derivatives are fields. -/
private theorem isField_of_isBounded {u : M → PairSpace} (hu : S.pairs.IsBounded u) :
    S.theory.IsField u :=
  ⟨hu.isSmooth, hu.exists_bound.imp fun _ hC x => (hC x).1⟩

/-- Gauge equivalent pairs which are bounded with their derivatives are transforms by a gauge
transformation whose form is so. -/
private theorem exists_secondGaugeGroup {u v : M → PairSpace} (hu : S.pairs.IsBounded u)
    (hv : S.pairs.IsBounded v) (h : IsGaugeEquivalent T u v) :
    ∃ g : secondGaugeGroup T, turn g.1 u = v := by
  obtain ⟨g, rfl⟩ := exists_turn_eq (isField_of_isBounded hu) (isField_of_isBounded hv) h
  have h1 : gaugeForm T (fun y => (g.1 y : ℂ)) = fun x => (u x).fst - (turn g u x).fst :=
    funext fun x => (sub_sub_cancel _ _).symm
  exact ⟨⟨g, (congrArg _ h1).mpr ((MetricBundle.isBounded_prod.1 hu).1.sub
    (MetricBundle.isBounded_prod.1 hv).1)⟩, rfl⟩

namespace SpincBundle.Family

/-- The equation has no part in the direction of the functions. -/
private theorem equation_fst_zero (z : Λ × (M → PairSpace)) (x : M) :
    ((P.problem c).equation z x).fst 0 = 0 :=
  (zero_add _).trans (P.term_fst_zero _ _ x)

omit [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] in
/-- The gauge fixing is linear. -/
private theorem fixing_zero (G : T.Stretch) (u : M → PairSpace) (x : M) :
    S.theory.fixing G u 0 x = 0 := by
  have h := theory_fixing_smul (S := S) G u (v := 0) MetricBundle.isSmooth_zero 0 x
  rwa [zero_smul, zero_smul] at h

/-- Zeros of the equation with gauge fixing solve the equation. -/
private theorem equation_eq_zero {l₀ l : Λ} {u v : M → PairSpace}
    (h : ∀ x, S.theory.equation (P.metric (l₀ + l)) (u + v) x + P.term (l₀ + l) (u + v) x +
      S.theory.fixing (P.metric (l₀ + l)) u v x = 0) :
    (P.problem c).equation ((l₀, u) + (l, v)) = 0 := by
  obtain ⟨A, h1, h2⟩ := exists_forget
  funext x
  have h3 : A ((P.problem c).equation ((l₀, u) + (l, v)) x +
    S.theory.fixing (P.metric (l₀ + l)) u v x) = A 0 := congrArg A (h x)
  have h4 : A (S.theory.fixing (P.metric (l₀ + l)) u v x) = 0 := h2 _
  rwa [map_add, h4, add_zero, h1 _ (equation_fst_zero _ x), map_zero] at h3

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {κ : Type*} [Finite κ] {N : κ → SliceDatum} {ε : κ → ℝ}
  {W : S.Ends N ε} {l₀ : Λ} {u : M → PairSpace} {Ψ : Λ × S.pairs.secondJets → S.targets.jets}

/-- The linearised problems near a centre are near that at the centre. -/
private theorem HasRegularSlices.eventually_norm_sub_le (hP : P.HasRegularSlices W c)
    (hu : P.IsCentre u) (hΨ : (P.problem c).IsSecondEquation S.targets (l₀, u) Ψ)
    {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hL : (P.problem c).IsLinearization (l₀, u) L) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 (0 : Λ × S.pairs.secondJets), ∀ w
      (L' : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ), S.pairs.IsSecondJet y.2.1 w →
      (P.problem c).IsLinearization ((l₀, u) + (y.1, w)) L' → ‖L' - L‖ ≤ δ := by
  obtain ⟨A, h1, h2⟩ := exists_forget
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  exact hΨ.eventually_norm_sub_le (A := A) (fun z x => h1 _ (equation_fst_zero z x))
    (fun G u w x => h2 _) (fixing_zero (S := S))
    hP.isCondition (isField_of_isBounded hu.isBounded) hL
    (fun ε hε => hu.eventually_norm_sub_le hC hL hε) hδ

variable [FiniteDimensional ℝ Φ]

/-- **The dimension** does not change near a centre. -/
private theorem HasRegularSlices.eventually_hasDimension (hP : P.HasRegularSlices W c)
    (hu : P.IsCentre u) (hΨ : (P.problem c).IsSecondEquation S.targets (l₀, u) Ψ) {d : ℤ}
    (hd : (P.problem c).HasDimension (l₀, u) d) :
    ∀ᶠ y in 𝓝 (0 : Λ × S.pairs.secondJets), ∀ w, S.pairs.IsSecondJet y.2.1 w →
      (P.problem c).IsSolution ((l₀, u) + (y.1, w)) →
        (P.problem c).HasDimension ((l₀, u) + (y.1, w)) d := by
  have : CompleteSpace Φ := FiniteDimensional.complete ℝ Φ
  obtain ⟨L, hL, hF, rfl⟩ := hd
  obtain ⟨δ, hδ, h1⟩ := (NormedAddCommGroup.nhds_basis_norm_lt L).eventually_iff.1
    (FloerAnalysis.eventually_isFredholm_index_eq hF)
  filter_upwards [hP.eventually_norm_sub_le hu hΨ hL (half_pos hδ)] with y hy w hw hz
  obtain ⟨L', hL'⟩ := W.exists_isLinearization hP.isRegular hP.hasEnds hz hP.isCondition
  exact ⟨L', hL', h1 ((hy w L' hw hL').trans_lt (half_lt_self hδ))⟩

variable {x : ∀ k, (N k).CriticalClass} {d : ℤ} {y : ∀ k, MonopoleFloer.Field (N k).Slice}
  {Ψ' : Type*} [NormedAddCommGroup Ψ'] [NormedSpace ℝ Ψ'] {b : Λ → (M → PairSpace) → Ψ'}
  {U : Set Ψ'}

/-- **Small zeros of the equation with gauge fixing** are monopoles with the same limits and of the
same dimension. -/
private theorem HasRegularSlices.eventually_mem_solutions (hP : P.HasRegularSlices W c)
    (hu : P.IsCentre u) (hΨ : (P.problem c).IsSecondEquation S.targets (l₀, u) Ψ)
    (hy : ∀ k, MonopoleFloer.IsSmoothField (y k)) (huy : IsAsymptotic W.toEnd u y)
    (hb : S.theory.IsCondition b) (hU : IsOpen U) (hz : (l₀, u) ∈ (P.problem c).solutions
      {z | z ∈ W.ofDimension (P.problem c) x d ∧ b z.1 z.2 ∈ U}) :
    ∀ᶠ z in 𝓝 (0 : Λ × S.pairs.secondJets), Ψ z = 0 → ∃ w, S.pairs.IsSecondJet z.2.1 w ∧
      S.pairs.IsBounded w ∧ (c (l₀ + z.1) (u + w) = 0 → (l₀, u) + (z.1, w) ∈
        (P.problem c).solutions {z | z ∈ W.ofDimension (P.problem c) x d ∧ b z.1 z.2 ∈ U}) := by
  obtain ⟨f, hf, hfb⟩ := hb.exists_contDiff hz.1.isField
  have h1 : ∀ᶠ z in 𝓝 (0 : Λ × S.pairs.secondJets), f (l₀ + z.1, S.pairs.toJet z.2) ∈ U := by
    have h1 : Continuous fun z : Λ × S.pairs.secondJets => f (l₀ + z.1, S.pairs.toJet z.2) :=
      hf.continuous.comp (by fun_prop)
    refine h1.continuousAt.eventually (hU.mem_nhds ?_)
    have h2 : u + (fun y => S.theory.inclusion ((0 : M → PairSpace) y)) = u :=
      funext fun y => add_zero _
    have h3 := hfb l₀ (S.pairs.toJet 0) 0 .zero
    rw [h2] at h3
    dsimp only [Prod.fst_zero, Prod.snd_zero]
    rw [add_zero, ← h3]
    exact hz.2.2
  have h2 : HasCompactSupport ((P.problem c).equation (l₀, u)) :=
    hz.1.equation_eq_zero ▸ HasCompactSupport.zero
  filter_upwards [h1, hP.eventually_hasDimension hu hΨ hz.2.1.2] with z h3 h4 h0
  obtain ⟨w, hw, hwb, -⟩ := hP.hasEnds.isAdapted.exists_isSecondJet_isBounded W.isEndSystem hy huy
    h2 hΨ h0
  obtain ⟨v, hv, h5⟩ := exists_isSecondJet_of_eq_zero hu.isSmooth hΨ h0
  obtain rfl := hw.fst.section_eq hv.fst
  refine ⟨w, hw, hwb, fun h6 => ?_⟩
  have h7 : (P.problem c).IsSolution ((l₀, u) + (z.1, w)) :=
    ⟨isField_of_isBounded (hu.isBounded.add hwb), equation_eq_zero h5, h6⟩
  exact ⟨h7, ⟨add_mem_withLimits hz.2.1.1 hu.isSmooth hwb.isSmooth
    ((Lp.memLp _).ae_eq hw.fst.fst_ae_eq) (hwb.exists_bound.imp fun C hC x => (hC x).1),
      h4 w hw h7⟩, (congrArg (· ∈ U) (hfb _ (S.pairs.toJet z.2) w hw.fst)).mpr h3⟩

/-- Slices at centres. -/
private theorem HasRegularSlices.exists_isSecondSlice (hP : P.HasRegularSlices W c)
    (hu : P.IsCentre u) (hy : ∀ k, MonopoleFloer.IsSmoothField (y k))
    (huy : IsAsymptotic W.toEnd u y) (hb : S.theory.IsCondition b) (hU : IsOpen U)
    (hz : (l₀, u) ∈ (P.problem c).solutions
      {z | z ∈ W.ofDimension (P.problem c) x d ∧ b z.1 z.2 ∈ U}) :
    ∃ Θ, (P.problem c).IsSecondSlice S.targets
      {z | z ∈ W.ofDimension (P.problem c) x d ∧ b z.1 z.2 ∈ U} (l₀, u) Θ := by
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨A, h5, h6⟩ := exists_forget
  have h7 : S.targets.jetValue 0 =ᵐ[T.volume] (P.problem c).equation (l₀, u) := by
    rw [map_zero, hz.1.equation_eq_zero]
    exact Lp.coeFn_zero _ _ _
  obtain ⟨Ψ, hΨ⟩ := hu.exists_isSecondEquation hC h7
  exact hΨ.exists_isSecondSlice (A := A) (fun z x => h5 _ (equation_fst_zero z x))
    (fun G u w x => h6 _) (fixing_zero (S := S)) hP.isCondition hz
    (hasContinuousFixing (P := P.problem c) P.isSmoothFamily_metric hu.isSmooth)
    (fun z hz => W.exists_isLinearization hP.isRegular hP.hasEnds hz.1 hP.isCondition)
    (fun L hL ε hε => hu.eventually_norm_sub_le hC hL hε)
    (fun L hL J J' h => hu.exists_toJet_eq (e := W.toEnd) W.isEndSystem hL h)
    (hP.eventually_mem_solutions hu hΨ hy huy hb hU hz)

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ Λ] in
/-- The spinor of a centre is bounded with two derivatives. -/
theorem IsCentre.isBounded_gradient_snd (hu : P.IsCentre u) :
    S.plus.forms.IsBounded (S.plus.gradient fun x => (u x).snd) := by
  obtain ⟨C, hC⟩ := hu.exists_orderSize_le 2
  have h1 : S.pairs.forms.IsBounded (S.pairs.gradient u) := by
    refine ⟨MetricBundle.isSmooth_gradient hu.isSmooth, C, fun x => ?_⟩
    have h2 := hC x
    rw [MetricBundle.orderSize_succ, MetricBundle.orderSize_succ, MetricBundle.orderSize_zero] at h2
    have h3 := le_add_self.trans h2
    exact ⟨enorm_le_coe.1 (le_self_add.trans h3), enorm_le_coe.1 (le_add_self.trans h3)⟩
  have h2 : IsParallel S.pairs S.plus (sndL 2 ℝ _ _).toLinearMap := isParallel_sndL
  exact (congrArg S.plus.forms.IsBounded (MetricBundle.gradient_map h2 hu.isSmooth)).mpr
    (h1.map h2.forms)

/-- **The monopoles of a family with regular ends have slices**, also those in an open region. -/
theorem HasRegularSlices.hasSecondSlices_of_condition (hP : P.HasRegularSlices W c)
    (x : ∀ k, (N k).CriticalClass) (d : ℤ) (hb : S.theory.IsCondition b) (hU : IsOpen U) :
    HasSecondSlices (P.problem c)
      {z | z ∈ W.ofDimension (P.problem c) x d ∧ b z.1 z.2 ∈ U} := by
  intro z hz hzb
  refine ⟨W.exists_hasPhaseGap_of_forall hP.isRegular hP.hasEnds x hP.exists_lt_time hz.1 hz.2.1.1,
    ?_⟩
  obtain ⟨V, -, -, h1⟩ := exists_countable_isConstantAfter (e := W.toEnd) W.isEndSystem
    hP.isRegular Λ
  obtain ⟨v, -, w, h2, hu, -, -, h3⟩ := h1 P hP.hasEnds z.1 z.2 hz.1.isField.1 _ hz.2.1.1
    hz.1.equation_eq_zero
  choose y hy hyw using h3
  obtain ⟨g, hg⟩ := exists_secondGaugeGroup hzb hu.isBounded h2
  have := W.isInvariant_ofDimension_of_condition (P := P) hP.isCondition hb x d U
  obtain ⟨Θ, hΘ⟩ := hP.exists_isSecondSlice hu (fun k => (hy k).smooth) ⟨hu.isSmooth, hyw⟩ hb hU
    (Problem.IsInvariant.mem_solutions hz (isField_of_isBounded hu.isBounded) h2)
  refine ⟨g, Θ, ?_, ?_⟩
  · rwa [hg]
  · rw [hg]
    exact hu.isBounded_gradient_snd

/-- The monopoles whose parameters lie in an open set have slices. -/
theorem HasRegularSlices.hasSecondSlices (hP : P.HasRegularSlices W c)
    (x : ∀ k, (N k).CriticalClass) (d : ℤ) {U : Set Λ} (hU : IsOpen U) :
    HasSecondSlices (P.problem c) {z | z ∈ W.ofDimension (P.problem c) x d ∧ z.1 ∈ U} :=
  hP.hasSecondSlices_of_condition x d (S.theory.isCondition_of_contDiff contDiff_id) hU

end SpincBundle.Family

end FurtherProofs.MonopoleKnot
