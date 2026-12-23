/-
Regularity of the linearised monopole equations for the metrics of a smooth family.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Dirac
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.FieldMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.SliceBundles
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.OtherMetric
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.NearTransforms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slices.Derivative

/-!
# Regularity of the linearised equations

Let the linearised problem of a family at a centre carry a pair of class `L²_1` to a section of
class `L²_1`.  Then the pair is of class `L²_2`.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsCentre.exists_toJet_eq`: the regularity.
-/

open scoped Manifold ContDiff NNReal ENNReal Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {n : ℕ}
  {T T₁ : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {F : MetricBundle T V} {F₁ : MetricBundle T₁ V} {F' : MetricBundle T W}
  {F₁' : MetricBundle T₁ W} {Y : M → V ≃L[ℝ] V} {C C' : ℝ≥0} {γ : Fin n → V →L[ℝ] W}
  {P : V →ₗ[ℝ] V →ₗ[ℝ] W} {a : M → V} {τ : M → ℝ} {N N' : ℝ}

omit [SigmaCompactSpace M] in
/-- Sections of class `L²_2` for two metrics. -/
private theorem exists_secondJets_symm (hY : IsJetField F F₁ (fun x => (Y x : V →L[ℝ] V)) C)
    (hY' : IsSecondJetField F₁ F (fun x => ((Y x).symm : V →L[ℝ] V)) C) :
    ∃ Φ : F.jets →L[ℝ] F₁.jets, (∀ (J : F.jets) w, F.IsJet J.1 w →
        F₁.IsJet (Φ J).1 fun x => Y x (w x)) ∧
      ∀ (J : F.jets) (L : F₁.secondJets), F₁.toJet L = Φ J → ∃ L', F.toJet L' = J := by
  obtain ⟨Φ, -, -, h1, h2, -⟩ := hY.exists_jetEquiv hY'.toIsJetField
    (fun x p => (Y x).symm_apply_apply p) fun x p => (Y x).apply_symm_apply p
  obtain ⟨Φ', -, h3⟩ := hY'.exists_secondJetMap
  refine ⟨Φ, h1, fun J L hL => ⟨Φ' L, ?_⟩⟩
  have h4 (L : F₁.secondJets) : F.toJet (Φ' L) = Φ.symm (F₁.toJet L) := by
    refine secondJets_induction (P := fun L => F.toJet (Φ' L) = Φ.symm (F₁.toJet L))
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun L w _ hw => ?_) L
    exact Subtype.ext ((h3 L w hw).fst.eq (h2 (F₁.toJet L) w hw.fst))
  rw [h4, hL]
  exact Φ.symm_apply_apply J

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [FiniteDimensional ℝ V] in
/-- The images of sections which are bounded with their covariant derivatives. -/
private theorem isBounded_apply (ha : F.IsBounded a)
    (hY : IsJetField F F₁ (fun x => (Y x : V →L[ℝ] V)) C) : F₁.IsBounded fun x => Y x (a x) := by
  obtain ⟨B, hB⟩ := ha.exists_bound
  refine ⟨hY.isSmooth ha.isSmooth, C * (B + B), fun x => ⟨?_, ?_⟩⟩
  · refine ((Y x : V →L[ℝ] V).le_of_opNorm_le (hY.norm_le x) _).trans
      (mul_le_mul_of_nonneg_left ?_ C.2)
    exact (hB x).1.trans (le_add_of_nonneg_right ((norm_nonneg _).trans (hB x).1))
  · exact (hY.norm_gradient_le x ha.isSmooth).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hB x).2 (hB x).1) C.2)

/-- Regularity of order two for another metric. -/
private theorem exists_toJet_eq (hY : IsJetField F F₁ (fun x => (Y x : V →L[ℝ] V)) C)
    (hY' : IsSecondJetField F₁ F (fun x => ((Y x).symm : V →L[ℝ] V)) C)
    (hF : IsJetField F' F₁' (fun _ => .id ℝ W) C') (hγ : IsParallelSymbol F₁ F₁' γ)
    (hγ' : PropertyP.IsDiracSymbol γ) (hP : IsParallelPairing F₁ F₁ F₁' P) (ha : F.IsBounded a)
    (hN : F₁.IsCurvatureBound N) (hN' : F₁.forms.IsCurvatureBound N')
    (hτ : IsSecondExhaustion T₁ τ) {D : F.jets →L[ℝ] Lp W 2 T.volume}
    (hD : ∀ (J : F.jets) w, F.IsJet J.1 w → D J =ᵐ[T.volume] fun x =>
      ∑ i, γ i (F₁.deriv i (fun y => Y y (w y)) x) + P (Y x (a x)) (Y x (w x)))
    {J : F.jets} {K : F'.jets} (hJK : D J = F'.jetValue K) : ∃ L : F.secondJets, F.toJet L = J := by
  replace ha := isBounded_apply ha hY
  obtain ⟨Φ, h1, h2⟩ := exists_secondJets_symm hY hY'
  obtain ⟨Ψ, -, -, h3⟩ := hF.exists_jetMap
  obtain ⟨ι, hι⟩ := PropertyP.exists_lpEquiv (W := W) hY.volume_le hY.one_le hY'.volume_le
    hY'.one_le
  have hac := (Measure.absolutelyContinuous_of_le_smul hY.volume_le).ae_le
  have h4 (J : F.jets) :
      F₁.diracOperator γ 0 (Φ J) + F₁'.jetValue (pairJets hP ha (Φ J)) = ι (D J) := by
    refine jets_induction (P := fun J => F₁.diracOperator γ 0 (Φ J) +
      F₁'.jetValue (pairJets hP ha (Φ J)) = ι (D J)) (isClosed_eq (by fun_prop) (by fun_prop))
      (fun J w _ hJ => Lp.ext ?_) J
    have h5 : F₁.jetValue (Φ J) =ᵐ[T₁.volume] fun x => Y x (w x) := (h1 J w hJ).fst_ae_eq
    filter_upwards [(h1 J w hJ).coeFn_diracOperator γ, coeFn_jetValue_pairJets hP ha (Φ J), h5,
      hι (D J), hac (hD J w hJ), Lp.coeFn_add (F₁.diracOperator γ 0 (Φ J))
        (F₁'.jetValue (pairJets hP ha (Φ J)))] with x h6 h7 h8 h9 h10 h11
    rw [h11, Pi.add_apply, h6, h7, h8, h9, h10]
  have h5 : ι (F'.jetValue K) = F₁'.jetValue (Ψ K) :=
    Lp.ext ((hι (F'.jetValue K)).trans (h3 K).symm)
  obtain ⟨L, hL, -⟩ := hγ.exists_secondJets hγ' hN hN' hτ (J := Φ J)
    (K := Ψ K - pairJets hP ha (Φ J)) (by rw [map_sub, ← h5, ← hJK, ← h4, add_sub_cancel_right])
  exact h2 J L hL

end FurtherProofs.InstantonKnot.MetricBundle

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {K : Set M} {u : M → PairSpace}

/-- Smooth values of the equations are smooth for other metrics. -/
private theorem isSmooth_stretch {G : T.Stretch} {f : M → PairSpace} (h : S.targets.IsSmooth f) :
    (S.stretch G).targets.IsSmooth f := by
  obtain ⟨h1, h2⟩ := MetricBundle.isSmooth_prod.1 h
  refine MetricBundle.isSmooth_prod.2 ⟨fun k => (h1 k).congr fun x _ => PiLp.ext fun i => ?_, h2⟩
  exact ((MetricBundle.trivial (T.stretch G) ℝ).values_turn_apply k x (f x).fst i).trans
    ((MetricBundle.trivial T ℝ).values_turn_apply k x (f x).fst i).symm

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- The values of the equations of class `L²_1` for another metric. -/
private theorem exists_isJetField_targets {G : T.Stretch} (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) :
    ∃ C, IsJetField S.targets (S.stretch G).targets (fun _ => ContinuousLinearMap.id ℝ _) C := by
  obtain ⟨C₀, h1, h2, -⟩ := G.exists_volume_le hK h
  have h3 := isIdentification_targets (S.isIdentification_minus hK.isClosed h)
  refine MetricBundle.exists_isJetField (S := G.toFun) (fun _ _ => rfl) G.stronglyMeasurable_apply
    (fun _ => G.exists_abs_le) (fun u hu => isSmooth_stretch hu) h1 h2 hK (B' := 1)
      (fun x _ => ContinuousLinearMap.norm_id_le)
      fun x hx => ⟨ContinuousLinearMap.norm_id_le, fun u hu => congrArg norm ?_⟩
  exact (h3.gradient_comp hx ((isSmooth_stretch hu).isDiffAt x)).symm

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {G : Λ → T.Stretch} {l : Λ}
  (hG : MetricFrame.IsSmoothFamily G) (hK : IsCompact K) (h1 : ∀ l, ∀ x ∉ K, (G l).toFun x = 1)
  {N N' : ℝ} {τ : M → ℝ}

include hG hK h1 in
/-- Regularity of order two of the linearised equations for the metrics of a smooth family. -/
private theorem exists_toJet_eq (hN : S.pairs.IsCurvatureBound N)
    (hN' : S.pairs.forms.IsCurvatureBound N') (hτ : IsSecondExhaustion T τ)
    (hu : S.pairs.IsBounded u) {D : S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume}
    (hD : S.IsEquationDeriv (G l) u D) {J : S.pairs.jets} {J' : S.targets.jets}
    (h : D J = S.targets.jetValue J') : ∃ L : S.pairs.secondJets, S.pairs.toJet L = J := by
  obtain ⟨C, hC⟩ := (S.isFamilyEquiv_pairs hG h1).exists_isSecondJetField hG hK h1 l
  obtain ⟨hY, hY'⟩ := hC.self_of_nhds
  obtain ⟨C', hF⟩ := exists_isJetField_targets (S := S) hK (h1 l)
  obtain ⟨R, hR⟩ := (S.isFamilyEquiv_pairs hG h1).exists_isCurvatureBound hG hK l hN
  obtain ⟨R', hR'⟩ := ((S.isFamilyEquiv_pairs hG h1).forms hG h1).exists_isCurvatureBound hG hK l
    hN'
  refine MetricBundle.exists_toJet_eq hY.toIsJetField hY' hF
    (S.stretch (G l)).isParallelSymbol_pairSymbol isDiracSymbol_pairSymbol
    (S.stretch (G l)).isParallelPairing_pairProduct hu hR.self_of_nhds hR'.self_of_nhds
    (hτ.stretch hK (h1 l)) (fun J w hJ => (hD J w hJ).mono fun x hx => hx.trans ?_) h
  have e (v : M → PairSpace) : stretchPair (G l) v = fun x => stretchEquiv (G l) x (v x) :=
    funext fun x => (stretchEquiv_apply (G l) v x).symm
  rw [e u, e w]
  rfl

variable {κ : Type*} [Finite κ] {e : κ → S.End} [FiniteDimensional ℝ Λ] {P : S.Family Λ} {Φ : Type*}
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {c : Λ → (M → PairSpace) → Φ}
  {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] in
/-- The curvature of pairs and of one-forms with values in pairs is bounded. -/
private theorem exists_isCurvatureBound_pairs (he : IsEndSystem τ fun k => (e k).toMetricEnd) :
    (∃ N, S.pairs.IsCurvatureBound N) ∧ ∃ N, S.pairs.forms.IsCurvatureBound N := by
  refine ⟨he.exists_isCurvatureBound fun k => (e k).isSliceBundle_pairs,
    he.exists_isCurvatureBound (F₁ := fun k => (e k).datum.pairs.prod (e k).datum.pairs.forms)
      (ρ := (LinearIsometryEquiv.piLpCongrRight 2 fun _ => slicePair).trans (consForm 3 _).symm)
      fun k => ?_⟩
  obtain ⟨G, hG, hρ⟩ := (e k).isSliceBundle_pairs
  exact ⟨G.forms, hG.forms, (MetricBundle.isParallel_consForm _).symm.comp hρ.forms⟩

/-- **Regularity of order two** of the linearised problem at a centre. -/
theorem Family.IsCentre.exists_toJet_eq (he : IsEndSystem τ fun k => (e k).toMetricEnd)
    (hu : P.IsCentre u) (hL : (P.problem c).IsLinearization (l, u) L) {J : S.pairs.jets}
    {J' : S.targets.jets} (h : (L (0, J)).1 = S.targets.jetValue J') :
    ∃ L' : S.pairs.secondJets, S.pairs.toJet L' = J := by
  obtain ⟨C, hC⟩ := he.exists_isSobolevPiece_univ
  obtain ⟨D, β, hD, hDβ⟩ := hu.exists_linearization_eq hC hL
  obtain ⟨⟨N, hN⟩, N', hN'⟩ := exists_isCurvatureBound_pairs he
  refine SpincBundle.exists_toJet_eq P.isSmoothFamily_metric P.isCompact_core
    (fun l x hx => P.metric_eq_one l hx) hN hN' he.isSecondExhaustion hu.isBounded hD (J := J)
      (J' := J' - β J) ?_
  rw [map_sub, ← h, hDβ, add_sub_cancel_right]

end FurtherProofs.MonopoleKnot.SpincBundle
