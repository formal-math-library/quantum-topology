/-
The derivatives of the perturbations on the necks of a four-manifold near a pair.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.SliceDerivative
import Canon.Lemmas.FurtherProofs.MonopoleKnot.SecondOrder.NeckTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slices.LineDerivative

/-!
# The derivatives of the perturbations on necks

Near a pair which is constant far out on a neck, the derivatives of the perturbation on the neck act
on the square-integrable pairs and on those of class `L²_1`.  They are continuous in the variations
of class `L²_2`.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.NeckTerm.exists_continuousOn_operator`: the operators.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs

namespace InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] [T2Space N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M} {δ c : ℝ} {χ : N → ℝ} {χ' : M → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {G : MetricBundle T W} {G' : MetricBundle T' W}

/-- An operator over a manifold, carried to another one by cut-offs. -/
private def cutOperator (h : T'.IsSharedCutoff T j δ χ χ') {φ : N → ℝ} {φ' : M → ℝ}
    (h₂ : T'.IsSharedCutoff T j c φ φ') (b : ℝ) (B : Lp V 2 T'.volume →L[ℝ] Lp W 2 T'.volume) :
    Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume :=
  b • h₂.symm.cutLp W ∘L B ∘L h.cutLp V

/-- The operator on sections of class `L²_1`. -/
private theorem exists_jetValue_cutOperator (h : T'.IsSharedCutoff T j δ χ χ')
    (hF : F'.IsIdentification F j) {φ : N → ℝ} {φ' : M → ℝ} (h₂ : T'.IsSharedCutoff T j c φ φ')
    (hG : G'.IsIdentification G j) (b : ℝ) {B : Lp V 2 T'.volume →L[ℝ] Lp W 2 T'.volume}
    {β : F'.jets →L[ℝ] G'.jets} (hβ : ∀ K, G'.jetValue (β K) = B (F'.jetValue K)) :
    ∃ β' : F.jets →L[ℝ] G.jets, ∀ K, G.jetValue (β' K) =
      cutOperator h h₂ b B (F.jetValue K) := by
  refine ⟨b • h₂.symm.cutJets hG.symm ∘L β ∘L h.cutJets hF, fun K => ?_⟩
  refine (map_smul G.jetValue b _).trans (congrArg (b • ·) ?_)
  refine (h₂.symm.jetValue_cutJets hG.symm _).trans (congrArg (h₂.symm.cutLp W) ?_)
  exact (hβ _).trans (congrArg B (h.jetValue_cutJets hF K))

omit [T2Space M] [FiniteDimensional ℝ W] in
/-- The values of the operator. -/
private theorem coeFn_cutOperator (h : T'.IsSharedCutoff T j δ χ χ')
    (hF : F'.IsIdentification F j) {φ : N → ℝ} {φ' : M → ℝ} (h₂ : T'.IsSharedCutoff T j c φ φ')
    (b : ℝ) {B : Lp V 2 T'.volume →L[ℝ] Lp W 2 T'.volume} {f : (N → V) → N → W}
    (hf : ∀ w : F'.testSections,
      B (F'.jetValue (F'.toJet (F'.testJet w))) =ᵐ[T'.volume] f w.1)
    {K : F.jets} {w : M → V} (hw : HasCompactSupport w) (hK : F.IsJet K.1 w) :
    cutOperator h h₂ b B (F.jetValue K) =ᵐ[T.volume] j.target.indicator fun x =>
      (b * φ (j.symm x)) • f (fun p => χ p • w (j p)) (j.symm x) := by
  set w' : F'.testSections := ⟨fun p => χ p • w (j p), h.isSmooth_smul_comp hF hK.isSmooth,
    h.hasCompactSupport_smul_comp hw⟩
  have h1 : h.cutLp V (F.jetValue K) = F'.jetValue (F'.toJet (F'.testJet w')) :=
    (h.jetValue_cutJets hF K).symm.trans (Lp.ext ((h.isJet_cutJets hF hK).fst_ae_eq.trans
      (MetricBundle.isSecondJet_testJet w').fst.fst_ae_eq.symm))
  have h2 := hf w'
  rw [← h1] at h2
  filter_upwards [Lp.coeFn_smul b (h₂.symm.cutLp W (B (h.cutLp V (F.jetValue K)))),
    h₂.symm.coeFn_cutLp (B (h.cutLp V (F.jetValue K))),
    h.symm.toIsIdentification.ae_comp h2] with x hx hx' hxK
  refine hx.trans ?_
  rw [Pi.smul_apply, hx', smul_smul]
  by_cases hxt : x ∈ j.target
  · rw [indicator_of_mem hxt, hxK hxt, ← h₂.apply_eq _ (j.map_target hxt), j.right_inv hxt]
  · rw [indicator_of_notMem hxt, h₂.symm.eq_zero hxt, mul_zero, zero_smul]

/-- **Continuous operators over a manifold**, carried to another one by cut-offs. -/
private theorem exists_continuousOn_cut (h : T'.IsSharedCutoff T j δ χ χ')
    (hc : T'.HasHessianBound χ c) (hF : F'.IsIdentification F j) {δ₂ : ℝ} {φ : N → ℝ} {φ' : M → ℝ}
    (h₂ : T'.IsSharedCutoff T j δ₂ φ φ') (hG : G'.IsIdentification G j) (b : ℝ)
    {B : F'.secondJets → Lp V 2 T'.volume →L[ℝ] Lp W 2 T'.volume}
    (hB : ContinuousOn B {J | ∃ v, F'.IsSecondJet J.1 v}) {f : (N → V) → (N → V) → N → W}
    (hf : ∀ (J : F'.secondJets) v, F'.IsSecondJet J.1 v →
      (∃ β : F'.jets →L[ℝ] G'.jets, ∀ K, G'.jetValue (β K) = B J (F'.jetValue K)) ∧
      ∀ w : F'.testSections, B J (F'.jetValue (F'.toJet (F'.testJet w))) =ᵐ[T'.volume] f v w.1) :
    ∃ A : F.secondJets → Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume,
      ContinuousOn A {J | ∃ v, F.IsSecondJet J.1 v} ∧
      ∀ (J : F.secondJets) v, F.IsSecondJet J.1 v →
        (∃ β : F.jets →L[ℝ] G.jets, ∀ K, G.jetValue (β K) = A J (F.jetValue K)) ∧
        ∀ (K : F.jets) w, HasCompactSupport w → F.IsJet K.1 w →
          A J (F.jetValue K) =ᵐ[T.volume] j.target.indicator fun x => (b * φ (j.symm x)) •
            f (fun p => χ p • v (j p)) (fun p => χ p • w (j p)) (j.symm x) := by
  set k := h.cutSecondJets (h.symm.hasHessianBound hc) hF
  have hk {J : F.secondJets} {v : M → V} (hJ : F.IsSecondJet J.1 v) :
      F'.IsSecondJet (k J).1 fun p => χ p • v (j p) :=
    h.isSecondJet_cutSecondJets (h.symm.hasHessianBound hc) hF hJ
  refine ⟨fun J => cutOperator h h₂ b (B (k J)), ?_, fun J v hJ => ⟨?_, fun K w hw hK =>
    coeFn_cutOperator h hF h₂ b (hf _ _ (hk hJ)).2 hw hK⟩⟩
  · have h1 : ContinuousOn (fun J => B (k J)) {J | ∃ v, F.IsSecondJet J.1 v} :=
      hB.comp k.continuous.continuousOn fun J ⟨v, hJ⟩ => ⟨_, hk hJ⟩
    exact (continuousOn_const.clm_comp (h1.clm_comp continuousOn_const)).const_smul b
  · exact (hf _ _ (hk hJ)).1.elim fun β hβ => exists_jetValue_cutOperator h hF h₂ hG b hβ

end InstantonKnot

namespace MonopoleKnot.SpincBundle.NeckTerm

open InstantonKnot InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} (N : S.NeckTerm)
  {v w k : M → PairSpace}

/-- The derivative of the perturbation on the neck is that on the cylinder. -/
private theorem hasDerivAt_term_indicator {χ : ℝ → ℝ} (hχ : ∀ t ∈ tsupport N.weight, χ t = 1)
    {b : ℝ} (hb : b ≠ 0) (hv : S.pairs.IsSmooth (v + w)) (hk : S.pairs.IsSmooth k) (x : M) :
    HasDerivAt (fun s : ℝ => N.term N.weight (v + w + s • k) x)
      (N.map.target.indicator (fun x => (b * (b⁻¹ * N.weight (N.map.symm x).1)) •
        N.datum.pathEquiv (0, fun t => fieldDerivative N.datum.perturbation
          ![(N.datum.pathEquiv.symm fun p => χ p.1 • k (N.map p)).2 t] (χ t • N.slice v t +
            (N.datum.pathEquiv.symm fun p => χ p.1 • w (N.map p)).2 t)) (N.map.symm x)) x) 0 := by
  by_cases hx : x ∈ N.map.target
  · have h1 : (N.map.symm x).1 ∈ N.times := (N.source_map ▸ N.map.map_target hx).1
    have h2 := N.hasDerivAt_term N.weight hv hk h1 (N.map.symm x).2
    rw [N.map.right_inv hx] at h2
    refine h2.congr_deriv ?_
    rw [indicator_of_mem hx, mul_inv_cancel_left₀ hb]
    by_cases h : N.weight (N.map.symm x).1 = 0
    · rw [h, zero_smul, zero_smul]
    · refine congrArg (fun z => N.weight (N.map.symm x).1 •
        N.datum.pathEquiv (0, fun _ => z) (N.map.symm x)) ?_
      have h3 := hχ _ (subset_tsupport _ h)
      rw [slices_cut, slices_cut, h3, one_smul, one_smul, one_smul, N.slice_add]
  · rw [indicator_of_notMem hx]
    exact (hasDerivAt_const (0 : ℝ) (0 : PairSpace)).congr_of_eventuallyEq
      (.of_forall fun s => if_neg hx)

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **The derivatives of the perturbation on a neck** near a pair which is constant far out are
continuous in the variation. -/
theorem exists_continuousOn_operator (hv : S.pairs.IsSmooth v) (h : N.IsConstantFarOut v) :
    ∃ B : S.pairs.secondJets → Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume,
      ContinuousOn B {J | ∃ w, S.pairs.IsSecondJet J.1 w} ∧
      ∀ (J : S.pairs.secondJets) w, S.pairs.IsSecondJet J.1 w →
        (∃ β : S.pairs.jets →L[ℝ] S.targets.jets,
          ∀ K, S.targets.jetValue (β K) = B J (S.pairs.jetValue K)) ∧
        ∀ (K : S.pairs.jets) k, HasCompactSupport k → S.pairs.IsJet K.1 k →
          ∀ᵐ x ∂T.volume, HasDerivAt (fun s : ℝ => N.term N.weight (v + w + s • k) x)
            (B J (S.pairs.jetValue K) x) 0 := by
  by_contra h0
  obtain ⟨χ, hχ, h1, h2, h3, h4, h5⟩ := h.exists_cutoff
  obtain ⟨⟨hw₁, hχ₁, hb₁⟩, hw₂, hχ₂, hb₂⟩ := And.intro (h5 atTop (by simp)) (h5 atBot (by simp))
  obtain ⟨c, χ', hs, hc⟩ := N.exists_isSharedCutoff_of_eventuallyConst hχ h1 h3 h4 hχ₁ hχ₂
  obtain ⟨b, hb, c', β, hβ⟩ := N.exists_isSharedCutoff_weight hw₁ hw₂
  have hs' : IsSmoothFamily fun t => χ t • N.slice v t := by
    have h6 := SliceDatum.isSmoothFamily_slices (hs.isSmooth_smul_comp N.isIdentification_pairs hv)
    rwa [funext (N.slices_cut χ v)] at h6
  have hF : N.datum.spinc.targets.IsIdentification S.targets N.map :=
    N.isIdentification_plus.toIsIdentification.trivial.values.prod N.isIdentification_minus
  refine (SliceDatum.exists_continuousOn_lineOperator N.datum.isTame hs' hb₁ hb₂).elim
    fun B hB => ?_
  have h7 := exists_continuousOn_cut hs hc N.isIdentification_pairs hβ hF b hB.1
    (f := fun w k => N.datum.pathEquiv (0, fun t => fieldDerivative N.datum.perturbation
      ![(N.datum.pathEquiv.symm k).2 t] (χ t • N.slice v t + (N.datum.pathEquiv.symm w).2 t))) hB.2
  refine h0 (h7.imp fun A hA => ⟨hA.1, fun J w hJ => ⟨(hA.2 J w hJ).1, fun K k hk hK => ?_⟩⟩)
  refine ((hA.2 J w hJ).2 K k hk hK).mono fun x hx => ?_
  exact (N.hasDerivAt_term_indicator h2 hb (hv.add hJ.fst.isSmooth) hK.isSmooth x).congr_deriv
    hx.symm

end MonopoleKnot.SpincBundle.NeckTerm

end FurtherProofs
