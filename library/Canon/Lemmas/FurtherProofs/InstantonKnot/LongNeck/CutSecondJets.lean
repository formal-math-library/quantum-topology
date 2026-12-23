/-
Sections of class `L²_2` cut off and carried to another manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CutJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.HessianBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Jets

/-!
# Cutting off sections of class `L²_2`

A cut-off with bounded second derivative which lives on two manifolds with bundles carries sections
of class `L²_2` over one of them to such sections over the other.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff.cutSecondJets`: cutting off.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff.isSecondJet_cutSecondJets`: smooth
  sections.
* `FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff.norm_cutSecondJets_le`: the norm.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M} {δ c : ℝ} {χ : N → ℝ} {χ' : M → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {w : M → V}

section Product

variable {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] {V'' : Type*}
  [NormedAddCommGroup V''] [InnerProductSpace ℝ V''] {α β : ℝ}

omit [FiniteDimensional ℝ V] in
/-- A bound of a linear map is one for its action on one-forms. -/
private theorem norm_mapForm_le {L : V →ₗ[ℝ] V'} (hα : 0 ≤ α) (hL : ∀ p, ‖L p‖ ≤ α * ‖p‖)
    (a : PiLp 2 fun _ : Fin n => V) : ‖mapForm n L a‖ ≤ α * ‖a‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (hL _) 2).trans_eq
    (mul_pow _ _ _)

/-- The norm of the product with a bounded section. -/
theorem norm_pairJet_le [FiniteDimensional ℝ V'] {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''}
    (hB : ∀ p q, ‖B p q‖ ≤ ‖p‖ * ‖q‖) {a : M → V} (ha : F.IsBounded a) (hα0 : 0 ≤ α)
    (hα : ∀ x, ‖a x‖ ≤ α) (hβ0 : 0 ≤ β) (hβ : ∀ x, ‖F.gradient a x‖ ≤ β) (J : JetSpace T V') :
    ‖pairJet B ha J‖ ≤ (α + β) * ‖J‖ := by
  have h1 : ‖(pairJet B ha J).fst‖ ≤ α * ‖J.fst‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [coeFn_pairJet_fst B ha J] with x hx
    rw [hx]
    exact (hB _ _).trans (mul_le_mul_of_nonneg_right (hα x) (norm_nonneg _))
  have h2 : ‖fieldMulL T.volume _ (ha.memLp (mapForm n ∘ₗ B)) J.snd‖ ≤ α * ‖J.snd‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [coeFn_fieldMulL (ha.memLp (mapForm n ∘ₗ B)) J.snd] with x hx
    rw [hx]
    exact norm_mapForm_le hα0 (fun p => (hB _ _).trans
      (mul_le_mul_of_nonneg_right (hα x) (norm_nonneg _))) _
  have h3 : ‖fieldMulL T.volume _ (ha.memLp_gradient (mapForm n ∘ₗ B.flip).flip) J.fst‖ ≤
      β * ‖J.fst‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [coeFn_fieldMulL (ha.memLp_gradient (mapForm n ∘ₗ B.flip).flip) J.fst] with x hx
    rw [hx]
    refine (norm_mapForm_le (L := B.flip (J.fst x)) (norm_nonneg (J.fst x)) (fun p =>
      (hB _ _).trans_eq (mul_comm _ _)) (F.gradient a x)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hβ x) (norm_nonneg _)
  have h4 : ‖(pairJet B ha J).snd‖ ≤ α * ‖J.snd‖ + β * ‖J.fst‖ :=
    (norm_add_le _ _).trans (add_le_add h2 h3)
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  nlinarith [mul_nonneg (mul_nonneg hα0 hβ0) (sq_nonneg (‖J.fst‖ - ‖J.snd‖)),
    mul_nonneg (mul_nonneg hα0 hβ0) (sq_nonneg (‖J.fst‖ + ‖J.snd‖)),
    mul_nonneg (sq_nonneg β) (sq_nonneg ‖J.snd‖)]

end Product

variable (V) in
/-- Pairs carried to the source and extended by zero. -/
private def carryJet (h : T'.IsIdentification T j) : JetSpace T V →L[ℝ] JetSpace T' V :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
    (h.carryLp V ∘L WithLp.fstL 2 ℝ _ _).prod (h.carryLp _ ∘L WithLp.sndL 2 ℝ _ _)

omit [FiniteDimensional ℝ V] in
private theorem norm_carryJet_le (h : T'.IsIdentification T j) (J : JetSpace T V) :
    ‖carryJet V h J‖ ≤ ‖J‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h.norm_carryLp_le J.fst) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (h.norm_carryLp_le J.snd) 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I' N] [SigmaCompactSpace N] in
/-- The derivative of a section carried to the source. -/
private theorem gradient_eq (hF : F'.IsIdentification F j) {v : N → V} (hw : F.IsSmooth w)
    (h1 : ∀ x ∈ j.source, v x = w (j x)) (h2 : ∀ x ∉ j.source, v =ᶠ[𝓝 x] 0) :
    (∀ x ∈ j.source, F'.gradient v x = F.gradient w (j x)) ∧
      ∀ x ∉ j.source, F'.gradient v =ᶠ[𝓝 x] 0 := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have h3 : v =ᶠ[𝓝 x] w ∘ j := by
      filter_upwards [j.open_source.mem_nhds hx] with y hy using h1 y hy
    rw [gradient_congr h3]
    exact hF.gradient_comp hx (hw.isDiffAt _)
  · filter_upwards [(h2 x hx).eventuallyEq_nhds] with y hy
    rw [gradient_congr hy]
    exact gradient_eq_zero_of_notMem_tsupport (by simp [tsupport])

private theorem isJet_carryJet (hF : F'.IsIdentification F j) {J : JetSpace T V} {v : N → V}
    (hJ : F.IsJet J w) (hv : F'.IsSmooth v) (h1 : ∀ x ∈ j.source, v x = w (j x))
    (h2 : ∀ x ∉ j.source, v =ᶠ[𝓝 x] 0) : F'.IsJet (carryJet V hF.toIsIdentification J) v := by
  obtain ⟨h3, h4⟩ := gradient_eq hF hJ.isSmooth h1 h2
  refine ⟨hv, ?_, ?_⟩
  · filter_upwards [hF.toIsIdentification.coeFn_carryLp J.fst,
      hF.toIsIdentification.ae_comp hJ.fst_ae_eq] with x hx hx'
    refine hx.trans ?_
    by_cases hxj : x ∈ j.source
    · rw [indicator_of_mem hxj, h1 x hxj]
      exact hx' hxj
    · rw [indicator_of_notMem hxj, (h2 x hxj).self_of_nhds]
      rfl
  · filter_upwards [hF.toIsIdentification.coeFn_carryLp J.snd,
      hF.toIsIdentification.ae_comp hJ.snd_ae_eq] with x hx hx'
    refine hx.trans ?_
    by_cases hxj : x ∈ j.source
    · rw [indicator_of_mem hxj, h3 x hxj]
      exact hx' hxj
    · rw [indicator_of_notMem hxj, (h4 x hxj).self_of_nhds]
      rfl

namespace MetricFrame.IsSharedCutoff

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I' N] [SigmaCompactSpace N] in
theorem norm_gradient_le (h : T'.IsSharedCutoff T j δ χ χ') (y : M) :
    ‖(trivial T ℝ).gradient χ' y‖ ≤ δ := by
  refine (abs_le_of_sq_le_sq' ?_ h.nonneg).2
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans_le (h.sum_sq_frameDeriv_le y)
  rw [gradient_apply, deriv_trivial, Real.norm_eq_abs, sq_abs]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I' N] [SigmaCompactSpace N] in
private theorem isBounded (h : T'.IsSharedCutoff T j δ χ χ') : (trivial T ℝ).IsBounded χ' :=
  ⟨isSmooth_trivial.2 h.contMDiff', max 1 δ, fun y => ⟨(h.abs_le y).trans (le_max_left _ _),
    (h.norm_gradient_le y).trans (le_max_right _ _)⟩⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I' N] [SigmaCompactSpace N] in
theorem isBounded_gradient (h : T'.IsSharedCutoff T j δ χ χ')
    (hc : T.HasHessianBound χ' c) : (trivial T ℝ).forms.IsBounded ((trivial T ℝ).gradient χ') :=
  ⟨isSmooth_gradient h.isBounded.isSmooth, max δ c, fun y =>
    ⟨(h.norm_gradient_le y).trans (le_max_left _ _), (hc.norm_le y).trans (le_max_right _ _)⟩⟩

variable (V) in
/-- Pairs of pairs cut off and carried to the other manifold. -/
private def cutSecondPair (h : T'.IsSharedCutoff T j δ χ χ') (hc : T.HasHessianBound χ' c) :
    SecondJetSpace T V →L[ℝ] SecondJetSpace T' V :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
    (carryJet V h.toIsIdentification ∘L WithLp.fstL 2 ℝ _ _).prod
      (carryJet _ h.toIsIdentification ∘L WithLp.sndL 2 ℝ _ _) ∘L
        pairSecondJet (LinearMap.lsmul ℝ V) h.isBounded (h.isBounded_gradient hc)

private theorem isSecondJet_cutSecondPair (h : T'.IsSharedCutoff T j δ χ χ')
    (hc : T.HasHessianBound χ' c) (hF : F'.IsIdentification F j) {J : SecondJetSpace T V}
    (hJ : F.IsSecondJet J w) :
    F'.IsSecondJet (h.cutSecondPair V hc J) fun x => χ x • w (j x) := by
  have h1 := hJ.pairSecondJet F.isParallelPairing_smul h.isBounded (h.isBounded_gradient hc)
  have h2 := h.isSmooth_smul_comp hF hJ.fst.isSmooth
  have h3 : ∀ x ∈ j.source, χ x • w (j x) = LinearMap.lsmul ℝ V (χ' (j x)) (w (j x)) :=
    fun x hx => congrArg (· • w (j x)) (h.apply_eq x hx).symm
  have h4 : ∀ x ∉ j.source, (fun x => χ x • w (j x)) =ᶠ[𝓝 x] 0 := fun x hx => by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h' =>
      hx (h.tsupport_subset h')] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    rfl
  have h5 := gradient_eq hF h1.fst.isSmooth h3 h4
  exact ⟨isJet_carryJet hF h1.fst h2 h3 h4,
    isJet_carryJet hF.forms h1.snd (isSmooth_gradient h2) h5.1 h5.2⟩

/-- **Cutting off sections of class `L²_2`.** -/
def cutSecondJets [T2Space N] (h : T'.IsSharedCutoff T j δ χ χ') (hc : T.HasHessianBound χ' c)
    (hF : F'.IsIdentification F j) : F.secondJets →L[ℝ] F'.secondJets :=
  (h.cutSecondPair V hc).restrict fun _ hJ => map_mem_closure (h.cutSecondPair V hc).continuous hJ
    fun _ ⟨_, hw, hK⟩ => ⟨_, h.hasCompactSupport_smul_comp hw, h.isSecondJet_cutSecondPair hc hF hK⟩

variable [T2Space N] (h : T'.IsSharedCutoff T j δ χ χ') (hc : T.HasHessianBound χ' c)
  (hF : F'.IsIdentification F j)

theorem isSecondJet_cutSecondJets {J : F.secondJets} (hJ : F.IsSecondJet J.1 w) :
    F'.IsSecondJet (h.cutSecondJets hc hF J).1 fun x => χ x • w (j x) :=
  h.isSecondJet_cutSecondPair hc hF hJ

theorem toJet_cutSecondJets (J : F.secondJets) :
    F'.toJet (h.cutSecondJets hc hF J) = h.cutJets hF (F.toJet J) := by
  refine secondJets_induction
    (P := fun J => (F'.toJet ∘L h.cutSecondJets hc hF) J = (h.cutJets hF ∘L F.toJet) J)
    (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _))
    (fun J w _ hJ => Subtype.ext ?_) J
  exact (h.isSecondJet_cutSecondJets hc hF hJ).fst.eq (h.isJet_cutJets hF hJ.fst)

theorem norm_cutSecondJets_le (J : F.secondJets) :
    ‖h.cutSecondJets hc hF J‖ ≤ 2 * (1 + 2 * δ + c) * ‖J‖ := by
  have hδ := h.nonneg
  have hc0 := hc.nonneg
  set B := LinearMap.lsmul ℝ V
  have hB (r : ℝ) (p : V) : ‖B r p‖ ≤ ‖r‖ * ‖p‖ := (norm_smul r p).le
  have hB' (r : ℝ) (a : PiLp 2 fun _ : Fin n => V) : ‖(mapForm n ∘ₗ B) r a‖ ≤ ‖r‖ * ‖a‖ :=
    norm_mapForm_le (norm_nonneg r) (hB r) a
  have hB'' (a : PiLp 2 fun _ : Fin n => ℝ) (p : V) :
      ‖(mapForm n ∘ₗ B.flip).flip a p‖ ≤ ‖a‖ * ‖p‖ :=
    (norm_mapForm_le (L := B.flip p) (norm_nonneg p) (fun r => (hB r p).trans_eq
      (mul_comm _ _)) a).trans_eq (mul_comm _ _)
  have h1 := norm_pairJet_le hB h.isBounded zero_le_one h.abs_le hδ h.norm_gradient_le J.1.fst
  have h2 := norm_pairJet_le hB' h.isBounded zero_le_one h.abs_le hδ h.norm_gradient_le J.1.snd
  have h3 := norm_pairJet_le hB'' (h.isBounded_gradient hc) hδ h.norm_gradient_le hc0 hc.norm_le
    J.1.fst
  have h4 : ‖J.1.fst‖ ≤ ‖J‖ := WithLp.norm_fst_le _ J.1
  have h5 : ‖J.1.snd‖ ≤ ‖J‖ := WithLp.norm_snd_le _ J.1
  refine (norm_le_norm_fst_add_norm_snd (h.cutSecondJets hc hF J).1).trans ((add_le_add
    ((norm_carryJet_le _ _).trans h1) ((norm_carryJet_le _ _).trans ((norm_add_le _ _).trans
      (add_le_add h2 h3)))).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 1 + δ + (δ + c)),
    mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 1 + δ),
    mul_nonneg hδ (norm_nonneg J), mul_nonneg hc0 (norm_nonneg J)]

end MetricFrame.IsSharedCutoff

end FurtherProofs.InstantonKnot
