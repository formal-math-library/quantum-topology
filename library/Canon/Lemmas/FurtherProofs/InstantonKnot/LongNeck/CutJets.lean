/-
Sections of class `L²_1` cut off and carried to another manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Cut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Jets

/-!
# Cutting off sections of class `L²_1`

A cut-off which lives on two manifolds with bundles carries sections of class `L²_1` over one of
them to such sections over the other.  Its derivative only enters to order zero.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff.cutJets`: cutting off.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff.norm_jetGradient_cutJets_sub_le`: the
  derivative commutes with cutting off up to the gradient of the cut-off.
* `FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff.cutJets_symm_cutJets_add`: a section is
  glued from its two parts if the squares of the cut-offs have the sum one.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff

open MetricBundle (IsJet JetSpace smulJet)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M} {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {w : M → V}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I' N] [SigmaCompactSpace N] in
theorem isBoundedCutoff (h : T'.IsSharedCutoff T j δ χ χ') : IsBoundedCutoff T'.frame χ :=
  ⟨h.contMDiff, max 1 δ, fun x => ⟨(h.abs_le_left x).trans (le_max_left _ _), fun i =>
    (abs_le_of_sq_le_sq ((Finset.single_le_sum (fun i _ => sq_nonneg (frameDeriv T'.frame i χ x))
      (Finset.mem_univ i)).trans (h.sum_sq_frameDeriv_left_le x)) h.nonneg).trans
        (le_max_right _ _)⟩⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I' N] [SigmaCompactSpace N] [FiniteDimensional ℝ V] in
theorem norm_tensorDeriv_le (h : T'.IsSharedCutoff T j δ χ χ') (x : N) (p : V) :
    ‖T'.tensorDeriv V χ x p‖ ≤ δ * ‖p‖ := by
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg h.nonneg (norm_nonneg p)) |>.2
  rw [PiLp.norm_sq_eq_of_L2, mul_pow]
  simp only [tensorDeriv_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h.sum_sq_frameDeriv_left_le x) (sq_nonneg _)

variable (V) in
/-- Pairs cut off and carried to the other manifold. -/
private def cutPair (h : T'.IsSharedCutoff T j δ χ χ') : JetSpace T V →L[ℝ] JetSpace T' V :=
  smulJet V h.isBoundedCutoff ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
      (h.toIsIdentification.carryLp V ∘L WithLp.fstL 2 ℝ _ _).prod
        (h.toIsIdentification.carryLp _ ∘L WithLp.sndL 2 ℝ _ _)

omit [FiniteDimensional ℝ V] in
private theorem fst_cutPair (h : T'.IsSharedCutoff T j δ χ χ') (J : JetSpace T V) :
    (h.cutPair V J).fst =ᵐ[T'.volume] fun x => χ x • J.fst (j x) := by
  refine (MetricBundle.coeFn_smulJet_fst h.isBoundedCutoff _).trans ?_
  filter_upwards [h.toIsIdentification.coeFn_carryLp J.fst] with x hx
  by_cases hxj : x ∈ j.source
  · exact congrArg (χ x • ·) (hx.trans (indicator_of_mem hxj _))
  · rw [h.eq_zero hxj, zero_smul, zero_smul]

omit [FiniteDimensional ℝ V] in
private theorem snd_cutPair (h : T'.IsSharedCutoff T j δ χ χ') (J : JetSpace T V) :
    (h.cutPair V J).snd =ᵐ[T'.volume] fun x =>
      χ x • J.snd (j x) + T'.tensorDeriv V χ x (J.fst (j x)) := by
  refine (MetricBundle.coeFn_smulJet_snd h.isBoundedCutoff _).trans ?_
  filter_upwards [h.toIsIdentification.coeFn_carryLp J.fst,
    h.toIsIdentification.coeFn_carryLp J.snd] with x hx hx'
  by_cases hxj : x ∈ j.source
  · exact congrArg₂ (fun a b => χ x • a + T'.tensorDeriv V χ x b)
      (hx'.trans (indicator_of_mem hxj _)) (hx.trans (indicator_of_mem hxj _))
  · rw [h.eq_zero hxj, zero_smul, zero_smul, h.tensorDeriv_eq_zero hxj]
    rfl

private theorem isJet_cutPair (h : T'.IsSharedCutoff T j δ χ χ') (hF : F'.IsIdentification F j)
    {J : JetSpace T V} (hJ : F.IsJet J w) : F'.IsJet (h.cutPair V J) fun x => χ x • w (j x) where
  isSmooth := h.isSmooth_smul_comp hF hJ.isSmooth
  fst_ae_eq := by
    filter_upwards [h.fst_cutPair J, h.toIsIdentification.ae_comp hJ.fst_ae_eq] with x hx hx'
    by_cases hxj : x ∈ j.source
    · rw [hx, hx' hxj]
    · rw [hx, h.eq_zero hxj, zero_smul, zero_smul]
  snd_ae_eq := by
    filter_upwards [h.snd_cutPair J, h.toIsIdentification.ae_comp hJ.fst_ae_eq,
      h.toIsIdentification.ae_comp hJ.snd_ae_eq] with x hx hx₁ hx₂
    rw [hx, h.gradient_smul_comp hF hJ.isSmooth]
    by_cases hxj : x ∈ j.source
    · rw [hx₁ hxj, hx₂ hxj]
    · rw [h.eq_zero hxj, zero_smul, zero_smul, h.tensorDeriv_eq_zero hxj]
      rfl

/-- **Cutting off sections of class `L²_1`.** -/
def cutJets [T2Space N] (h : T'.IsSharedCutoff T j δ χ χ') (hF : F'.IsIdentification F j) :
    F.jets →L[ℝ] F'.jets :=
  (h.cutPair V).restrict fun _ hJ => map_mem_closure (h.cutPair V).continuous hJ
    fun _ ⟨_, hw, hK⟩ => ⟨_, h.hasCompactSupport_smul_comp hw, h.isJet_cutPair hF hK⟩

variable [T2Space N] (h : T'.IsSharedCutoff T j δ χ χ') (hF : F'.IsIdentification F j)
include h hF

theorem jetValue_cutJets (J : F.jets) :
    F'.jetValue (h.cutJets hF J) = h.cutLp V (F.jetValue J) :=
  Lp.ext ((h.fst_cutPair J.1).trans (h.coeFn_cutLp (F.jetValue J)).symm)

theorem coeFn_jetGradient_cutJets (J : F.jets) :
    F'.jetGradient (h.cutJets hF J) =ᵐ[T'.volume] fun x =>
      χ x • F.jetGradient J (j x) + T'.tensorDeriv V χ x (F.jetValue J (j x)) :=
  h.snd_cutPair J.1

theorem isJet_cutJets {J : F.jets} (hJ : F.IsJet J.1 w) :
    F'.IsJet (h.cutJets hF J).1 fun x => χ x • w (j x) :=
  h.isJet_cutPair hF hJ

/-- **The derivative commutes with cutting off** up to the gradient of the cut-off. -/
theorem norm_jetGradient_cutJets_sub_le (J : F.jets) :
    ‖F'.jetGradient (h.cutJets hF J) - h.cutLp _ (F.jetGradient J)‖ ≤ δ * ‖F.jetValue J‖ := by
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := δ)
    (g := h.toIsIdentification.carryLp V (F.jetValue J)) ?_).trans
      (mul_le_mul_of_nonneg_left (h.toIsIdentification.norm_carryLp_le _) h.nonneg)
  filter_upwards [Lp.coeFn_sub (F'.jetGradient (h.cutJets hF J)) (h.cutLp _ (F.jetGradient J)),
    h.coeFn_jetGradient_cutJets hF J, h.coeFn_cutLp (F.jetGradient J),
    h.toIsIdentification.coeFn_carryLp (F.jetValue J)] with x hx h1 h2 h3
  rw [hx, Pi.sub_apply, h1, h2, add_sub_cancel_left, h3]
  by_cases hxj : x ∈ j.source
  · rw [indicator_of_mem hxj]
    exact h.norm_tensorDeriv_le x _
  · rw [h.tensorDeriv_eq_zero hxj, indicator_of_notMem hxj, norm_zero, mul_zero]
    exact norm_zero.le

theorem norm_cutJets_le (J : F.jets) : ‖h.cutJets hF J‖ ≤ (1 + δ) * ‖J‖ := by
  have h0 := h.nonneg
  have h1 : ‖F'.jetValue (h.cutJets hF J)‖ ≤ ‖F.jetValue J‖ := by
    rw [h.jetValue_cutJets hF]
    exact h.norm_cutLp_le _
  have h2 : ‖F'.jetGradient (h.cutJets hF J)‖ ≤ ‖F.jetGradient J‖ + δ * ‖F.jetValue J‖ :=
    (norm_le_norm_add_norm_sub' _ (h.cutLp _ (F.jetGradient J))).trans
      (add_le_add (h.norm_cutLp_le _) (h.norm_jetGradient_cutJets_sub_le hF J))
  have h3 (K : F.jets) : ‖K‖ ^ 2 = ‖F.jetValue K‖ ^ 2 + ‖F.jetGradient K‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 K.1
  have h4 (K : F'.jets) : ‖K‖ ^ 2 = ‖F'.jetValue K‖ ^ 2 + ‖F'.jetGradient K‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 K.1
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [h4, mul_pow, h3]
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  linarith [mul_nonneg h0 (sq_nonneg (‖F.jetValue J‖ - ‖F.jetGradient J‖)),
    mul_nonneg h0 (add_nonneg (sq_nonneg ‖F.jetValue J‖) (sq_nonneg ‖F.jetGradient J‖)),
    mul_nonneg (sq_nonneg δ) (sq_nonneg ‖F.jetGradient J‖)]

omit h hF

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace H₂ N₂]
  [IsManifold I₂ ∞ N₂] [MeasurableSpace N₂] [BorelSpace N₂] [BoundarylessManifold I₂ N₂]
  [SigmaCompactSpace N₂] [T2Space N₂] {T₂ : MetricFrame I₂ N₂ n} {F₂ : MetricBundle T₂ V}
  {j₂ : OpenPartialHomeomorph N₂ M} {δ₂ : ℝ} {χ₂ : N₂ → ℝ} {χ₂' : M → ℝ}

/-- Cutting off a smooth section and going back. -/
theorem isJet_cutJets_symm_cutJets (h : T'.IsSharedCutoff T j δ χ χ')
    (hF : F'.IsIdentification F j) {J : F.jets} (hJ : F.IsJet J.1 w) :
    F.IsJet (h.symm.cutJets hF.symm (h.cutJets hF J)).1 fun y => χ' y ^ 2 • w y := by
  refine (congrArg (F.IsJet _) (funext fun y => ?_)).mp
    (h.symm.isJet_cutJets hF.symm (h.isJet_cutJets hF hJ))
  by_cases hy : y ∈ j.target
  · rw [j.right_inv hy, ← h.apply_eq _ (j.map_target hy), j.right_inv hy, smul_smul, sq]
  · rw [h.symm.eq_zero hy, zero_smul, sq, zero_mul, zero_smul]

/-- **A section is glued from its two parts** if the squares of the cut-offs have the sum one. -/
theorem cutJets_symm_cutJets_add (h : T'.IsSharedCutoff T j δ χ χ') (hF : F'.IsIdentification F j)
    (h₂ : T₂.IsSharedCutoff T j₂ δ₂ χ₂ χ₂') (hF₂ : F₂.IsIdentification F j₂)
    (hsum : ∀ y, χ' y ^ 2 + χ₂' y ^ 2 = 1) (J : F.jets) :
    h.symm.cutJets hF.symm (h.cutJets hF J) + h₂.symm.cutJets hF₂.symm (h₂.cutJets hF₂ J) = J := by
  refine MetricBundle.jets_induction (P := fun J => (h.symm.cutJets hF.symm ∘L h.cutJets hF +
    h₂.symm.cutJets hF₂.symm ∘L h₂.cutJets hF₂) J = J)
    (isClosed_eq (ContinuousLinearMap.continuous _) continuous_id)
    (fun J w _ hJ => Subtype.ext (IsJet.eq ?_ hJ)) J
  refine (congrArg (F.IsJet _) (funext fun y => ?_)).mp
    ((h.isJet_cutJets_symm_cutJets hF hJ).add (h₂.isJet_cutJets_symm_cutJets hF₂ hJ))
  rw [← add_smul, hsum, one_smul]

end FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff
