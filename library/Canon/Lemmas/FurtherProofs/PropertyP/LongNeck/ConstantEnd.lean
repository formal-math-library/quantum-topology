/-
Connections which are constant on the end of a half.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.EqualCharge
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfIndex
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LateHalf

/-!
# Connections which are constant on the end

On the end of a half of a twisted space a connection is a flat connection of the slices which does
not change with the time.  Solutions with this limit and the same charge are in its class.

## Main results

* `FurtherProofs.PropertyP.HasExpLimit.isNear`: connections with the same limit.
* `FurtherProofs.PropertyP.TwistedHalf.isAsymptotic_of_isConstantAt`: the limit.
* `FurtherProofs.PropertyP.TwistedHalf.inClass_of_isConstantAt`: the class is given by the limit
  and the charge.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold MeasureTheory Filter
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Near

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {A B : Fin 4 → M → ℍ[ℝ]} {β : Fin 3 → N → ℍ[ℝ]}

/-- **Connections with the same limit** at the only end are near each other. -/
theorem HasExpLimit.isNear (hAβ : HasExpLimit τ R j A β) (hBβ : HasExpLimit τ R j B β)
    (h : IsProductEnd G f e τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
    (he : IsLocalFrameOn I E ∞ e univ) (hτ : IsExhaustion e τ) (hA : IsConnection I q A)
    (hB : IsConnection I q B) (hβ : ∀ i, Continuous (β i)) : IsNear e A B := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hτc := hτ.contMDiff.continuous
  have hc := hA.continuous_toForm_sub hB
  have hL := hτ.isCompact_le 1
  have h1 := fun i => hAβ.memLp h hf he hτc (fun i => (hA i).1.continuous) hβ (p := 2) (by simp) i
  have h2 := fun i => hBβ.memLp h hf he hτc (fun i => (hB i).1.continuous) hβ (p := 2) (by simp) i
  have hsub : {x | τ x ≤ 1}ᶜ ⊆ {x | 1 ≤ τ x} := fun x (hx : ¬τ x ≤ 1) =>
    le_of_lt (not_le.1 hx)
  refine ⟨memLp_of_compl hc hL (fun _ _ => rfl) ((memLp_piLp_iff.2 fun i => ?_).mono_measure
    (Measure.restrict_mono hsub le_rfl)), ?_⟩
  · exact ((h1 i).sub (h2 i)).ae_eq (ae_of_all _ fun x => sub_sub_sub_cancel_right _ _ _)
  · obtain ⟨δ, hδ, K, hK⟩ := hAβ
    obtain ⟨δ', hδ', K', hK'⟩ := hBβ
    obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn hc.continuousOn
    have h3 : ∀ {a b t : ℝ}, 0 < a → 1 ≤ t → b * Real.exp (-a * t) ≤ |b| := fun ha ht =>
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
        (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith)))
    refine ⟨max C (4 * (|K| + |K'|)), fun x => ?_⟩
    rcases le_or_gt (τ x) 1 with hx | hx
    · exact (hC x hx).trans (le_max_left _ _)
    refine ((norm_le_sum_norm _).trans ((Finset.sum_le_card_nsmul _ _ (|K| + |K'|) fun i _ =>
      ?_).trans_eq (by simp [mul_add]))).trans (le_max_right _ _)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ l : Fin 3, R (j.symm x).2 l.succ i •
      β l (j.symm x).2) _).trans (add_le_add ((hK x hx.le i).trans (h3 hδ hx.le))
        ((norm_sub_rev _ _).trans_le ((hK' x hx.le i).trans (h3 hδ' hx.le))))

end Near

namespace TwistedHalf

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N]
  [Nonempty N] [MulAction (Fin 2 → ℤˣ) N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} {L : TwistedHalf f.toFun A c}
  {X B : Fin 4 → L.toPiece → ℍ[ℝ]} {β : Fin 3 → N → ℍ[ℝ]}

omit [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N] in
/-- The connection is constant on the end which starts later. -/
theorem isConstantAt_later {b : ℝ≥0} {t : ℝ} :
    IsConstantAt A (L.later b).neck X β t ↔ IsConstantAt A L.neck X β (t + 2 + b) := by
  have h1 : ∀ i y, productForm A (L.later b).neck X i (t, y) =
      productForm A L.neck X i (t + 2 + b, y) := fun i y =>
    Finset.sum_congr rfl fun k _ => by rw [later_neck]
  simp only [IsConstantAt, h1]

omit [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N] in
/-- Connections which are constant on the end are so on the end which starts later. -/
theorem eventually_isConstantAt_later (h : ∀ᶠ t in atTop, IsConstantAt A L.neck X β t) (b : ℝ≥0) :
    ∀ᶠ t in atTop, IsConstantAt A (L.later b).neck X β t :=
  ((tendsto_atTop_add_const_right atTop (b : ℝ)
    (tendsto_atTop_add_const_right atTop 2 tendsto_id)).eventually h).mono fun _ =>
      isConstantAt_later.2

variable {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]} {k : κ} {S : SliceTerm f.isFrame pairTwist}
  (ht : IsTwist f.toFun pairTwist) (hS : S.IsQuietSystem x)
  (hX : IsConnection (𝓡 4) pairTwist X) (hβ : IsGaugeEquivalent f.toFun pairTwist β (x k))
  (hXβ : ∀ᶠ t in atTop, IsConstantAt A L.neck X β t)
include ht hS hX hβ hXβ

/-- The connection is flat far out. -/
private theorem exists_energyDensity_eq_zero : ∃ T, ∀ z, T < L.neckTime z →
    energyDensity L.toPiece.isLocalFrameOn X z = 0 := by
  obtain ⟨u, hu, rfl⟩ := hβ.symm
  have hc := (hS.isCritical k).gaugeTransform ht hu
  obtain ⟨T, hT⟩ := eventually_atTop.1 hXβ
  set b := T.toNNReal
  have hb : ∀ t, 1 ≤ t → IsConstantAt A (L.later b).neck X _ t := fun t ht =>
    isConstantAt_later.2 (hT _ (by linarith [Real.le_coe_toNNReal T]))
  refine ⟨b + 3, fun z hz => ?_⟩
  have hE := (L.later b).isProductEnd
  have h1 : 1 < (L.later b).neckTime z := by
    show 1 < lateTime (L.neckTime z - b)
    rw [lateTime_of_ge (by linarith)]
    linarith
  obtain ⟨y, hy⟩ := hE.exists_eq (one_pos.trans h1)
  have h2 := curvature_productForm_of_isConstantAt f.isFrame (fun i => (hc.1 i).1) hb h1 y
  have h3 : ∀ i : Fin 3, curvature f.isFrame (gaugeTransform f.toFun u (x k)) (i + 1) (i + 2) y =
      0 := fun i => by
    have h4 := hc.2 i y
    rwa [S.toFun_gaugeTransform ht (hS.isCritical k).1 hu, hS.toFun_eq_zero, Pi.zero_apply,
      Pi.zero_apply, mul_zero, zero_mul, add_zero] at h4
  rw [← hy, ← hE.energyDensity_productForm f.isFrame L.toPiece.isLocalFrameOn
    (p := ((L.later b).neckTime z, y)) (one_pos.trans h1)
      fun i => (hX i).1.mdifferentiable (by simp) _]
  simp [energyDensity, h2, h3]

/-- **The limit** of a connection which is constant on the end. -/
theorem isAsymptotic_of_isConstantAt : IsAsymptotic pairTwist f.isFrame A L.neck X (x k) := by
  obtain ⟨T, hT⟩ := exists_energyDensity_eq_zero ht hS hX hβ hXβ
  obtain ⟨T', hT'⟩ := eventually_atTop.1 hXβ
  obtain ⟨u, hu, hux⟩ := hβ
  refine fun ε hε => ⟨max 1 (max (T + 1) T'), by positivity, fun t ht => ?_⟩
  obtain ⟨ht1, ht2, ht3⟩ : 1 ≤ t ∧ T + 1 ≤ t ∧ T' ≤ t := by simpa using ht
  have ht0 := one_pos.trans_le ht1
  refine ⟨⟨u, hu, fun i y => ?_⟩, fun y => ?_⟩
  · simp only [(hT' t ht3 _).2, hux, sub_self, norm_zero]
    exact hε.le
  · rw [L.isProductEnd.energyDensity_productForm f.isFrame L.toPiece.isLocalFrameOn (p := (t, y))
      ht0 fun i => (hX i).1.mdifferentiable (by simp) _, hT _ ?_, Real.sqrt_zero]
    · exact hε.le
    · rw [L.isProductEnd.height (t, y) ht0]
      linarith

variable (h0 : L.card = 0)
include h0

omit [MeasurableSpace N] [BorelSpace N] [T2Space N] [Nonempty N] ht hS hβ in
/-- Connections which are constant on the only end are bounded. -/
theorem exists_norm_le_of_isConstantAt : ∃ K, ∀ i z, ‖X i z‖ ≤ K := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 hXβ
  obtain ⟨K, hK⟩ := ((L.isExhaustion_neckTime h0).isCompact_le
    (max 1 T)).exists_bound_of_continuousOn (continuous_pi fun i => (hX i).1.continuous).continuousOn
  have h1 : ∀ z, L.neckTime z ≤ max 1 T → ∀ i, ‖X i z‖ ≤ K := fun z hz i =>
    (norm_le_pi_norm (fun i => X i z) i).trans (hK z hz)
  refine ⟨K, fun i z => (le_or_gt (L.neckTime z) (max 1 T)).elim (fun hz => h1 z hz i) fun hz => ?_⟩
  have hT0 : 0 < max 1 T := by positivity
  obtain ⟨y, hy⟩ := L.isProductEnd.exists_eq (hT0.trans hz)
  have h2 := fun t ht => L.isProductEnd.isProductPart.apply_eq_of_isConstantAt (hT t ht) y i
  rw [← hy, h2 _ ((le_max_right _ _).trans hz.le), ← h2 _ (le_max_right 1 T)]
  exact h1 _ (L.isProductEnd.height (max 1 T, y) hT0).le i

/-- **Solutions with the same limit and the same charge** are in the class of a connection which is
constant on the only end. -/
theorem inClass_of_isConstantAt [PreconnectedSpace L.toPiece] [MeasurableSpace L.toPiece]
    [BorelSpace L.toPiece] {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
    (hP : P.IsEndTerm S L.neckTime A L.neck fun _ => 1)
    (hB : IsSolution L.toPiece.isLocalFrameOn P B)
    (hk : IsAsymptotic pairTwist f.isFrame A L.neck B (x k))
    (hc : charge L.toPiece.isLocalFrameOn B = charge L.toPiece.isLocalFrameOn X) :
    InClass L.toPiece.frame pairTwist X B := by
  have he := L.toPiece.isLocalFrameOn
  have ht' := L.toPiece.isTwist
  have hE := L.isProductEnd
  have hs := L.isExhaustion_neckTime h0
  have hx := (hS.isCritical k).1
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨u, hu, g, hg, -, hlim⟩ := hS.exists_hasExpLimit hE ht' ht hs.contMDiff.continuous
    hP hB.isConnection hB.integrable (c := 0) (fun y _ i => hB.selfDualCurvature_add i y) hk 0
  have hgB := IsSolution.gaugeTransform hg ht' hB
  obtain ⟨v, hv, hvβ⟩ := (IsGaugeEquivalent.symm ⟨u, hu, rfl⟩).trans hβ.symm
  have hβc := (hx.gaugeTransform ht f.isFrame hu).gaugeTransform ht f.isFrame hv
  obtain ⟨T, hT⟩ := eventually_atTop.1 hXβ
  have hXlim : HasExpLimit L.neckTime A L.neck X (gaugeTransform f.toFun v
      (gaugeTransform f.toFun u (x k))) := by
    rw [hvβ] at hβc ⊢
    refine hE.hasExpLimit (K := 0) (T := max 1 T) (fun i => (hX i).1.continuous)
      (fun i => (hβc i).1.continuous) one_pos fun z hz i => ?_
    obtain ⟨hz1, hz2⟩ := max_le_iff.1 hz
    obtain ⟨y, hy⟩ := hE.exists_eq (one_pos.trans_le hz1)
    have h1 := hE.isProductPart.apply_eq_of_isConstantAt (hT _ hz2) y i
    have h2 : L.neck.symm z = (L.neckTime z, y) := by
      conv_lhs => rw [← hy, L.neck.left_inv (hE.mem_source (p := (L.neckTime z, y))
        (one_pos.trans_le hz1))]
    rw [hy] at h1
    rw [h2, h1, sub_self, norm_zero, zero_mul]
  obtain ⟨T', hT'⟩ := exists_energyDensity_eq_zero ht hS hX hβ hXβ
  obtain ⟨g', hg', hlim'⟩ := hE.exists_hasExpLimit_of_charge_eq he f.isFrame ht' ht hs
    L.isNeckTimeFunction.smul hgB.isConnection hX (hx.gaugeTransform ht f.isFrame hu)
    hgB.integrable ((hX.continuous_energyDensity.continuousOn.integrableOn_compact
      ((L.isExhaustion_neckTime h0).isCompact_le T')).integrable_of_forall_notMem_eq_zero
        fun x hx => hT' x (not_le.1 hx)) ((charge_gaugeTransform hg hB.isConnection).trans hc) hv
    hlim hXlim
  have h1 := hlim'.isNear hXlim hE f.isFrame he hs
    (hgB.isConnection.gaugeTransform ht' he hg') hX fun i => (hβc i).1.continuous
  exact (InClass.of_isNear h1).of_isGaugeEquivalent
    ((IsGaugeEquivalent.symm ⟨g', hg', rfl⟩).trans (.symm ⟨g, hg, rfl⟩))

end TwistedHalf

end FurtherProofs.PropertyP
