/-
Approximate solutions on manifolds with a long neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.NearOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.Approximate
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Constants
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfForms
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Inverse
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Truncate

/-!
# Approximate solutions on long necks

A regular solution on a manifold with an infinite end, replaced by its limit far out, is an
approximate solution.  Two such approximate solutions on the halves of a manifold with a long neck,
which have the same limit, give one on the whole manifold.  The constants do not depend on the
length of the neck.

## Main results

* `FurtherProofs.PropertyP.HasEndLimit.exists_isApproximate`: solutions cut off on their end.
* `FurtherProofs.PropertyP.IsLongNeck.isApproximate`: long necks.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {P : Perturbation (I := I) e q} {C K c κ : ℝ≥0}

/-- **A regular solution, replaced by its limit far out**, is an approximate solution. -/
theorem HasEndLimit.exists_isApproximate {s : M → ℝ} {a x : Fin 4 → M → ℍ[ℝ]}
    (h : HasEndLimit he P s a x) (ht : IsTwist e q) (hs : IsNeckTimeFunction G e s)
    (hP : P.IsLocalOver fun y => max 0 (s y)) (ha : IsConnection I q a)
    (ha0 : ∀ i y, selfDualCurvature he a i y + P.toFun a i y = 0) (hr : IsRegularSolution he P a)
    {S : ℝ≥0} (hS : IsSobolevPiece I e univ S) (hK : IsSliceBound he P a K)
    (hC : IsEmbedded he q C) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) :
    ∃ K c : ℝ≥0, ∀ κ : ℝ≥0, 0 < κ →
      ∀ᶠ r in atTop, IsApproximate he P (truncate s r x a) K c κ := by
  obtain ⟨K', hK'⟩ := h.exists_isSliceBound hs ht hP ha ha0 hS hK
  obtain ⟨_, hL, L, rfl⟩ := hr
  have hm := hK.memLp_deformationPotential ha
  have hL' : sliceDeriv P ht ha hm hC hd 0 = L :=
    (isLinearization_sliceDeriv ht ha hm hC hd).eq hd hL
  set c : ℝ≥0 := ‖(L.symm : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
    TwistedJets (twistForm q) imaginaryForms he)‖₊ + 1 with hc
  have hc0 : 0 < c := by positivity
  have hLc : ∀ w, ‖L.symm w‖ ≤ c * ‖w‖ := fun w => by
    refine (ContinuousLinearMap.le_opNorm (L.symm : TwistedLp (twistForm q) imaginaryForms 2
      (frameVolume e) →L[ℝ] TwistedJets (twistForm q) imaginaryForms he) w).trans ?_
    gcongr
    rw [hc, NNReal.coe_add, coe_nnnorm]
    exact le_add_of_nonneg_right (by simp)
  set δ : ℝ≥0 := (2 * (c * linearBound P C) + 1)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : 2 * (c * (linearBound P C * δ)) ≤ 1 := by
    have h1 : (2 * (c * linearBound P C) + 1) * δ = 1 := mul_inv_cancel₀ (by positivity)
    calc 2 * (c * (linearBound P C * δ)) = 2 * (c * linearBound P C) * δ := by ring
      _ ≤ (2 * (c * linearBound P C) + 1) * δ := by gcongr; exact le_self_add
      _ = 1 := h1
  refine ⟨K', 2 * c, fun κ hκ => ?_⟩
  filter_upwards [hK', h.eventually_eLpNorm_le ht hs hP ha ha0 (ENNReal.coe_pos.2 hκ),
    h.eventually_eLpNorm_le ht hs hP ha ha0 (ENNReal.coe_pos.2 hδ0)] with r h1 h2 h3
  have hb := isConnection_truncate (s := s) hs h.isConnection ha r
  obtain ⟨L', hL1, hL2⟩ := exists_equiv_sliceDeriv_of_near ht ha hb hm
    (h1.memLp_deformationPotential hb) hC hd h3.2.1 hL' (NNReal.coe_pos.2 hc0) hLc
    (by exact_mod_cast hδ1)
  exact ⟨hb, h1, h2.2.2, L', hL1 ▸ isLinearization_sliceDeriv ht hb _ hC hd, fun w => by
    exact_mod_cast hL2 w⟩

variable {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] [MeasurableSpace L]
  [BorelSpace L] [BoundarylessManifold I L] [SigmaCompactSpace L] [T2Space L]
  {e' : Fin 4 → (x : L) → TangentSpace I x} {he' : IsLocalFrameOn I E ∞ e' univ}
  {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I ∞ R] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I R] [SigmaCompactSpace R] [T2Space R]
  {e'' : Fin 4 → (x : R) → TangentSpace I x} {he'' : IsLocalFrameOn I E ∞ e'' univ}
  [MulAction G L] [MulAction G R] {i : OpenPartialHomeomorph L M} {k : OpenPartialHomeomorph R M}
  {s : L → ℝ} {s' : R → ℝ} {σ : M → ℝ} {T : ℝ} {P₁ : Perturbation (I := I) e' q}
  {P₂ : Perturbation (I := I) e'' q} {A : Fin 4 → M → ℍ[ℝ]} {B₁ : Fin 4 → L → ℍ[ℝ]}
  {B₂ : Fin 4 → R → ℍ[ℝ]} {C₁ C₂ : ℝ≥0}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I L] [SigmaCompactSpace L] [T2Space L] in
/-- **The curvatures** of connections which are identified agree. -/
theorem curvature_eq_of_identification [CompleteSpace E]
    (hi : IsFrameIdentification e' e i) {U : Set L} (hU : IsOpen U) (hUi : U ⊆ i.source)
    (hA : ∀ l, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A l)) (hAB : ∀ z ∈ U, ∀ l, A l (i z) = B₁ l z) {x : L}
    (hx : x ∈ U) (m n : Fin 4) : curvature he' B₁ m n x = curvature he A m n (i x) := by
  have h1 : ∀ n l, frameDeriv e' n (B₁ l) x = frameDeriv e n (A l) (i x) := fun n l =>
    frameDeriv_eq_of_identification hi hU hUi (hA l) (fun z hz => (hAB z hz l).symm) hx n
  simp only [curvature, extDeriv, h1, hAB x hx,
    hi.structureFunction_eq (he := he) (he' := he') (hUi hx)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I L] [SigmaCompactSpace L] [T2Space L] in
/-- The self-dual parts of the curvatures agree. -/
theorem selfDualCurvature_eq_of_identification [CompleteSpace E]
    (hi : IsFrameIdentification e' e i) {U : Set L} (hU : IsOpen U) (hUi : U ⊆ i.source)
    (hA : ∀ l, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A l)) (hAB : ∀ z ∈ U, ∀ l, A l (i z) = B₁ l z) {x : L}
    (hx : x ∈ U) (m : Fin 3) :
    selfDualCurvature he' B₁ m x = selfDualCurvature he A m (i x) := by
  simp only [selfDualCurvature, selfDual,
    curvature_eq_of_identification (he := he) (he' := he') hi hU hUi hA hAB hx]

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I L]
  [SigmaCompactSpace L] [T2Space L] [Fintype G] in
/-- The equation on a half. -/
private theorem IsNeckHalf.equation_eq (h : IsNeckHalf G e' e i s σ T) (hs : Continuous s)
    (hT : 0 < T) (h₁ : P₁.IsCarriedBy P (fun x => max 0 (s x)) i) (hA : IsConnection I q A)
    (hB₁ : IsConnection I q B₁) (hAB : ∀ x, s x < 3 / 2 * T → ∀ l, A l (i x) = B₁ l x) {y : M}
    (hy : σ y < T / 2) :
    i.symm y ∈ i.source ∧ i (i.symm y) = y ∧ (∀ l, A l y = B₁ l (i.symm y)) ∧
      (∀ m, selfDualCurvature he A m y = selfDualCurvature he' B₁ m (i.symm y)) ∧
      selfDualForm (selfDualCurvature he A + P.toFun A) y = i.symm.source.indicator
        (selfDualForm (selfDualCurvature he' B₁ + P₁.toFun B₁) ∘ i.symm) y := by
  have := FiniteDimensional.complete ℝ E
  have h1 : y ∈ i.target := by
    rw [h.target_eq]
    exact hy.trans (by linarith)
  have h2 := i.map_target h1
  have h2' := h2
  rw [h.source_eq] at h2'
  have h3 := h.apply_eq _ h2'
  have h4 := i.right_inv h1
  rw [h4] at h3
  have h5 : s (i.symm y) < 3 / 2 * T := by linarith
  have h6 : ∀ m, selfDualCurvature he A m y = selfDualCurvature he' B₁ m (i.symm y) := fun m => by
    rw [selfDualCurvature_eq_of_identification (he := he) h.identification
      (U := {x | s x < 3 / 2 * T}) (isOpen_lt hs continuous_const) (fun x hx => ?_)
      (fun l => (hA l).1) (fun z hz => hAB z hz) h5, h4]
    rw [h.source_eq]
    have hx' : s x < 3 / 2 * T := hx
    show s x < 2 * T
    linarith
  have h7 : ∀ m, P.toFun A m y = P₁.toFun B₁ m (i.symm y) := fun m => by
    rw [← h₁.toFun_eq m hA hB₁ h2 fun z hz => ?_, h4]
    exact hAB z ((le_max_right 0 (s z)).trans_lt (hz.trans_lt (max_lt (by linarith) h5)))
  refine ⟨h2, h4, fun l => by rw [← hAB _ h5, h4], h6, ?_⟩
  rw [indicator_of_mem (show y ∈ i.symm.source from h1), Function.comp_apply, selfDualForm,
    selfDualForm]
  simp only [Pi.add_apply, h6, h7]

omit [Fintype G] in
/-- **The constants and the error on a long neck**, from those on both halves. -/
theorem IsLongNeck.isSliceBound_and_eLpNorm_le (h : IsLongNeck G e' e'' e i k s s' σ T) {D : ℝ}
    (hD : ∀ t, |deriv neckLeft t| ≤ D ∧ |deriv neckRight t| ≤ D)
    (h₁ : P₁.IsCarriedBy P (fun x => max 0 (s x)) i)
    (h₂ : P₂.IsCarriedBy P (fun x => max 0 (s' x)) k) (hPK : P.majorant.bound ≤ 4 * K)
    (hA : IsConnection I q A) (hB₁ : IsConnection I q B₁) (hB₂ : IsConnection I q B₂)
    (hK₁ : IsSliceBound he' P₁ B₁ K) (hK₂ : IsSliceBound he'' P₂ B₂ K)
    (hκ₁ : eLpNorm (selfDualForm (selfDualCurvature he' B₁ + P₁.toFun B₁)) 2 (frameVolume e') ≤ κ)
    (hκ₂ : eLpNorm (selfDualForm (selfDualCurvature he'' B₂ + P₂.toFun B₂)) 2 (frameVolume e'') ≤ κ)
    (hAB₁ : ∀ x, s x < 3 / 2 * T → ∀ l, A l (i x) = B₁ l x)
    (hAB₂ : ∀ x, s' x < 3 / 2 * T → ∀ l, A l (k x) = B₂ l x) (hT : 16 * D * K < T) :
    IsSliceBound he P A (4 * K) ∧
      eLpNorm (selfDualForm (selfDualCurvature he A + P.toFun A)) 2 (frameVolume e) ≤
        (κ + κ : ℝ≥0) := by
  have := FiniteDimensional.complete ℝ E
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0).1
  have hT1 : 0 ≤ 16 * D * K := by positivity
  have hT0 : 0 < T := by linarith
  have hs := h.time_left.contMDiff.continuous
  have hs' := h.time_right.contMDiff.continuous
  have hl := fun {y : M} (hy : σ y < T / 2) =>
    h.left.equation_eq (he := he) (he' := he') hs hT0 h₁ hA hB₁ hAB₁ hy
  have hr := fun {y : M} (hy : -σ y < T / 2) =>
    h.right.equation_eq (he := he) (he' := he'') hs' hT0 h₂ hA hB₂ hAB₂ hy
  have hK : K ≤ 4 * K := le_mul_of_one_le_left' (by norm_num)
  have hK' : (K : ℝ) ≤ (4 * K : ℝ≥0) := NNReal.coe_le_coe.2 hK
  have hlr : ∀ {p : M → Prop}, (∀ y, σ y < T / 2 → p y) → (∀ y, -σ y < T / 2 → p y) → ∀ y, p y :=
    fun h1 h2 y => (lt_or_ge (σ y) (T / 2)).elim (h1 y) fun hy => h2 y (by linarith)
  have hbound : IsSliceBound he P A (4 * K) := by
    refine ⟨fun y m n l => ?_, hlr (fun y hy => ?_) fun y hy => ?_, fun m => hlr (fun y hy => ?_)
      fun y hy => ?_, ?_, hPK⟩
    · exact (abs_structureFunction_le_of_neckHalves he he' he'' hK₁.structureFunction_le
        hK₂.structureFunction_le hT0 h.left h.right y m n l).trans hK'
    · obtain ⟨h1, h2, h3, -⟩ := hl hy
      have h4 := deformationPotential_comp (he := he) (he' := he') (A := A) (B := B₁)
        h.left.identification h1 fun l => by rw [h2, h3]
      rw [h2] at h4
      exact (h4 ▸ hK₁.potential_le _).trans hK'
    · obtain ⟨h1, h2, h3, -⟩ := hr hy
      have h4 := deformationPotential_comp (he := he) (he' := he'') (A := A) (B := B₂)
        h.right.identification h1 fun l => by rw [h2, h3]
      rw [h2] at h4
      exact (h4 ▸ hK₂.potential_le _).trans hK'
    · rw [(hl hy).2.2.2.1 m]
      exact (hK₁.curvature_le m _).trans hK'
    · rw [(hr hy).2.2.2.1 m]
      exact (hK₂.curvature_le m _).trans hK'
    · exact .of_neckHalves he he' he'' hK₁.hasGap hK₂.hasGap h.time_left h.time_right h.time hT0 hD
        (by linarith) h.left h.right (fun l => (hA l).1.continuous) hAB₁ hAB₂
  refine ⟨hbound, ?_⟩
  have h1 := h.left.identification.symm.memLp_indicator_comp (hB₁.memLp_selfDualForm hκ₁)
  have h2 := h.right.identification.symm.memLp_indicator_comp (hB₂.memLp_selfDualForm hκ₂)
  refine (eLpNorm_mono_real (hlr (fun y hy => ?_) fun y hy => ?_)).trans
    ((eLpNorm_add_le h1.1.1.norm h2.1.1.norm one_le_two).trans ?_)
  · exact le_add_of_le_of_nonneg (congrArg norm (hl hy).2.2.2.2).le (norm_nonneg _)
  · exact le_add_of_nonneg_of_le (norm_nonneg _) (congrArg norm (hr hy).2.2.2.2).le
  · rw [eLpNorm_norm, eLpNorm_norm, ENNReal.coe_add]
    exact add_le_add (h1.2.trans hκ₁) (h2.2.trans hκ₂)

/-- **Approximate solutions on a long neck**, from approximate solutions on both halves. -/
theorem IsLongNeck.isApproximate (h : IsLongNeck G e' e'' e i k s s' σ T) {D : ℝ}
    (hD : ∀ t, |deriv neckLeft t| ≤ D ∧ |deriv neckRight t| ≤ D)
    (hP : P.IsLocalOver fun y => max (-T) (min T (σ y)))
    (hP₁ : P₁.IsLocalOver fun x => max 0 (s x)) (hP₂ : P₂.IsLocalOver fun x => max 0 (s' x))
    (h₁ : P₁.IsCarriedBy P (fun x => max 0 (s x)) i)
    (h₂ : P₂.IsCarriedBy P (fun x => max 0 (s' x)) k) (hPK : P.majorant.bound ≤ 4 * K)
    (ht : IsTwist e q) (ht₁ : IsTwist e' q) (ht₂ : IsTwist e'' q) (hC : IsEmbedded he q C)
    (hC₁ : IsEmbedded he' q C₁) (hC₂ : IsEmbedded he'' q C₂)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (hd₁ : DenseRange (smoothJet (twistForm q) imaginaryForms he'))
    (hd₂ : DenseRange (smoothJet (twistForm q) imaginaryForms he'')) (hA : IsConnection I q A)
    (hB₁ : IsApproximate he' P₁ B₁ K c κ) (hB₂ : IsApproximate he'' P₂ B₂ K c κ)
    (hAB₁ : ∀ x, s x < 3 / 2 * T → ∀ l, A l (i x) = B₁ l x)
    (hAB₂ : ∀ x, s' x < 3 / 2 * T → ∀ l, A l (k x) = B₂ l x)
    (hT : 1 + D + 16 * D * K + 8 * (c * (‖symbolSum‖ * D)) < T) :
    IsApproximate he P A (4 * K) (8 * c) (κ + κ) := by
  have := FiniteDimensional.complete ℝ E
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0).1
  have hT1 : 0 ≤ 16 * D * K := by positivity
  have hT2 : 0 ≤ 8 * (c * (‖symbolSum‖ * D)) := by positivity
  have hT0 : 0 < T := by linarith
  obtain ⟨hbound, hκ⟩ := h.isSliceBound_and_eLpNorm_le (he := he) hD h₁ h₂ hPK hA hB₁.isConnection
    hB₂.isConnection hB₁.isSliceBound hB₂.isSliceBound hB₁.eLpNorm_le hB₂.eLpNorm_le hAB₁ hAB₂
    (by linarith)
  refine ⟨hA, hbound, hκ, ?_⟩
  obtain ⟨L₁, hL₁, hc₁⟩ := hB₁.exists_equiv
  obtain ⟨L₂, hL₂, hc₂⟩ := hB₂.exists_equiv
  have hm := hbound.memLp_deformationPotential hA
  have hm₁ := hB₁.isSliceBound.memLp_deformationPotential hB₁.isConnection
  have hm₂ := hB₂.isSliceBound.memLp_deformationPotential hB₂.isConnection
  obtain ⟨L', hL', hc'⟩ := h.exists_equiv_sliceDeriv hT0 hD hP hP₁ hP₂ h₁ h₂ ht hA hm hC hd ht₁
    hB₁.isConnection hm₁ hC₁ hd₁ ht₂ hB₂.isConnection hm₂ hC₂ hd₂ hAB₁ hAB₂ c.coe_nonneg
    (hL₁.eq hd₁ (isLinearization_sliceDeriv ht₁ hB₁.isConnection hm₁ hC₁ hd₁)) hc₁
    (hL₂.eq hd₂ (isLinearization_sliceDeriv ht₂ hB₂.isConnection hm₂ hC₂ hd₂)) hc₂ (by linarith)
    (by linarith)
  exact ⟨L', hL' ▸ isLinearization_sliceDeriv ht hA hm hC hd, by exact_mod_cast hc'⟩

end FurtherProofs.PropertyP
