/-
The number of solutions with insertions on isometric framed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.GeneralPosition
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Regular

/-!
# Numbers of solutions and isometries

An isometry of framed four-manifolds gives a bijection of the solutions with insertions, and so the
numbers of solutions are the same for corresponding complex structures on forms.

## Main results

* `FurtherProofs.PropertyP.IsIsometry.isInGeneralPosition_push`: general position.
* `FurtherProofs.PropertyP.IsIsometry.insertionCount_push`: the numbers.
-/

open scoped Manifold ContDiff ENNReal NNReal Matrix Quaternion
open MeasureTheory Set Manifold Module

noncomputable section

namespace FurtherProofs.PropertyP

/-- Isomorphisms do not change the index. -/
private theorem index_comp_equiv {E F E₁ F₁ : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup F₁] [Module ℝ F₁] (D : E →ₗ[ℝ] F)
    (T : E ≃ₗ[ℝ] E₁) (S : F ≃ₗ[ℝ] F₁) :
    (S.toLinearMap ∘ₗ D ∘ₗ T.symm.toLinearMap).index = D.index := by
  have h1 : (S.toLinearMap ∘ₗ D ∘ₗ T.symm.toLinearMap).ker = D.ker.map T.toLinearMap := by
    ext x
    simp [LinearMap.mem_ker]
  have h2 : D.range.map S.toLinearMap = (S.toLinearMap ∘ₗ D ∘ₗ T.symm.toLinearMap).range := by
    rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ T.symm.range]
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub, h1, T.finrank_map_eq,
    (Submodule.Quotient.equiv _ _ S h2).finrank_eq]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N]
  {e e' : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 4 → (y : N) → TangentSpace I y}
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {hf : IsLocalFrameOn I E ∞ f univ} {φ : M ≃ₘ^∞⟮I, I⟯ N}
  (h : IsIsometry G he e' f φ) (he' : IsLocalFrameOn I E ∞ e' univ) (ht : IsTwist e q)
  (ht' : IsTwist e' q) {A B : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A)
  (hB : IsConnection I q B)

namespace IsIsometry

include h he' ht ht' hA hB in
/-- Connections near each other are carried to such connections. -/
theorem isNear_pushForm_iff :
    IsNear f (pushForm he e' φ A) (pushForm he e' φ B) ↔ IsNear e A B := by
  have h1 : ∀ x, ‖toForm (pushForm he e' φ A - pushForm he e' φ B) (φ x)‖ = ‖toForm (A - B) x‖ :=
    fun x => by
      rw [← pushForm_sub, toForm_pushForm,
        norm_formTurn (Matrix.mem_specialOrthogonalGroup_iff.1 (h.mem x)).1]
  have h2 := (h.isConnection_pushForm (he := he) ht ht' he' hA).continuous_toForm_sub
    (h.isConnection_pushForm (he := he) ht ht' he' hB)
  have h3 := hA.continuous_toForm_sub hB
  have h4 := measurePreserving_of_diffeomorph h.mfderiv_eq
  rw [h.frameVolume_eq] at h4
  have h5 : eLpNorm (toForm (pushForm he e' φ A - pushForm he e' φ B)) 2 (frameVolume f) =
      eLpNorm (toForm (A - B)) 2 (frameVolume e) := by
    rw [← eLpNorm_comp_measurePreserving h2.aestronglyMeasurable h4]
    exact eLpNorm_congr_norm_ae (ae_of_all _ h1)
  constructor
  · rintro ⟨h6, K, hK⟩
    exact ⟨⟨h3.aestronglyMeasurable, h5 ▸ h6.2⟩, K, fun x => (h1 x).symm.trans_le (hK _)⟩
  · rintro ⟨h6, K, hK⟩
    refine ⟨⟨h2.aestronglyMeasurable, h5.symm ▸ h6.2⟩, K, fun y => ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, φ x = y := ⟨_, φ.apply_symm_apply y⟩
    exact (h1 x).trans_le (hK x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] in
include h he' in
/-- **Gauge equivalent connections** are carried to such connections. -/
theorem isGaugeEquivalent_pushForm_iff : IsGaugeEquivalent f q (pushForm he e' φ A)
    (pushForm he e' φ B) ↔ IsGaugeEquivalent e q A B := by
  constructor
  · rintro ⟨v, hv, h1⟩
    have hu : (fun x => v (φ x)) ∈ gaugeGroup I q := ⟨hv.1.comp φ.contMDiff, fun _ => hv.2.1 _,
      fun g x => (congrArg (fun y => v y * q g) (h.map_smul g x)).trans (hv.2.2 g _)⟩
    have h2 := h.gaugeTransform_pushForm (he := he) (A := A) hu.1
    simp only [φ.apply_symm_apply] at h2
    exact ⟨_, hu, injective_pushForm he' (h2.symm.trans h1)⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, h.mem_gaugeGroup hu, h.gaugeTransform_pushForm hu.1⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] in
include h in
/-- Bounded forms are carried to bounded forms. -/
theorem exists_norm_pushForm_le_iff (A : Fin 4 → M → ℍ[ℝ]) :
    (∃ K, ∀ i y, ‖pushForm he e' φ A i y‖ ≤ K) ↔ ∃ K, ∀ i x, ‖A i x‖ ≤ K := by
  have h1 : ∀ x, ‖toForm (pushForm he e' φ A) (φ x)‖ = ‖toForm A x‖ := fun x => by
    rw [toForm_pushForm, norm_formTurn (Matrix.mem_specialOrthogonalGroup_iff.1 (h.mem x)).1]
  have h2 : ∀ {K : ℝ} {a : FormSpace}, (∀ i, ‖a i‖ ≤ K) → ‖a‖ ≤ ∑ _i : Fin 4, K := fun ha =>
    (norm_le_sum_norm _).trans (Finset.sum_le_sum fun i _ => ha i)
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨_, fun i x => (PiLp.norm_apply_le (toForm A x) i).trans
      ((h1 x).symm.trans_le (h2 fun i => hK i (φ x)))⟩
  · rintro ⟨K, hK⟩
    refine ⟨∑ _i : Fin 4, K, fun i y => ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, φ x = y := ⟨_, φ.apply_symm_apply y⟩
    exact (PiLp.norm_apply_le (toForm (pushForm he e' φ A) (φ x)) i).trans
      ((h1 x).trans_le (h2 fun i => hK i x))

variable [BoundarylessManifold I N] [SigmaCompactSpace N] [T2Space M] [T2Space N]
  {T : TwistedJets (twistForm q) imaginaryForms he ≃L[ℝ]
    TwistedJets (twistForm q) imaginaryForms hf}
  (hT : ∀ J, ∀ᵐ x ∂frameVolume e,
    ((T J).1.1 (φ x)).1 = formTurn (frameMatrix he e' x) (J.1.1 x).1)
  {S : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) ≃L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)}
  (hS : ∀ F, ∀ᵐ x ∂frameVolume e,
    (S F).1 (φ x) = formTurn (valueTurn (frameMatrix he e' x)) (F.1 x))
  {P : Perturbation (I := I) e q} {P' : Perturbation (I := I) f q}
  (hP : IsPushedTerm he e' φ P P') (htf : IsTwist f q)

include he' hT hS hP ht ht' htf

/-- **General position** is preserved by isometries. -/
theorem isInGeneralPosition_push {ι κ : Type*} [Fintype ι] [Fintype κ] {C : Insertions e G ι κ ℂ}
    (hC : C.IsAdmissible P) (h1 : IsInGeneralPosition he P C) :
    IsInGeneralPosition hf P' (C.push h.toIsFrameDiffeo he he') := by
  have h2 : ∀ {B : Fin 4 → N → ℍ[ℝ]} {D' : TwistedJets (twistForm q) imaginaryForms hf →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)}, IsSolution hf P' B →
      (∃ K, ∀ i x, ‖B i x‖ ≤ K) → IsLinearization hf P' B D' → ∃ A D, IsConnection I q A ∧
        pushForm he e' φ A = B ∧ IsSolution he P A ∧ (∃ K, ∀ i x, ‖A i x‖ ≤ K) ∧
          IsLinearization he P A D ∧ D.toLinearMap.index = D'.toLinearMap.index := by
    intro B D' hB hb hD'
    obtain ⟨A, hA, rfl⟩ := h.exists_pushForm_eq (he := he) ht ht' he' hB.isConnection
    obtain ⟨D, rfl⟩ : ∃ D, S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap = D' :=
      ⟨S.symm.toContinuousLinearMap ∘L D' ∘L T.toContinuousLinearMap, by ext J : 1; simp⟩
    exact ⟨A, D, hA, rfl, (h.isSolution_pushForm_iff he' hP ht ht' hA).1 hB,
      (h.exists_norm_pushForm_le_iff A).1 hb,
      (h.isLinearization_push_iff he' hP ht htf hT hS hA).1 hD',
      (index_comp_equiv D.toLinearMap T.toLinearEquiv S.toLinearEquiv).symm⟩
  constructor
  · intro B y J D' hB hb hD' hJ
    obtain ⟨x, rfl⟩ : ∃ x : ι → M, (fun i => φ (x i)) = y :=
      ⟨fun i => φ.symm (y i), funext fun i => φ.apply_symm_apply _⟩
    obtain ⟨A, D, hA, rfl, hA1, hA2, hD, hi⟩ := h2 hB hb hD'
    rw [← hi]
    refine h1.two_mul_card_le hA1 hA2 hD (x := x) fun i hi => ?_
    obtain ⟨h3, h4⟩ := hJ i hi
    rw [C.value_push] at h4
    exact ⟨φ.symm_apply_apply (x i) ▸ h3, h4⟩
  · intro B y D' hB hb hD' hy hv hi
    obtain ⟨x, rfl⟩ : ∃ x : ι → M, (fun i => φ (x i)) = y :=
      ⟨fun i => φ.symm (y i), funext fun i => φ.apply_symm_apply _⟩
    obtain ⟨A, D, hA, rfl, hA1, hA2, hD, hi'⟩ := h2 hB hb hD'
    rw [C.value_push] at hv
    exact (h.isRegularInsertion_push_iff he' hT hS hP ht htf hC hA).2
      (h1.isRegularInsertion hA1 hA2 hD (fun i => φ.symm_apply_apply (x i) ▸ hy i) hv
        (hi'.trans hi))

variable {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {C : Insertions e G ι κ Φ} (hC : C.IsAdmissible P) {A₀ : Fin 4 → M → ℍ[ℝ]}
  (hA₀ : IsConnection I q A₀)

omit hT hS [T2Space M] [T2Space N] [BoundarylessManifold I N] [SigmaCompactSpace N] htf
  [Fintype ι] [NormedSpace ℂ Φ] in
include hA₀ in
/-- Solutions with insertions correspond. -/
theorem mem_insertionsNear_push_iff (hA : IsConnection I q A) {x : ι → M} :
    (pushForm he e' φ A, fun i => φ (x i)) ∈ insertionsNear hf P'
      (C.push h.toIsFrameDiffeo he he') (pushForm he e' φ A₀) ↔
        (A, x) ∈ insertionsNear he P C A₀ := by
  refine and_congr (and_congr (h.isSolution_pushForm_iff he' hP ht ht' hA)
    (h.isNear_pushForm_iff he' ht ht' hA hA₀)) (and_congr (forall_congr' fun i => ?_) ?_)
  · show φ.symm (φ (x i)) ∈ C.domain i ↔ _
    rw [φ.symm_apply_apply]
  · rw [C.value_push]

variable [I.Boundaryless] [Fintype G] [FiniteDimensional ℂ Φ] {s : M → ℍ[ℝ]} {s' : N → ℍ[ℝ]}
  (hs : IsComplexField he G s) (hs' : IsComplexField hf G s')
  (hss : ∀ x, s' (φ x) = quaternionTurn (frameMatrix he e' x) (s x)) {K₀ : ℝ≥0}
  (hK₀ : IsEmbedded he q K₀) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
  (hPc : P.HasCompactDomain) {τ : M → ℝ} (hτ : IsExhaustion e τ) {R : ℝ}
  (hR : ∀ x i j k, |structureFunction he i j k x| ≤ R) (hb : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)

include hC hA₀ hss hK₀ hd hPc hτ hR hb

/-- **The numbers of solutions with insertions** are the same. -/
theorem insertionCount_push : insertionCount P' (C.push h.toIsFrameDiffeo he he')
    (pushForm he e' φ A₀) htf hs' = insertionCount P C A₀ ht hs := by
  have hmem : ∀ {A : Fin 4 → M → ℍ[ℝ]} {x : ι → M}, IsConnection I q A →
      ((pushForm he e' φ A, fun i => φ (x i)) ∈ insertionsNear hf P'
        (C.push h.toIsFrameDiffeo he he') (pushForm he e' φ A₀) ↔
          (A, x) ∈ insertionsNear he P C A₀) := fun hA =>
    h.mem_insertionsNear_push_iff he' ht ht' hP hA₀ hA
  have hex : ∀ z ∈ insertionsNear hf P' (C.push h.toIsFrameDiffeo he he') (pushForm he e' φ A₀),
      ∃ A x, (A, x) ∈ insertionsNear he P C A₀ ∧
        (pushForm he e' φ A, fun i => φ (x i)) = z := by
    rintro ⟨B, y⟩ hz
    obtain ⟨A, hA, rfl⟩ := h.exists_pushForm_eq (he := he) ht ht' he' hz.1.1.isConnection
    obtain ⟨x, rfl⟩ : ∃ x : ι → M, (fun i => φ (x i)) = y :=
      ⟨fun i => φ.symm (y i), funext fun i => φ.apply_symm_apply _⟩
    exact ⟨A, x, (hmem hA).1 hz, rfl⟩
  have hx : ∀ {x x' : ι → M}, (fun i => φ (x i)) = (fun i => φ (x' i)) → x = x' := fun hx =>
    funext fun i => φ.injective (congrFun hx i)
  let ψ : Quotient (insertionSetoid he P C A₀) → Quotient (insertionSetoid hf P'
      (C.push h.toIsFrameDiffeo he he') (pushForm he e' φ A₀)) := fun c =>
    ⟦⟨(pushForm he e' φ c.out.1.1, fun i => φ (c.out.1.2 i)),
      (hmem c.out.2.1.1.isConnection).2 c.out.2⟩⟧
  refine (finsum_eq_of_bijective ψ ⟨fun c d hcd => ?_, fun d => ?_⟩ fun c => ?_).symm
  · have h1 : IsGaugeEquivalent f q (pushForm he e' φ c.out.1.1) (pushForm he e' φ d.out.1.1) ∧
        (fun i => φ (c.out.1.2 i)) = fun i => φ (d.out.1.2 i) := Quotient.exact hcd
    exact Quotient.out_equiv_out.1 ⟨(h.isGaugeEquivalent_pushForm_iff he').1 h1.1, hx h1.2⟩
  · obtain ⟨A, x, hz, h1⟩ := hex d.out.1 d.out.2
    refine ⟨⟦⟨(A, x), hz⟩⟧, ?_⟩
    have h2 := Quotient.mk_out (s := insertionSetoid he P C A₀) ⟨(A, x), hz⟩
    rw [← d.out_eq]
    refine Quotient.sound ⟨?_, ?_⟩
    · rw [← h1]
      exact (h.isGaugeEquivalent_pushForm_iff he').2 h2.1
    · rw [← h1]
      exact congrArg (fun (x : ι → M) i => φ (x i)) h2.2
  · obtain ⟨A, x, hz, h1⟩ := hex (ψ c).out.1 (ψ c).out.2
    have h2 : IsGaugeEquivalent f q (ψ c).out.1.1 (pushForm he e' φ c.out.1.1) ∧
        (ψ c).out.1.2 = fun i => φ (c.out.1.2 i) :=
      Quotient.mk_out (s := insertionSetoid hf P' (C.push h.toIsFrameDiffeo he he')
        (pushForm he e' φ A₀)) _
    rw [← h1] at h2 ⊢
    have h3 := (h.isGaugeEquivalent_pushForm_iff he').1 h2.1
    have h4 := hz.1.2.exists_norm_le_of_bounded hb
    rw [h.insertionSign_push he' hT hS hP ht htf hC hz.1.1.isConnection hs hs' hss
      (memLp_top_deformationPotential (fun i => (hz.1.1.isConnection i).1.continuous) hR
        h4.choose_spec) hK₀ hd hPc, hx h2.2]
    exact (insertionSign_eq_of_isGaugeEquivalent ht hK₀ hd hC hs hPc hτ hR hz.1.1.isConnection h4
      (c.out.2.1.2.exists_norm_le_of_bounded hb) h3 (hx h2.2 ▸ hz.2.2)).symm

end IsIsometry

end FurtherProofs.PropertyP
