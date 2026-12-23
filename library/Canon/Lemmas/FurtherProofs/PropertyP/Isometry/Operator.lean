/-
The linearised equation on isometric framed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Perturbation
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Spaces
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TurnedAdjoint
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.SliceEquation

/-!
# Solutions and isometries

An isometry of framed four-manifolds carries solutions of the perturbed equation of
anti-self-duality to solutions, and their linearised equations correspond.

## Main definition

* `FurtherProofs.PropertyP.pushValue he e' φ w`: the image of the form `w`.

## Main results

* `FurtherProofs.PropertyP.IsIsometry.isSolution_pushForm_iff`: solutions.
* `FurtherProofs.PropertyP.IsIsometry.isLinearization_push_iff`: linearised equations.
-/

open scoped Manifold ContDiff ENNReal NNReal Matrix Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

theorem selfDualForm_eq_zero_iff {X : Type*} {c : Fin 3 → X → ℍ[ℝ]} {x : X} :
    selfDualForm c x = 0 ↔ ∀ i, c i x = 0 := by
  refine ⟨fun h i => congrArg (fun a : FormSpace => a i.succ) h, fun h => ?_⟩
  ext i : 1
  exact Fin.cases rfl h i

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {e e' : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 4 → (y : N) → TangentSpace I y}
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {φ : M ≃ₘ^∞⟮I, I⟯ N}

/-- The components in the frame `f` of the image of a one-form, as an element of the space of
values. -/
def pushValue (he : IsLocalFrameOn I E ∞ e univ) (e' : Fin 4 → (x : M) → TangentSpace I x)
    (φ : M ≃ₘ^∞⟮I, I⟯ N) (w : M → FormSpace) (y : N) : FormSpace :=
  formTurn (frameMatrix he e' (φ.symm y)) (w (φ.symm y))

theorem components_pushValue (w : M → FormSpace) :
    components (pushValue he e' φ w) = pushForm he e' φ (components w) := rfl

theorem pushValue_apply (w : M → FormSpace) (x : M) :
    pushValue he e' φ w (φ x) = formTurn (frameMatrix he e' x) (w x) := by
  rw [pushValue, φ.symm_apply_apply]

variable (h : IsIsometry G he e' f φ) (he' : IsLocalFrameOn I E ∞ e' univ)
  {A : Fin 4 → M → ℍ[ℝ]} {w : M → FormSpace}

include he' in
theorem contMDiff_pushValue (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) :
    ContMDiff I 𝓘(ℝ, FormSpace) ∞ (pushValue he e' φ w) := fun y =>
  (contMDiffAt_turned (fun i k => contMDiff_frameMatrix he he' i k _) (hw _)).comp y
    φ.symm.contMDiff.contMDiffAt

namespace IsIsometry

variable [FiniteDimensional ℝ E] [IsManifold I ∞ N] {hf : IsLocalFrameOn I E ∞ f univ}

include h he' in
/-- **The deformation operator** of the image of a connection. -/
theorem deformationAt_pushValue (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (x : M) :
    deformationAt hf (pushForm he e' φ A) (pushValue he e' φ w) (φ x) =
      formTurn (valueTurn (frameMatrix he e' x)) (deformationAt he A w x) := by
  have := FiniteDimensional.complete ℝ E
  have h1 := h.isFrameIdentification
  have h2 : ∀ k, frameDeriv f k (pushValue he e' φ w) (φ x) =
      frameDeriv e' k (fun y => formTurn (frameMatrix he e' y) (w y)) x := fun k =>
    (frameDeriv_eq_of_identification h1 isOpen_univ (subset_univ _) (contMDiff_pushValue he' hw)
      (fun z _ => (pushValue_apply w z).symm) (mem_univ x) k).symm
  have h3 := deformationPotential_comp (he := hf) (he' := he') (A := pushForm he e' φ A)
    (B := formIn he e' A) h1 (mem_univ x) fun i => pushForm_apply A i x
  rw [← deformationAt_formIn (hf := he') h.mem (hw x), deformationAt, deformationAt, h3]
  simp only [h2]
  rw [pushValue_apply]
  rfl

omit h he' [FiniteDimensional ℝ E] [MulAction G M] [MulAction G N] [IsManifold I ∞ N] in
/-- Self-dual parts as values of the deformation operator. -/
theorem selfDualForm_eq_formTurn {c : Fin 3 → M → ℍ[ℝ]} {c' : Fin 3 → N → ℍ[ℝ]} {x : M}
    (hc : ∀ i, c' i (φ x) = ∑ k, selfDualTurn (frameMatrix he e' x) i k • c k x) :
    selfDualForm c' (φ x) = formTurn (valueTurn (frameMatrix he e' x)) (selfDualForm c x) := by
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [formTurn_valueTurn_zero]
    rfl
  · rw [formTurn_valueTurn_succ]
    exact hc i

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [MeasurableSpace N] [BorelSpace N]
  {P : Perturbation (I := I) e q} {P' : Perturbation (I := I) f q} (hP : IsPushedTerm he e' φ P P')
  (ht : IsTwist e q) (ht' : IsTwist e' q)

include h he' hP ht ht'

/-- **Solutions correspond.** -/
theorem isSolution_pushForm_iff (hA : IsConnection I q A) :
    IsSolution hf P' (pushForm he e' φ A) ↔ IsSolution he P A := by
  have := FiniteDimensional.complete ℝ E
  have h1 : ∀ x, selfDualForm (fun i y => selfDualCurvature hf (pushForm he e' φ A) i y +
      P'.toFun (pushForm he e' φ A) i y) (φ x) = formTurn (valueTurn (frameMatrix he e' x))
        (selfDualForm (fun i x => selfDualCurvature he A i x + P.toFun A i x) x) := fun x => by
    refine selfDualForm_eq_formTurn fun i => ?_
    rw [h.selfDualCurvature_pushForm he' (fun i => (hA i).1), hP.toFun_eq i x hA,
      ← Finset.sum_add_distrib]
    simp only [smul_add]
  have h3 : ∀ x, (∀ i, selfDualCurvature hf (pushForm he e' φ A) i (φ x) +
      P'.toFun (pushForm he e' φ A) i (φ x) = 0) ↔
        ∀ i, selfDualCurvature he A i x + P.toFun A i x = 0 := fun x => by
    rw [← selfDualForm_eq_zero_iff (c := fun i y => selfDualCurvature hf (pushForm he e' φ A) i y +
      P'.toFun (pushForm he e' φ A) i y), h1, ← norm_eq_zero, norm_formTurn_valueTurn (h.mem x),
        norm_eq_zero, selfDualForm_eq_zero_iff]
  have h4 : Integrable (energyDensity hf (pushForm he e' φ A)) (frameVolume f) ↔
      Integrable (energyDensity he A) (frameVolume e) := by
    rw [← h.frameVolume_eq, ← (measurePreserving_of_diffeomorph h.mfderiv_eq).integrable_comp_emb
      φ.toHomeomorph.measurableEmbedding]
    refine iff_of_eq (congrArg (fun u => Integrable u _) (funext fun x => ?_))
    exact h.energyDensity_pushForm he' (fun i => (hA i).1) x
  refine ⟨fun h5 => ⟨hA, fun i x => (h3 x).1 (fun i => h5.selfDualCurvature_add i _) i,
    h4.1 h5.integrable⟩, fun h5 => ⟨h.isConnection_pushForm ht ht' he' hA, fun i y => ?_,
      h4.2 h5.integrable⟩⟩
  obtain ⟨x, rfl⟩ : ∃ x, φ x = y := ⟨_, φ.apply_symm_apply y⟩
  exact (h3 x).2 (fun i => h5.selfDualCurvature_add i x) i

omit he' hP ht ht' in
/-- A property holds almost everywhere exactly when it does along the isometry. -/
theorem ae_comp_iff {p : N → Prop} :
    (∀ᵐ x ∂frameVolume e, p (φ x)) ↔ ∀ᵐ y ∂frameVolume f, p y := by
  rw [← h.frameVolume_eq]
  exact ae_comp_diffeomorph_iff h.mfderiv_eq

variable [BoundarylessManifold I N] [SigmaCompactSpace N] [T2Space M] [T2Space N]
  (htf : IsTwist f q)
  {T : TwistedJets (twistForm q) imaginaryForms he ≃L[ℝ]
    TwistedJets (twistForm q) imaginaryForms hf}
  (hT : ∀ J, ∀ᵐ x ∂frameVolume e,
    ((T J).1.1 (φ x)).1 = formTurn (frameMatrix he e' x) (J.1.1 x).1)
  {S : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) ≃L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)}
  (hS : ∀ F, ∀ᵐ x ∂frameVolume e,
    (S F).1 (φ x) = formTurn (valueTurn (frameMatrix he e' x)) (F.1 x))

omit hP ht ht' [T2Space M] in
include hT htf in
/-- The images of smooth forms. -/
theorem isSmoothJet_push {J : TwistedJets (twistForm q) imaginaryForms he}
    (hJ : IsSmoothJet J w) : IsSmoothJet (T J) (pushValue he e' φ w) := by
  refine isSmoothJet_of_ae_eq htf (contMDiff_pushValue he' hJ.contMDiff) (h.ae_comp_iff.1 ?_)
  filter_upwards [hT J, hJ.ae_eq] with x h1 h2
  rw [h1, h2, pushValue_apply]

omit hP ht' [SigmaCompactSpace N] [T2Space N] in
include hT in
/-- Every smooth form is an image. -/
theorem exists_isSmoothJet_of_push {J : TwistedJets (twistForm q) imaginaryForms he}
    {v : N → FormSpace} (hJ : IsSmoothJet (T J) v) :
    ∃ w, IsSmoothJet J w ∧ pushValue he e' φ w = v := by
  have hO := fun x => norm_formTurn (Matrix.mem_specialOrthogonalGroup_iff.1 (h.mem x)).1
  set w : M → FormSpace := fun x => formTurn (frameMatrix he e' x)ᵀ (v (φ x))
  have h1 : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w := fun x =>
    contMDiffAt_turned (fun i k => contMDiff_frameMatrix he he' k i x)
      ((hJ.contMDiff.comp φ.contMDiff) x)
  refine ⟨w, isSmoothJet_of_ae_eq ht h1 ?_, funext fun y => ?_⟩
  · filter_upwards [hT J, h.ae_comp_iff.2 hJ.ae_eq] with x h2 h3
    rw [h3] at h2
    rw [← (formTurn_transpose_apply (hO x) (J.1.1 x).1).1, ← h2]
  · obtain ⟨x, rfl⟩ : ∃ x, φ x = y := ⟨_, φ.apply_symm_apply y⟩
    rw [pushValue_apply, (formTurn_transpose_apply (hO x) _).2]

omit ht' in
include hT hS htf in
/-- **The linearised equations correspond.** -/
theorem isLinearization_push_iff (hA : IsConnection I q A)
    {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} :
    IsLinearization hf P' (pushForm he e' φ A)
        (S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap) ↔
      IsLinearization he P A D := by
  have h1 : ∀ {J w}, IsSmoothJet (he := he) (r := twistForm q) (V₀ := imaginaryForms) J w → ∀ x,
      deformationAt hf (pushForm he e' φ A) (pushValue he e' φ w) (φ x) +
        selfDualForm (P'.deriv (pushForm he e' φ A) (components (pushValue he e' φ w))) (φ x) =
      formTurn (valueTurn (frameMatrix he e' x)) (deformationAt he A w x +
        selfDualForm (P.deriv A (components w)) x) := fun hJ x => by
    rw [map_add, h.deformationAt_pushValue he' hJ.contMDiff, components_pushValue,
      selfDualForm_eq_formTurn fun i => hP.deriv_eq i x hA hJ.isConnection]
  constructor
  · intro h2 J w hJ
    have h3 := h2 (T J) _ (h.isSmoothJet_push he' htf hT hJ)
    have h4 : (S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap) (T J) = S (D J) :=
      congrArg (fun K => S (D K)) (T.symm_apply_apply J)
    rw [h4] at h3
    filter_upwards [h.ae_comp_iff.2 h3, hS (D J)] with x h5 h6
    refine (formTurn_transpose_apply (norm_formTurn_valueTurn (h.mem x)) _).1.symm.trans ?_
    rw [← h6, h5]
    refine (congrArg _ (h1 hJ x)).trans ?_
    exact (formTurn_transpose_apply (norm_formTurn_valueTurn (h.mem x)) _).1
  · intro h2 J' v hJ'
    obtain ⟨J, rfl⟩ : ∃ J, T J = J' := ⟨_, T.apply_symm_apply J'⟩
    obtain ⟨w, hJ, rfl⟩ := h.exists_isSmoothJet_of_push he' ht hT hJ'
    have h4 : (S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap) (T J) = S (D J) :=
      congrArg (fun K => S (D K)) (T.symm_apply_apply J)
    rw [h4]
    refine h.ae_comp_iff.1 ?_
    filter_upwards [hS (D J), h2 J w hJ] with x h5 h6
    rw [h5, h6]
    exact (h1 hJ x).symm

end IsIsometry

end FurtherProofs.PropertyP
