/-
Identifications of orbifolds with bundles carry one-forms and subbundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FormMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Restrict
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Torsion

/-!
# Identifications of orbifolds and one-forms

An identification of orbifolds with bundles identifies the bundles of one-forms as well, and the
bundles whose fibres are the same subspace.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsIdentification.forms`: one-forms are carried to
  one-forms.
* `FurtherProofs.Orbifold.MetricBundle.IsIdentification.restrict`: subbundles.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X} {x : X'}
  {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F' : MetricBundle T' V} {F : MetricBundle T V}

omit [OrbifoldSpace I X] in
/-- Matrices acting on the components of one-forms and linear maps on their values. -/
theorem contMDiffAt_formMap {m : ℕ} {B : Cover I' X' → Matrix (Fin m) (Fin m) ℝ}
    {A : Cover I' X' → V →L[ℝ] V} {y : Cover I' X'}
    (hB : ∀ i l, ContMDiffAt I' 𝓘(ℝ) ∞ (fun z => B z i l) y)
    (hA : ContMDiffAt I' 𝓘(ℝ, V →L[ℝ] V) ∞ A y) :
    ContMDiffAt I' 𝓘(ℝ, (PiLp 2 fun _ : Fin m => V) →L[ℝ] PiLp 2 fun _ : Fin m => V) ∞
      (fun z => InstantonKnot.formMap (B z) (A z)) y := by
  refine InstantonKnot.contMDiffAt_clm_of_apply fun a => ?_
  refine ((PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt.comp y (contMDiffAt_pi_space.2
    fun i => contMDiffAt_finsetSum fun l (_ : l ∈ Finset.univ) => (hB i l).smul
      (hA.clm_apply (contMDiffAt_const (c := a l))))).congr_of_eventuallyEq (.of_forall fun z => ?_)
  exact PiLp.ext fun i => InstantonKnot.formMap_apply _ _ a i

/-- The identifications of the fibres of tensor products extend to a smooth map. -/
theorem IsLift.exists_tensor (h : F'.IsLift F j x e) {m : ℕ}
    {L' L : Cover I' X' → (PiLp 2 fun _ : Fin m => V) ≃ₗᵢ[ℝ] PiLp 2 fun _ : Fin m => V}
    {Q' Q B : Cover I' X' → Matrix (Fin m) (Fin m) ℝ}
    (hL' : ∀ y a i, L' y a i =
      ∑ p, Q' y i p • F'.cover.turn (T'.cover.index (lift x)) y (a p))
    (hL : ∀ y a i, L y a i =
      ∑ p, Q y i p • F.cover.turn (T.cover.index (lift (j x))) (e y) (a p))
    (hB : ∀ᶠ y in 𝓝 (lift x), ∀ i l, ContMDiffAt I' 𝓘(ℝ) ∞ (fun y => B y i l) y)
    (hQ : ∀ᶠ y in 𝓝[insert (lift x) regular] lift x, B y * Q' y = Q y) :
    ∃ A, (∀ᶠ y in 𝓝 (lift x),
      ContMDiffAt I' 𝓘(ℝ, (PiLp 2 fun _ : Fin m => V) →L[ℝ] PiLp 2 fun _ : Fin m => V) ∞ A y) ∧
      (fun y => ((L' y).symm.trans (L y)).toContinuousLinearEquiv.toContinuousLinearMap)
        =ᶠ[𝓝[insert (lift x) regular] lift x] A := by
  obtain ⟨A, hA, hA'⟩ := h.exists_transition_index
  refine ⟨_, (hB.and hA).mono fun y hy => contMDiffAt_formMap hy.1 hy.2, ?_⟩
  filter_upwards [hA', hQ] with y hy hy'
  refine ContinuousLinearMap.ext fun a => PiLp.ext fun i => ?_
  obtain ⟨b, rfl⟩ := (L' y).surjective a
  rw [InstantonKnot.formMap_apply, ← hy]
  show L y ((L' y).symm (L' y b)) i = _
  simp only [LinearIsometryEquiv.symm_apply_apply, hL, hL', map_sum, map_smul,
    InstantonKnot.MetricBundle.transition_apply, InstantonKnot.sum_smul_sum_smul, hy']

theorem IsLift.forms (h : F'.IsLift F j x e) : F'.forms.IsLift F.forms j x e where
  toFrameLift := h.toFrameLift
  isIdentification := h.isIdentification.forms
  exists_transition_index := by
    have hk := T.cover.mem_source_index (lift (j x))
    have hk' : e (lift x) ∈ T.cover.source (T.cover.index (lift (j x))) := by
      rwa [h.apply_lift]
    refine h.exists_tensor (F'.cover.forms_turn_apply _) (fun y => F.cover.forms_turn_apply _ (e y))
      (B := fun y => (T'.cover.pushMatrix T.cover e (T.cover.index (lift (j x)))
        (T'.cover.index (lift x)) (e y)).transpose) ?_ ?_
    · filter_upwards [(e.isOpen_inter_preimage (T.cover.isOpen_source _)).mem_nhds
        ⟨h.lift_mem_source, hk'⟩, (T'.cover.isOpen_source _).mem_nhds
          (T'.cover.mem_source_index _)] with y hy hy' i l
      exact h.toIsLift.contMDiffAt_pushMatrix hy.1 hy.2 hy' l i
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((e.isOpen_inter_preimage
      (T.cover.isOpen_source _)).mem_nhds ⟨h.lift_mem_source, hk'⟩)] with y hy hye
    rw [h.toFrameLift.pushMatrix_eq hye.1 hy hye.2, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc, T'.cover.transpose_mul_turn, mul_one]

/-- **One-forms are carried to one-forms.** -/
theorem IsIdentification.forms (h : F'.IsIdentification F j) :
    F'.forms.IsIdentification F.forms j := fun x hx => (h x hx).imp fun _ he => he.forms

/-- **Subbundles are carried to subbundles.** -/
theorem IsIdentification.restrict (h : F'.IsIdentification F j) {V₀ : Submodule ℝ V}
    (h₀ : F.IsInvariant V₀) (h₀' : F'.IsInvariant V₀) :
    (MetricBundle.restrict h₀').IsIdentification (MetricBundle.restrict h₀) j := fun x hx => by
  obtain ⟨e, he⟩ := h x hx
  obtain ⟨A, hA, hA'⟩ := he.exists_transition_index
  refine ⟨e, he.toFrameLift, he.isIdentification.restrict h₀ h₀',
    fun y => V₀.orthogonalProjectionOnto ∘L A y ∘L V₀.subtypeL,
    hA.mono fun y hy => contMDiffAt_const.clm_comp (hy.clm_comp contMDiffAt_const), ?_⟩
  filter_upwards [hA'] with y hy
  refine ContinuousLinearMap.ext fun p => ?_
  rw [← hy]
  exact (V₀.orthogonalProjectionOnto_mem_subspace_eq_self _).symm

variable [I.Boundaryless] [I'.Boundaryless] {a : X → PiLp 2 fun _ : Fin n => V}

/-- Exterior derivatives agree. -/
theorem IsIdentification.extDeriv_comp (h : F'.IsIdentification F j) (hx : x ∈ j.source)
    (ha : F.forms.IsDiffAt a (j x)) (m p : Fin n) :
    F'.extDeriv (a ∘ j) m p x = F.extDeriv a m p (j x) := by
  rw [extDeriv, extDeriv, h.forms.deriv_comp hx ha, h.forms.deriv_comp hx ha]

/-- Divergences agree. -/
theorem IsIdentification.divergence_comp (h : F'.IsIdentification F j) (hx : x ∈ j.source)
    (ha : F.forms.IsDiffAt a (j x)) : F'.divergence (a ∘ j) x = F.divergence a (j x) := by
  simp only [divergence, h.forms.deriv_comp hx ha]

end FurtherProofs.Orbifold.MetricBundle
