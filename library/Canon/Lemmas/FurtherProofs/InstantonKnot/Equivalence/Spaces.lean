/-
Spaces of one-forms under equivalences of bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.FormSpaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FormEquiv

/-!
# Spaces of one-forms under equivalences

Let two manifolds with bundles of quaternion algebras be equivalent, by a diffeomorphism and an
isomorphism of the bundles which is an isometry off a compact set.  Then the square integrable
one-forms with imaginary values and those of class `L²_1` correspond.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.variation`: the one-forms with
  imaginary values at a point which correspond.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.exists_jetEquiv`: one-forms of class
  `L²_1`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.exists_lpEquiv`: square integrable
  one-forms.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology Matrix
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence

/-- Fields of rotations and isomorphisms of the fibres act on the square integrable one-forms. -/
private theorem exists_lpMap {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {C : ℝ≥0}
    (hν : ν ≤ (C : ℝ≥0∞) • μ) (hC : 1 ≤ C) {n : ℕ} {R : X → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ x, R x ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hRm : ∀ i l, StronglyMeasurable fun x => R x i l) {V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hV : StronglyMeasurable fun x => (V x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]))
    (hmul : ∀ x p q, V x (p * q) = V x p * V x q) :
    ∃ p : Lp (ImaginaryForm n) 2 μ →L[ℝ] Lp (ImaginaryForm n) 2 ν, ∀ f, ∀ᵐ x ∂ν,
      toForm (p f x) = formMap (R x) (V x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm (f x)) := by
  let L (x : X) : ImaginaryForm n →L[ℝ] ImaginaryForm n :=
    imaginaryPart ∘L formMap (R x) (V x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∘L toForm.toContinuousLinearMap
  have hL : StronglyMeasurable L :=
    (continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).comp_stronglyMeasurable
      (stronglyMeasurable_formMap hRm hV)
  have hL' (x : X) : ‖L x‖ ≤ (√n * (n * (1 * 1))).toNNReal := by
    rw [Real.coe_toNNReal _ (by positivity)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a =>
      (norm_imaginaryPart_le _).trans ?_
    refine (ContinuousLinearMap.le_of_opNorm_le _ (norm_formMap_le zero_le_one
      (fun i l => entry_norm_bound_of_unitary (hR x) i l)
        (V x).toLinearIsometry.norm_toContinuousLinearMap_le) _).trans_eq ?_
    exact congrArg (_ * ·) (toForm.norm_map a)
  obtain ⟨p, -, hp⟩ := PropertyP.exists_lpMap hν hC hL.aestronglyMeasurable hL'
  refine ⟨p, fun f => (hp f).mono fun x hx => ?_⟩
  have hu : IsUnit (R x).det := (Matrix.isUnit_iff_isUnit_det _).1
    (IsUnit.of_mul_eq_one _ ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 (hR x)))
  rw [hx]
  exact toForm_imaginaryEquiv hu (hmul x) (f x)

section Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M}
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N} (h : F'.IsEquivalence F j U K)
include h

theorem symm_mul (x : N) (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
  (U x).injective (by simp [h.map_mul])

/-- The one-forms with imaginary values at a point which correspond. -/
def variation (x : N) : ImaginaryForm n ≃L[ℝ] ImaginaryForm n :=
  imaginaryEquiv (h.det_derivMatrix_pos x).ne'.isUnit (h.symm_mul x)

theorem toForm_variation (x : N) (a : ImaginaryForm n) :
    toForm (h.variation x a) = formMap (T'.derivMatrix T j x) (U x).symm (toForm a) :=
  toForm_imaginaryEquiv _ _ a

variable [MeasurableSpace N] [BorelSpace N] [T2Space N] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [BoundarylessManifold I' N] [SigmaCompactSpace N]

/-- One-forms with imaginary values over the second manifold. -/
private theorem exists_isJetField :
    (∃ C, MetricBundle.IsJetField (F.pull h.isLocalDiffeomorph).imaginaryForms F'.imaginaryForms
      (fun x => (h.variation x : ImaginaryForm n →L[ℝ] ImaginaryForm n)) C) ∧
    ∃ C, MetricBundle.IsJetField F'.imaginaryForms (F.pull h.isLocalDiffeomorph).imaginaryForms
      (fun x => ((h.variation x).symm : ImaginaryForm n →L[ℝ] ImaginaryForm n)) C := by
  refine ⟨h.isChange.exists_isJetField.imp fun C hC => ?_,
    h.isChange.exists_isJetField_symm.imp fun C hC => ?_⟩
  · have h1 := h.toForm_variation
    exact (congrArg (fun Y : N → ImaginaryForm n →L[ℝ] ImaginaryForm n => MetricBundle.IsJetField
      (F.pull h.isLocalDiffeomorph).imaginaryForms F'.imaginaryForms Y C) (funext fun x =>
        ContinuousLinearMap.ext fun a => Subtype.ext (h1 x a).symm)).mp
        (hC.restrict (F.pull h.isLocalDiffeomorph).isInvariant_imaginary.forms
          F'.isInvariant_imaginary.forms fun x a ha => (h1 x ⟨a, ha⟩) ▸ (h.variation x ⟨a, ha⟩).2)
  · have h1 (x : N) (a : ImaginaryForm n) :=
      toForm_imaginaryEquiv_symm (h.det_derivMatrix_pos x).ne'.isUnit (h.symm_mul x) a
    exact (congrArg (fun Y : N → ImaginaryForm n →L[ℝ] ImaginaryForm n => MetricBundle.IsJetField
      F'.imaginaryForms (F.pull h.isLocalDiffeomorph).imaginaryForms Y C) (funext fun x =>
        ContinuousLinearMap.ext fun a => Subtype.ext (h1 x a).symm)).mp
        (hC.restrict F'.isInvariant_imaginary.forms
          (F.pull h.isLocalDiffeomorph).isInvariant_imaginary.forms
            fun x a ha => (h1 x ⟨a, ha⟩) ▸ ((h.variation x).symm ⟨a, ha⟩).2)

end Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] [T2Space N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M}

/-- Sections of class `L²_1` of identified bundles. -/
private theorem isJet_jetEquiv_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
    (h : F'.IsIdentification F j) (hs : j.source = univ) (ht : j.target = univ) {J : F.jets}
    {w : M → V} : F'.IsJet (h.jetEquiv hs ht J).1 (w ∘ j) ↔ F.IsJet J.1 w := by
  refine ⟨fun hJ => ?_, h.isJet_jetEquiv hs ht⟩
  have h1 := h.symm.isJet_jetEquiv ht hs hJ
  have h2 : (w ∘ j) ∘ j.symm = w := funext fun y => congrArg w (j.right_inv (ht ▸ mem_univ y))
  rw [h2] at h1
  have h3 := (h.isJet_jetEquiv hs ht h1).eq hJ
  rwa [(h.jetEquiv hs ht).injective (Subtype.ext h3)] at h1

variable {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N} (h : F'.IsEquivalence F j U K)
include h

/-- **The one-forms of class `L²_1` correspond.** -/
theorem exists_jetEquiv : ∃ e : F.imaginaryForms.jets ≃L[ℝ] F'.imaginaryForms.jets,
    ∀ (J : F.imaginaryForms.jets) (w : M → ImaginaryForm n), F'.imaginaryForms.IsJet (e J).1
      (fun x => h.variation x (w (j x))) ↔ F.imaginaryForms.IsJet J.1 w := by
  obtain ⟨⟨C, hC⟩, C', hC'⟩ := h.exists_isJetField
  obtain ⟨e, -, -, h1, h2, -⟩ := hC.exists_jetEquiv hC'
    (fun x p => (h.variation x).symm_apply_apply p) fun x p => (h.variation x).apply_symm_apply p
  have h3 : (F.pull h.isLocalDiffeomorph).imaginaryForms.IsIdentification F.imaginaryForms j :=
    h.isIdentification_pull.forms.restrict _ _
  refine ⟨(h3.jetEquiv h.source_eq h.target_eq).toContinuousLinearEquiv.trans e, fun J w => ?_⟩
  rw [← isJet_jetEquiv_iff h3 h.source_eq h.target_eq]
  refine ⟨fun hw => ?_, h1 _ _⟩
  simpa [Function.comp_def] using h2 _ _ hw

omit [T2Space M] in
/-- **The square integrable one-forms correspond**, also up to rotations of the frames. -/
theorem exists_lpEquiv {R : N → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ x, R x ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hRm : ∀ i l, StronglyMeasurable fun x => R x i l) :
    ∃ e : Lp (ImaginaryForm n) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm n) 2 T'.volume,
      ∀ f : Lp (ImaginaryForm n) 2 T.volume, ∀ᵐ x ∂T'.volume,
        toForm (e f x) = formMap (R x) (U x).symm (toForm (f (j x))) := by
  obtain ⟨⟨C, hC⟩, C', hC'⟩ := h.exists_isJetField
  have hR' (x : N) : (R x)ᵀ * R x = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 (hR x)
  have hR'' (x : N) : R x * (R x)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 (hR x)
  obtain ⟨p, hp⟩ := exists_lpMap hC.volume_le hC.one_le hR hRm
    h.isCovered_pull_symm.stronglyMeasurable h.symm_mul
  obtain ⟨q, hq⟩ := exists_lpMap hC'.volume_le hC'.one_le (R := fun x => (R x)ᵀ)
    (fun x => (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).2 (hR' x)) (fun i l => hRm l i)
      h.isCovered_pull.stronglyMeasurable h.map_mul
  let e : Lp (ImaginaryForm n) 2 (T.pull h.isLocalDiffeomorph).volume ≃L[ℝ]
    Lp (ImaginaryForm n) 2 T'.volume := .equivOfInverse p q (fun f => Lp.ext ?_) fun f => Lp.ext ?_
  · have h2 := h.isIdentification_pull.toIsIdentification
    refine ⟨(h2.lpEquiv (ImaginaryForm n) h.source_eq h.target_eq).toContinuousLinearEquiv.trans e,
      fun f => ?_⟩
    filter_upwards [hp (h2.lpEquiv (ImaginaryForm n) h.source_eq h.target_eq f),
      hC.absolutelyContinuous.ae_le (h2.coeFn_lpEquiv h.source_eq h.target_eq f)] with x h3 h4
    exact h3.trans (congrArg (fun a => formMap (R x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm a)) h4)
  · filter_upwards [hq (p f), hC'.absolutelyContinuous.ae_le (hp f)] with x h1 h2
    refine toForm.injective ?_
    rw [h1, h2, formMap_formMap, hR']
    simp
  · filter_upwards [hp (q f), hC.absolutelyContinuous.ae_le (hq f)] with x h1 h2
    refine toForm.injective ?_
    rw [h1, h2, formMap_formMap, hR'']
    simp

end FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence
