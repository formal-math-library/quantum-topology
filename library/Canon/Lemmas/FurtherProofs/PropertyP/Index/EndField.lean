/-
Fields of symmetric maps on the slices of a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ProductFredholm
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.TwistedFields

/-!
# Fields on the slices of a product end

A continuous field of symmetric linear maps on the slices of a product end is an operator on the
slices.  A bounded field on the manifold which is close to it far out has it as its limit.

## Main definitions

* `FurtherProofs.PropertyP.endField`: the field on the end which is a given one on each slice.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.isSliceOperator_endField`: the operator on the slices.
* `FurtherProofs.PropertyP.IsProductEnd.hasSliceLimit_twistedField`: fields with a limit.
-/

open scoped Manifold ContDiff ENNReal Matrix Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory
open ContinuousLinearMap (adjoint)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow

section Field

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {S S' k : N → V →L[ℝ] V}
  {τ : M → ℝ} {j : OpenPartialHomeomorph (ℝ × N) M} {x : M}

/-- The adjoints of a field of isometries. -/
theorem IsTurnField.isTwistedField_adjoint (hS : IsTurnField J S r V₀) :
    IsTwistedField (fun y => adjoint (S y)) r V₀ r V₀ := by
  have hinj : ∀ y, Function.Injective (S y) := fun y => (injective_iff_map_eq_zero _).2
    fun w hw => by rw [← norm_eq_zero, ← hS.norm_map y, hw, norm_zero]
  refine ⟨fun y v hv => ?_, fun g y v => hinj (g • y) ?_⟩
  · rw [← Submodule.starProjection_eq_self_iff]
    refine hinj y ?_
    rw [hS.map_starProjection, hS.apply_adjoint, Submodule.starProjection_eq_self_iff.2 hv]
  · rw [hS.apply_adjoint, hS.isTwistedField.smul, hS.apply_adjoint]

/-- The field on an end which is the field `k` on each slice, extended by zero.  The frame is turned
by `S` in the source and by `S'` in the target. -/
def endField (τ : M → ℝ) (j : OpenPartialHomeomorph (ℝ × N) M) (S S' k : N → V →L[ℝ] V) :
    M → V →L[ℝ] V :=
  {x | 0 < τ x}.indicator fun x =>
    S' (j.symm x).2 ∘L k (j.symm x).2 ∘L adjoint (S (j.symm x).2)

theorem endField_of_pos (hx : 0 < τ x) : endField τ j S S' k x =
    S' (j.symm x).2 ∘L k (j.symm x).2 ∘L adjoint (S (j.symm x).2) :=
  indicator_of_mem (show x ∈ {x | 0 < τ x} from hx) _

theorem endField_of_nonpos (hx : ¬ 0 < τ x) : endField τ j S S' k x = 0 :=
  indicator_of_notMem (show x ∉ {x | 0 < τ x} from hx) _

end Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {S S' k : N → V →L[ℝ] V}

omit [FiniteDimensional ℝ V] in
/-- Fields which are close far out. -/
theorem isSmallFarOut_twistedField_sub {A A' : M → V →L[ℝ] V} (hA : MemLp A ∞ (frameVolume e))
    (hA' : MemLp A' ∞ (frameVolume e)) (hAr : IsTwistedField A r V₀ r V₀)
    (hAr' : IsTwistedField A' r V₀ r V₀) (h : ∀ ε > 0, ∃ R, ∀ x, R < τ x → ‖A x - A' x‖ ≤ ε) :
    IsSmallFarOut τ (twistedField (frameVolume e) A hA hAr -
      twistedField (frameVolume e) A' hA' hAr') := fun ε hε => by
  obtain ⟨R, hR⟩ := h ε hε
  refine ⟨R, fun u hu => ?_⟩
  set B := twistedField (frameVolume e) A hA hAr
  set B' := twistedField (frameVolume e) A' hA' hAr'
  show ‖(B u).1 - (B' u).1‖ ≤ ε * ‖u.1‖
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hu, Lp.coeFn_sub (B u).1 (B' u).1, coeFn_twistedField hA hAr u,
    coeFn_twistedField hA' hAr' u] with x h1 h2 h3 h4
  rw [h2, Pi.sub_apply, h3, h4]
  rcases le_or_gt (τ x) R with hx | hx
  · rw [h1 hx, map_zero, map_zero, sub_zero, norm_zero, mul_zero]
  · rw [← _root_.sub_apply]
    exact (A x - A' x).le_of_opNorm_le (hR x hx) _

namespace IsProductEnd

variable (h : IsProductEnd G f e τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
  (he : IsLocalFrameOn I E ∞ e univ) (hS : IsTurnField J S r V₀) (hS' : IsTurnField J S' r V₀)
  (hk : Continuous k) (hkr : IsTwistedField k r V₀ r V₀)

omit [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold J N] in
include h hS hS' hk in
theorem memLp_top_endField : MemLp (endField τ j S S' k) ∞ (frameVolume e) := by
  have h1 : Continuous fun y => S' y ∘L k y ∘L adjoint (S y) :=
    hS'.contMDiff.continuous.clm_comp (hk.clm_comp
      (adjoint.continuous.comp hS.contMDiff.continuous))
  have h2 : ContinuousOn (fun x => S' (j.symm x).2 ∘L k (j.symm x).2 ∘L
      adjoint (S (j.symm x).2)) {x | 0 < τ x} :=
    h1.comp_continuousOn (continuous_snd.comp_continuousOn (h.target_eq ▸ j.continuousOn_symm))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h1.continuousOn
  refine memLp_top_of_bound ?_ (max C 0) (ae_of_all _ fun x => ?_)
  · rw [endField, aestronglyMeasurable_indicator_iff h.measurableSet_end]
    exact h2.aestronglyMeasurable h.measurableSet_end
  · by_cases hx : 0 < τ x
    · rw [endField_of_pos hx]
      exact (hC _ (mem_univ _)).trans (le_max_left _ _)
    · rw [endField_of_nonpos hx, norm_zero]
      exact le_max_right _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold J N]
  [CompactSpace N] in
include h hS hS' hkr in
theorem isTwistedField_endField : IsTwistedField (endField τ j S S' k) r V₀ r V₀ where
  mem x v hv := by
    by_cases hx : 0 < τ x
    · rw [endField_of_pos hx]
      exact hS'.isTwistedField.mem _ _ (hkr.mem _ _ (hS.isTwistedField_adjoint.mem _ _ hv))
    · rw [endField_of_nonpos hx]
      exact V₀.zero_mem
  smul g x v := by
    by_cases hx : 0 < τ x
    · rw [endField_of_pos hx, endField_of_pos ((h.pos_smul_iff g x).2 hx), (h.symm_smul g hx).1]
      have h1 := hS.isTwistedField_adjoint.smul g (j.symm x).2 v
      simp only [ContinuousLinearMap.comp_apply] at h1 ⊢
      rw [h1, hkr.smul, hS'.isTwistedField.smul]
    · rw [endField_of_nonpos hx, endField_of_nonpos fun h' => hx ((h.pos_smul_iff g x).1 h')]
      exact (map_zero _).symm

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [Fintype G] {q : G → ℍ[ℝ]}

/-- **Symmetric fields on the slices** are operators on the slices. -/
theorem isSliceOperator_endField (ht : IsTwist e q) (ht' : IsTwist f q)
    (hr : IsIsometricAction r V₀) (hkm : MemLp k ∞ (frameVolume f))
    (hks : ∀ y v w, ⟪k y v, w⟫ = ⟪v, k y w⟫) :
    IsSliceOperator (h.twistedProduct hf he hS) (h.twistedProduct hf he hS')
      (twistedField (frameVolume f) k hkm hkr) (twistedField (frameVolume e) _
        (h.memLp_top_endField hS hS' hk) (h.isTwistedField_endField hS hS' hkr)) where
  symm := twistedField_mem_symmOps hkm hkr hks
  inner_eq v g u := by
    have := SeibergWitten.isFiniteMeasure_frameVolume hf
    set K := twistedField (frameVolume f) k hkm hkr
    set B := twistedField (frameVolume e) _ (h.memLp_top_endField hS hS' hk)
      (h.isTwistedField_endField hS hS' hkr)
    show ⟪h.endProduct hf he hS' v.1 g, (B u).1⟫ = ⟪h.endProduct hf he hS (K v).1 g, u.1⟫
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h.coeFn_endProduct hf he hS' v.1 g, h.coeFn_endProduct hf he hS (K v).1 g,
      coeFn_twistedField (h.memLp_top_endField (e := e) hS hS' hk)
        (h.isTwistedField_endField hS hS' hkr) u, (h.isMeasureCoord hf he).ae_comp
      (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioi (0 : ℝ))).ae
        (coeFn_twistedField hkm hkr v))] with x h1 h2 h3 h4
    rw [h1, h2, h3]
    by_cases hx : 0 < τ x
    · rw [endFunction_of_pos hx, endFunction_of_pos hx, endField_of_pos hx, h4 hx,
        real_inner_smul_left, real_inner_smul_left]
      congr 1
      have h5 : ∀ y v w, ⟪S' y v, S' y w⟫ = ⟪v, w⟫ := fun y =>
        (LinearIsometry.mk (S' y).toLinearMap (hS'.norm_map y)).inner_map_map
      refine (h5 _ _ _).trans ?_
      show ⟪_, k _ (adjoint (S _) _)⟫ = _
      rw [← hks, ContinuousLinearMap.adjoint_inner_right]
    · rw [endFunction_of_nonpos hx, endFunction_of_nonpos hx, inner_zero_left, inner_zero_left]
  eq_zero z u hz := by
    rw [real_inner_comm]
    refine h.inner_eq_zero_of_twistedProduct hf he hS' ht ht' hr hz ?_
    filter_upwards [coeFn_twistedField (h.memLp_top_endField (e := e) hS hS' hk)
      (h.isTwistedField_endField hS hS' hkr) u] with x h1 hx
    rw [h1, endField_of_nonpos hx]
    rfl

/-- **Fields with a limit on the slices.** -/
theorem hasSliceLimit_twistedField [T2Space M] [T2Space N] (ht : IsTwist e q) (ht' : IsTwist f q)
    {A : M → FormSpace →L[ℝ] FormSpace} (hA : MemLp A ∞ (frameVolume e))
    (hAr : IsTwistedField A (twistForm q) imaginaryForms (twistForm q) imaginaryForms)
    {k : N → FormSpace →L[ℝ] FormSpace} (hk : Continuous k) (hkm : MemLp k ∞ (frameVolume f))
    (hkr : IsTwistedField k (twistForm q) imaginaryForms (twistForm q) imaginaryForms)
    (hks : ∀ y v w, ⟪k y v, w⟫ = ⟪v, k y w⟫)
    (hlim : ∀ ε > 0, ∃ T, ∀ x, T < τ x → ‖formTurn (valueTurn (R (j.symm x).2)) ∘L A x -
      k (j.symm x).2 ∘L formTurn (R (j.symm x).2)‖ ≤ ε) :
    h.HasSliceLimit hf he ht ht' (twistedField (frameVolume e) A hA hAr)
      (twistedField (frameVolume f) k hkm hkr) := by
  obtain ⟨hS, -, -⟩ := h.isTurnField he ht ht'
  obtain ⟨hS', -, hS2⟩ := h.isTurnField_value he ht ht'
  refine ⟨_, h.isSliceOperator_endField hf he hS hS' hk hkr ht ht'
    ht.isIsometricAction_twistForm hkm hks, isSmallFarOut_twistedField_sub _ _ _ _ fun ε hε => ?_⟩
  obtain ⟨T, hT⟩ := hlim ε hε
  refine ⟨max T 0, fun x hx => ?_⟩
  set Y : FormSpace →L[ℝ] FormSpace := formTurn (valueTurn (R (j.symm x).2)) ∘L A x -
    k (j.symm x).2 ∘L formTurn (R (j.symm x).2)
  refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Y) fun v => ?_).trans
    (hT x ((le_max_left _ _).trans_lt hx))
  rw [endField_of_pos ((le_max_right _ _).trans_lt hx), _root_.sub_apply,
    ← hS2 (j.symm x).2 (A x v), ContinuousLinearMap.comp_apply, ← map_sub, hS'.norm_map,
    adjoint_formTurn, Matrix.transpose_transpose]
  exact Y.le_opNorm v

end IsProductEnd

end FurtherProofs.PropertyP
