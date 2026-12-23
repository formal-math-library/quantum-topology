/-
Operators on the slices of a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndAdjoint
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndSpace
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Layered

/-!
# Operators on the slices of an end

On a product end a symmetric operator on the functions of the slices acts on the functions on the
end.  It commutes with functions of the time.  If an operator on the end is `d/dt + T` and `T` has
no kernel on the slices, then it is bounded below far out.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.isLayeredAbove_sliceOperator`: functions of the time.
* `FurtherProofs.PropertyP.IsProductEnd.exists_forall_norm_twistedValue_le`,
  `FurtherProofs.PropertyP.IsProductEnd.isCoerciveFarOut_of_isEndOperator`: the lower bound.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open SeibergWitten (coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow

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
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {S S' : N → V →L[ℝ] V} {ψ : ℝ → ℝ}

namespace IsProductEnd

variable (h : IsProductEnd G f e τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
  (he : IsLocalFrameOn I E ∞ e univ) (hS : IsTurnField J S r V₀) (hS' : IsTurnField J S' r V₀)

/-- Products with functions of the time. -/
theorem lpSmul_endProduct (hψ : IsBoundedCutoff e fun x => ψ (τ x)) {g g' : HalfLineL2}
    (hg : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), g' t = ψ t * g t) (v : Lp V 2 (frameVolume f)) :
    lpSmul V hψ (h.endProduct hf he hS v g) = h.endProduct hf he hS v g' := by
  have := SeibergWitten.isFiniteMeasure_frameVolume hf
  refine Lp.ext ?_
  filter_upwards [coeFn_lpSmul hψ (h.endProduct hf he hS v g), h.coeFn_endProduct hf he hS v g,
    h.coeFn_endProduct hf he hS v g', (h.isMeasureCoord hf he).ae_comp
      (Measure.quasiMeasurePreserving_fst (ν := frameVolume f).ae hg)] with x h1 h2 h3 h4
  rw [h1, h2, h3]
  by_cases hx : 0 < τ x
  · rw [endFunction_of_pos hx, endFunction_of_pos hx, h4 hx, h.fst_symm hx, mul_smul]
  · rw [endFunction_of_nonpos hx, endFunction_of_nonpos hx, smul_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold J N]
  [CompactSpace N] in
include h in
/-- Functions on the half line may be multiplied with bounded functions of the time. -/
theorem exists_halfLine_mul [Nonempty N] (hψ : IsBoundedCutoff e fun x => ψ (τ x))
    (g : HalfLineL2) :
    ∃ g' : HalfLineL2, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), g' t = ψ t * g t := by
  obtain ⟨y⟩ := ‹Nonempty N›
  obtain ⟨C, hC⟩ := hψ.exists_bound
  have h1 : ∀ t : ℝ, 0 < t → ψ (τ (j (t, y))) = ψ t := fun t ht => by rw [h.height (t, y) ht]
  have h2 : ContinuousOn ψ (Ioi 0) := by
    refine ContinuousOn.congr (f := fun t => ψ (τ (j (t, y)))) ?_ fun t ht => (h1 t ht).symm
    exact hψ.contMDiff.continuous.comp_continuousOn (j.continuousOn.comp (by fun_prop)
      fun t ht => h.mem_source ht)
  have h3 : MemLp (fun t => ψ t * g t) 2 (volume.restrict (Ioi 0)) := by
    refine (Lp.memLp g).of_le_mul (c := C)
      ((h2.aestronglyMeasurable measurableSet_Ioi).mul (Lp.aestronglyMeasurable g)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Real.norm_eq_abs, ← h1 t ht]
    exact mul_le_mul_of_nonneg_right (hC _).1 (norm_nonneg _)
  exact ⟨h3.toLp _, h3.coeFn_toLp⟩

variable {K : ↥(twistedLp r V₀ 2 (frameVolume f)) →L[ℝ] ↥(twistedLp r V₀ 2 (frameVolume f))}
  {B : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp r V₀ 2 (frameVolume e)}

/-- **Operators on the slices commute with functions of the time.** -/
theorem isLayeredAbove_sliceOperator (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x)
    (hB : IsSliceOperator (h.twistedProduct hf he hS) (h.twistedProduct hf he hS') K B) (R : ℝ) :
    IsLayeredAbove R τ B := fun ψ hψ _ u u' hu => by
  obtain hN | hN := isEmpty_or_nonempty N
  · have h0 : ∀ u, B u = 0 := fun u => by
      refine (inner_self_eq_zero (𝕜 := ℝ)).1 (hB.eq_zero _ u fun v g => ?_)
      have h1 : v = 0 := Subtype.ext (Lp.ext (.of_forall fun y => (hN.false y).elim))
      rw [h1, map_zero, LinearMap.zero_apply, inner_zero_left]
    rw [h0, h0]
    exact (map_zero (lpSmul V hψ)).symm
  set m : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp r V₀ 2 (frameVolume e) :=
    twistedSmul hψ fun g x => by rw [hτG]
  have hm : ∀ u w, ⟪m u, w⟫ = ⟪u, m w⟫ := fun u w => inner_lpSmul hψ u.1 w.1
  have hu' : u' = m u := Subtype.ext hu
  choose p hp using h.exists_halfLine_mul hψ
  have h1 : ∀ v g, m (h.twistedProduct hf he hS v g) = h.twistedProduct hf he hS v (p g) :=
    fun v g => Subtype.ext (h.lpSmul_endProduct hf he hS hψ (hp g) v.1)
  have h1' : ∀ v g, m (h.twistedProduct hf he hS' v g) = h.twistedProduct hf he hS' v (p g) :=
    fun v g => Subtype.ext (h.lpSmul_endProduct hf he hS' hψ (hp g) v.1)
  have h2 : ∀ v g, ⟪h.twistedProduct hf he hS' v g, B (m u) - m (B u)⟫ = 0 := fun v g => by
    rw [inner_sub_right, hB.inner_eq, ← hm, h1, ← hm, h1', hB.inner_eq, sub_self]
  have h3 : B (m u) - m (B u) = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
    rw [inner_sub_right, hB.eq_zero _ _ h2, ← hm, hB.eq_zero _ _ fun v g => ?_, sub_self]
    rw [← hm, h1', h2]
  rw [hu', sub_eq_zero.1 h3]
  rfl

theorem isLayered_sliceOperator (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x)
    (hB : IsSliceOperator (h.twistedProduct hf he hS) (h.twistedProduct hf he hS') K B) :
    IsLayered τ (extendTwisted B) :=
  (h.isLayeredAbove_sliceOperator hf he hS hS' hτG hB 0).isLayered hτG

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [Fintype G] {q : G → ℍ[ℝ]}

/-- **Operators on an end are bounded below far out**, the same for all operators on the slices with
the same lower bound. -/
theorem exists_forall_norm_twistedValue_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (ht : IsTwist e q) (ht' : IsTwist f q) (hr : IsIsometricAction r V₀)
    (jN : X →L[ℝ] ↥(twistedLp r V₀ 2 (frameVolume f))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : X →L[ℝ] ↥(twistedLp r V₀ 2 (frameVolume f)), CompactResolvent jN T →
      (∀ a, δ * ‖jN a‖ ≤ ‖T a‖) →
      ∀ D : TwistedJets r V₀ he →L[ℝ] TwistedLp r V₀ 2 (frameVolume e),
        IsEndOperator (h.twistedProduct hf he hS) (h.twistedProduct hf he hS') jN T
          (twistedValue r V₀ he) D →
        ∀ K, K.1 ∈ supportedJets V he {x | 2 ≤ τ x} → ‖twistedValue r V₀ he K‖ ≤ C * ‖D K‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_norm_le (j := jN) (h.isProductMap_twistedProduct hf he hS)
    (h.isProductMap_twistedProduct hf he hS') one_pos hδ
  refine ⟨C, hC0, fun T hT hTδ D hD K hK => ?_⟩
  have h0 : ∀ᵐ x ∂frameVolume e, τ x < 2 → (twistedValue r V₀ he K).1 x = 0 := by
    filter_upwards [coeFn_jetValue he K.1, hK] with x h1 h2 hx
    exact h1.trans (by rw [h2 (not_le.2 hx), Prod.fst_zero])
  refine hC T hT hTδ _ _ (fun w hw => ?_) (fun v g hg => ?_) fun a k => hD a k K
  · refine h.inner_eq_zero_of_twistedProduct hf he hS ht ht' hr hw ?_
    filter_upwards [h0] with x h1 hx using h1 (by linarith)
  · have := SeibergWitten.isFiniteMeasure_frameVolume hf
    show ⟪h.endProduct hf he hS v.1 g, (twistedValue r V₀ he K).1⟫ = 0
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0, h.coeFn_endProduct hf he hS v.1 g, (h.isMeasureCoord hf he).ae_comp
      (Measure.quasiMeasurePreserving_fst (ν := frameVolume f).ae hg)] with x h1 h2 h3
    rw [Pi.zero_apply]
    rcases lt_or_ge (τ x) 2 with hx | hx
    · rw [h1 hx, inner_zero_right]
    · have hx0 : 0 < τ x := by linarith
      rw [h2, endFunction_of_pos hx0, h3 hx0 (by rw [h.fst_symm hx0]; linarith), zero_smul,
        inner_zero_left]

/-- **Operators on an end without kernel on the slices** are bounded below far out. -/
theorem isCoerciveFarOut_of_isEndOperator {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (ht : IsTwist e q) (ht' : IsTwist f q) (hr : IsIsometricAction r V₀)
    {jN T : X →L[ℝ] ↥(twistedLp r V₀ 2 (frameVolume f))} (hT : CompactResolvent jN T)
    (hinj : Function.Injective T) {D : TwistedJets r V₀ he →L[ℝ] TwistedLp r V₀ 2 (frameVolume e)}
    (hD : IsEndOperator (h.twistedProduct hf he hS) (h.twistedProduct hf he hS') jN T
      (twistedValue r V₀ he) D) : IsCoerciveFarOut τ D := by
  obtain ⟨δ, hδ, h1⟩ := exists_le_norm_of_injective hT hinj
  obtain ⟨C, -, hC⟩ := h.exists_forall_norm_twistedValue_le hf he hS hS' ht ht' hr jN hδ
  exact ⟨2, C, hC T hT h1 D hD⟩

end IsProductEnd

end FurtherProofs.PropertyP
