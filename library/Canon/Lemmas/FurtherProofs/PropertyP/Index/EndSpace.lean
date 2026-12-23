/-
The square integrable functions on a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.SmoothJets
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CylinderVolume
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndFlow
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndFunction
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ProductLp
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedField.Core

/-!
# Square integrable functions on an end

The volume of a product end is the product measure.  So the products of square integrable functions
of the time with those on the slices span the square integrable functions on the end, and the same
holds for the twisted functions.

## Main definitions

* `FurtherProofs.PropertyP.IsProductEnd.twistedProduct`: the products.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.isMeasureCoord`: the volume of the end.
* `FurtherProofs.PropertyP.IsProductEnd.isProductMap_twistedProduct`: the inner products.
* `FurtherProofs.PropertyP.IsProductEnd.inner_eq_zero_of_twistedProduct`: density.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open SeibergWitten (coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed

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

namespace IsProductEnd

variable (h : IsProductEnd G f e τ R j)
include h

/-- **The volume of the end.** -/
theorem map_coord (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) :
    ((volume.restrict (Ioi 0)).prod (frameVolume f)).map j =
      (frameVolume e).restrict {x | 0 < τ x} := by
  have h1 := map_restrict_cylinder (j := j) hf he (A := fun x => R (j.symm x).2) (fun x => by
    rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem _)).2, abs_one]) (fun p hp => by
      rw [h.source_eq] at hp
      exact (h.contMDiffAt hp.1).mdifferentiableAt (by simp)) fun p hp i => by
      have hp' : 0 < p.1 := by
        rw [h.source_eq] at hp
        exact hp.1
      rw [j.left_inv hp]
      exact h.mfderiv_eq p i hp'
  have := SeibergWitten.isFiniteMeasure_frameVolume hf
  rwa [h.source_eq, h.target_eq, ← Measure.prod_restrict, Measure.restrict_univ] at h1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] in
theorem measurableSet_end : MeasurableSet {x | 0 < τ x} := by
  rw [← h.target_eq]
  exact j.open_target.measurableSet

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BoundarylessManifold J N] in
theorem aemeasurable_coord (hf : IsLocalFrameOn J E' ∞ f univ) :
    AEMeasurable j ((volume.restrict (Ioi 0)).prod (frameVolume f)) := by
  have := SeibergWitten.isFiniteMeasure_frameVolume hf
  have h1 := j.continuousOn.aemeasurable (μ := volume.prod (frameVolume f))
    j.open_source.measurableSet
  rwa [h.source_eq, ← Measure.prod_restrict, Measure.restrict_univ] at h1

/-- **The coordinates of the end** carry its volume to the product measure. -/
theorem isMeasureCoord (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) :
    IsMeasureCoord (frameVolume e) ((volume.restrict (Ioi 0)).prod (frameVolume f)) {x | 0 < τ x}
      j.symm := by
  have := SeibergWitten.secondCountableTopology_of_compact hf
  have := SeibergWitten.isFiniteMeasure_frameVolume hf
  have hm := h.measurableSet_end
  have h1 : AEMeasurable j.symm ((frameVolume e).restrict {x | 0 < τ x}) := by
    rw [← h.target_eq]
    exact j.continuousOn_symm.aemeasurable j.open_target.measurableSet
  refine ⟨hm, h1, ?_⟩
  rw [← h.map_coord hf he] at h1 ⊢
  rw [AEMeasurable.map_map_of_aemeasurable h1 (h.aemeasurable_coord hf)]
  have h2 : j.symm ∘ j =ᵐ[(volume.restrict (Ioi 0)).prod (frameVolume f)] id := by
    have h3 : (volume.restrict (Ioi 0)).prod (frameVolume f) =
        (volume.prod (frameVolume f)).restrict j.source := by
      rw [h.source_eq, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [h3]
    filter_upwards [ae_restrict_mem j.open_source.measurableSet] with p hp
    exact j.left_inv hp
  rw [Measure.map_congr h2, Measure.map_id]

end IsProductEnd

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {S : N → V →L[ℝ] V}

omit [BoundarylessManifold J N] in
theorem IsTurnField.memLp_top (hS : IsTurnField J S r V₀) (hf : IsLocalFrameOn J E' ∞ f univ) :
    MemLp S ∞ (frameVolume f) := by
  have := SeibergWitten.secondCountableTopology_of_compact hf
  exact memLp_top_of_bound hS.contMDiff.continuous.aestronglyMeasurable 1 (ae_of_all _ fun y =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [hS.norm_map, one_mul])

namespace IsProductEnd

variable (h : IsProductEnd G f e τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
  (he : IsLocalFrameOn I E ∞ e univ) (hS : IsTurnField J S r V₀)

/-- The functions `g(t) S(y) v(y)` on the end, extended by zero. -/
def endProduct : Lp V 2 (frameVolume f) →ₗ[ℝ] HalfLineL2 →ₗ[ℝ] Lp V 2 (frameVolume e) :=
  (prodLp (volume.restrict (Ioi 0)) (frameVolume f) V).compr₂
    (h.isMeasureCoord hf he).extend.toLinearMap ∘ₗ
      (fieldMulL (frameVolume f) S (hS.memLp_top hf)).toLinearMap

theorem coeFn_endProduct (v : Lp V 2 (frameVolume f)) (g : HalfLineL2) :
    h.endProduct hf he hS v g =ᵐ[frameVolume e] endFunction τ j S g v := by
  have := SeibergWitten.isFiniteMeasure_frameVolume hf
  set v' := fieldMulL (frameVolume f) S (hS.memLp_top hf) v
  have h0 := h.isMeasureCoord hf he
  have h1 := Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := frameVolume f) |>.ae (coeFn_fieldMulL (hS.memLp_top hf) v)
  filter_upwards [h0.coeFn_extend (prodLp (volume.restrict (Ioi 0)) (frameVolume f) V v' g),
    h0.ae_comp (coeFn_prodLp v' g), h0.ae_comp h1] with x h2 h3 h4
  refine h2.trans ?_
  by_cases hx : 0 < τ x
  · rw [indicator_of_mem (show x ∈ {x | 0 < τ x} from hx), endFunction_of_pos hx, h3 hx, h4 hx]
  · rw [indicator_of_notMem (show x ∉ {x | 0 < τ x} from hx), endFunction_of_nonpos hx]

/-- **The functions on the end** are products. -/
theorem isProductMap_endProduct : IsProductMap (h.endProduct hf he hS) := fun v w g k => by
  have := SeibergWitten.isFiniteMeasure_frameVolume hf
  have h1 : ⟪fieldMulL (frameVolume f) S (hS.memLp_top hf) v,
      fieldMulL (frameVolume f) S (hS.memLp_top hf) w⟫ = ⟪v, w⟫ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fieldMulL (hS.memLp_top hf) v, coeFn_fieldMulL (hS.memLp_top hf) w]
      with y h1 h2
    rw [h1, h2]
    exact (LinearIsometry.mk (S y).toLinearMap (hS.norm_map y)).inner_map_map _ _
  refine ((h.isMeasureCoord hf he).inner_extend _ _).trans ?_
  rw [← h1]
  exact inner_prodLp _ _ _ _

theorem endProduct_mem {v : Lp V 2 (frameVolume f)} (hv : v ∈ twistedLp r V₀ 2 (frameVolume f))
    (g : HalfLineL2) : h.endProduct hf he hS v g ∈ twistedLp r V₀ 2 (frameVolume e) := by
  have := SeibergWitten.isFiniteMeasure_frameVolume hf
  obtain ⟨v', hv, hv'⟩ := hv
  refine ⟨_, ?_, h.isCarried_endFunction hS g hv'⟩
  filter_upwards [h.coeFn_endProduct hf he hS v g, (h.isMeasureCoord hf he).ae_comp
    (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioi (0 : ℝ))).ae hv)] with x h1 h2
  rw [h1]
  by_cases hx : 0 < τ x
  · rw [endFunction_of_pos hx, endFunction_of_pos hx, h2 hx]
  · rw [endFunction_of_nonpos hx, endFunction_of_nonpos hx]

/-- The twisted functions `g(t) S(y) v(y)` on the end, extended by zero. -/
def twistedProduct : ↥(twistedLp r V₀ 2 (frameVolume f)) →ₗ[ℝ] HalfLineL2 →ₗ[ℝ]
    TwistedLp r V₀ 2 (frameVolume e) :=
  LinearMap.mk₂ ℝ (fun v g => ⟨h.endProduct hf he hS v.1 g, h.endProduct_mem hf he hS v.2 g⟩)
    (fun v w g => Subtype.ext ((h.endProduct hf he hS).map_add₂ v.1 w.1 g))
    (fun c v g => Subtype.ext ((h.endProduct hf he hS).map_smul₂ c v.1 g))
    (fun v g k => Subtype.ext (map_add (h.endProduct hf he hS v.1) g k))
    fun c v g => Subtype.ext (map_smul (h.endProduct hf he hS v.1) c g)

theorem isProductMap_twistedProduct : IsProductMap (h.twistedProduct hf he hS) := fun v w =>
  h.isProductMap_endProduct hf he hS v.1 w.1

/-- Products with test functions. -/
theorem coeFn_twistedProduct {v : ↥(twistedLp r V₀ 2 (frameVolume f))} {a : N → V}
    (hv : v.1 =ᵐ[frameVolume f] a) (k : halfLineTests) :
    (h.twistedProduct hf he hS v (halfLineToLp k)).1 =ᵐ[frameVolume e]
      endFunction τ j S k.1 a := by
  have := SeibergWitten.isFiniteMeasure_frameVolume hf
  have h0 := h.isMeasureCoord hf he
  filter_upwards [h.coeFn_endProduct hf he hS v.1 (halfLineToLp k),
    h0.ae_comp (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioi (0 : ℝ))).ae hv),
    h0.ae_comp (Measure.quasiMeasurePreserving_fst (ν := frameVolume f).ae
      (coeFn_halfLineToLp k))] with x h1 h2 h3
  refine h1.trans ?_
  by_cases hx : 0 < τ x
  · rw [endFunction_of_pos hx, endFunction_of_pos hx, h2 hx, h3 hx]
  · rw [endFunction_of_nonpos hx, endFunction_of_nonpos hx]

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [Fintype G] {q : G → ℍ[ℝ]}

/-- **The products span the functions on the end.** -/
theorem inner_eq_zero_of_twistedProduct (ht : IsTwist e q) (ht' : IsTwist f q)
    (hr : IsIsometricAction r V₀) {z w : TwistedLp r V₀ 2 (frameVolume e)}
    (hz : ∀ v g, ⟪h.twistedProduct hf he hS v g, z⟫ = 0)
    (hw : ∀ᵐ x ∂frameVolume e, ¬ 0 < τ x → w.1 x = 0) : ⟪w, z⟫ = 0 := by
  have := SeibergWitten.isFiniteMeasure_frameVolume hf
  have h0 := h.isMeasureCoord hf he
  -- all products are orthogonal to `z`
  have h1 : ∀ v g, ⟪h.endProduct hf he hS v g, z.1⟫ = 0 := fun v k => by
    have ha := ht'.memLp_twistAverage (r := r) (V₀ := V₀) (Lp.memLp v)
    have hav : ha.toLp _ ∈ twistedLp r V₀ 2 (frameVolume f) :=
      ⟨_, ha.coeFn_toLp, isCarried_twistAverage hr v⟩
    have h2 : h.endProduct hf he hS (ha.toLp _) k =ᵐ[frameVolume e]
        twistAverage r V₀ (h.endProduct hf he hS v k) := by
      filter_upwards [h.coeFn_endProduct hf he hS (ha.toLp _) k,
        ht.ae_smul (p := fun x => h.endProduct hf he hS v k x = _)
          (h.coeFn_endProduct hf he hS v k),
        h0.ae_comp (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioi (0 : ℝ))).ae
          ha.coeFn_toLp)] with x h2 h3 h4
      rw [h2, twistAverage]
      simp only [h3]
      by_cases hx : 0 < τ x
      · rw [endFunction_of_pos hx, h4 hx, twistAverage, map_smul, map_sum, smul_comm,
          Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [endFunction_of_pos ((h.pos_smul_iff g x).2 hx), (h.symm_smul g hx).1, map_smul,
          map_smul, hS.map_starProjection]
        have h5 := hS.isTwistedField.smul g⁻¹ (g • (j.symm x).2) (v (g • (j.symm x).2))
        rw [inv_smul_smul] at h5
        rw [h5]
      · rw [endFunction_of_nonpos hx]
        refine (smul_eq_zero_of_right _ (Finset.sum_eq_zero fun g _ => ?_)).symm
        rw [endFunction_of_nonpos fun h' => hx ((h.pos_smul_iff g x).1 h'), map_zero, map_zero]
    have h3 := (Submodule.mem_orthogonal' _ _).1 (ht.sub_mem_orthogonal hr h2) z.1 z.2
    rw [inner_sub_left, sub_eq_zero] at h3
    exact h3.trans (hz ⟨_, hav⟩ k)
  obtain ⟨u, hu⟩ := h0.exists_extend_eq (h.aemeasurable_coord hf) (h.map_coord hf he)
    (fun x hx => j.right_inv (h.target_eq ▸ hx)) hw
  let L : Lp V 2 ((volume.restrict (Ioi (0 : ℝ))).prod (frameVolume f)) →L[ℝ]
      Lp V 2 (frameVolume e) :=
    h0.extend.toContinuousLinearMap
  have h2 : ContinuousLinearMap.adjoint L z.1 = 0 := by
    refine eq_zero_of_inner_prodLp fun v k => ?_
    have h3 : fieldMulL (frameVolume f) S (hS.memLp_top hf) (fieldMulL (frameVolume f) _
        (memLp_top_adjoint (hS.memLp_top hf)) v) = v := by
      refine Lp.ext ?_
      filter_upwards [coeFn_fieldMulL (hS.memLp_top hf) (fieldMulL (frameVolume f) _
        (memLp_top_adjoint (hS.memLp_top hf)) v),
        coeFn_fieldMulL (memLp_top_adjoint (hS.memLp_top hf)) v] with y h3 h4
      rw [h3, h4, hS.apply_adjoint]
    rw [ContinuousLinearMap.adjoint_inner_right, ← h3]
    exact h1 _ k
  show ⟪w.1, z.1⟫ = 0
  rw [← hu]
  exact (ContinuousLinearMap.adjoint_inner_right L u z.1).symm.trans (by rw [h2, inner_zero_right])

omit [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold J N] in
include h in
/-- **Products of smooth functions** have a jet. -/
theorem exists_isSmoothJet_endFunction [T2Space M] (ht : IsTwist e q) (hr : IsIsometricAction r V₀)
    (hS : IsTurnField J S r V₀) (k : halfLineTests) {a : N → V} (ha : ContMDiff J 𝓘(ℝ, V) ∞ a)
    (har : IsCarried r V₀ a) :
    ∃ K : TwistedJets r V₀ he, IsSmoothJet K (endFunction τ j S k.1 a) := by
  have hw := h.contMDiff_endFunction k hS.contMDiff ha
  obtain ⟨C, hC, -, hC0⟩ := h.exists_isCompact_endFunction (V := V) k
  obtain ⟨K, hK⟩ := exists_jet_of_hasCompactSupport he hw (HasCompactSupport.intro hC (hC0 S a))
  refine ⟨⟨K, (mem_twistedJets_iff ht hr K).2 ⟨_, ?_, h.isCarried_endFunction hS k.1 har⟩⟩,
    hw, h.isCarried_endFunction hS k.1 har, hK⟩
  filter_upwards [coeFn_jetValue he K, hK] with x h1 h2
  rw [h1, h2]

end IsProductEnd

end FurtherProofs.PropertyP
